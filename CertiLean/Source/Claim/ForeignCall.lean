/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.Answer

/-! # Foreign calls that only allocate their answer

A call of the operating system, of a lock or of the event loop computes nothing that Lean defines.
`ForeignCall` is a row of a table of such functions: the Lean constant, the C function, how it takes
each parameter, and the shape of its declared result. `ForeignCall.Step` is the source step of a row:

* the arguments have their declared types in the heap (`ForeignCall.Reads`);
* the answer is a tree of the result type (`Shape.Has`), narrowed where the C text says more
  (`ForeignCall.Narrow`), and one that the runtime can give (`ForeignAnswers.has`, a parameter);
* each argument that the answer shares gets one more reference, and each owned argument that the
  function releases is released;
* everything else that the call does to the heap is the allocation of the answer.

So the step keeps every object that the caller holds. The contract of the C function is the same
relation on C memory. A function belongs in a table only if its C text has these effects.

**The answers of the runtime are a parameter.** The declared type of a function has more objects than the
function can return: `IO.getRandomBytes 0` never answers one byte. So no text here says that an answer of
the type occurs. A step has the answers of `gives : ForeignAnswers`, the contract has the same ones, and a
claim holds for every `gives`. For the real runtime take its own calls and any relation whose answers they can
give (`Contract.CanGive`). `Contract.ownAnswers` is the largest one.
-/

namespace CertiLean.Source.Model

open CertiLean.Runtime

/-- How the C function takes one parameter of the Lean signature. -/
inductive ForeignParam where
  /-- A type, a proof or the world, which the C call leaves out. -/
  | erased
  /-- An unboxed scalar of the kind under the bound of its type. -/
  | scalar (kind : ScalarKind) (count : Nat)
  /-- A borrowed object of the shape, which the function reads. -/
  | borrowed (shape : Shape)
  /-- An object of the shape, which the function reads and then releases. -/
  | owned (shape : Shape)
  /-- A borrowed external object: a file, a lock or a handle of the event loop. The runtime gives a
  new object of the type an atomic count when `shared`. -/
  | handle (shared : Bool)

namespace ForeignParam

/-- The C call has no argument for the parameter. -/
def isErased : ForeignParam → Bool
  | .erased => true
  | _ => false

/-- The function releases the argument. -/
def isOwned : ForeignParam → Bool
  | .owned _ => true
  | _ => false

/-- The function takes an external object. -/
def isHandle : ForeignParam → Bool
  | .handle _ => true
  | _ => false

/-- Some part of the shape that the function reads at the parameter has the property `p`. -/
def any (p : Shape → Bool) : ForeignParam → Bool
  | .borrowed shape | .owned shape => shape.any p
  | _ => false

/-- The answer may share the argument, a string. -/
def isText : ForeignParam → Bool
  | .borrowed .text | .owned .text => true
  | _ => false

/-- The argument `v` has the type of the parameter in the heap of `s`, and `x` is what the function
reads there. Of an external object it is the class: a relation of the answers can tell a lock from an
object that is no lock, and not one lock from another. What the function finds behind the pointer to
the C++ object is no part of the model, so an answer at one lock in some state is an answer at every
lock. -/
def Reads (s : State) : ForeignParam → Value → Answer → Prop
  | .erased, _, _ => False
  | .scalar kind count, v, x => ∃ n < count, v = .scalar (kind.of n) ∧ x = .scalar (kind.of n)
  | .borrowed shape, v, x | .owned shape, v, x => shape.Has [] x ∧ x.At s v
  | .handle shared, v, x => ∃ a o cls data, v = .heap a ∧ s.heap a = some o ∧
      o.header.tag = SpecialTag.external.encode ∧ o.payload = .external cls data ∧
      x = .external cls shared

end ForeignParam

/-- One foreign function: its Lean constant, its C name, its parameters and its result. -/
structure ForeignCall where
  name : Lean.Name
  symbol : String
  params : List ForeignParam
  result : Shape

/-- **The answers of the foreign calls, and the calls of the C functions that give them.** Every claim about
foreign calls holds for each such pair, and nothing is asked of it. So it can be the one of the real runtime:
the answers that its functions return, which has none for a lock call at an object that is no lock.

An answer does not depend on the memory or on earlier calls. So an answer of `has` is one for every memory
where the arguments spell the inputs. -/
structure ForeignAnswers where
  /-- A call of the function that reads the inputs can have the answer, in some state of the operating system
  and of the objects behind the handles. The source step of the call chooses among these answers. -/
  has : ForeignCall → List Answer → Answer → Prop
  /-- The C function has the call with these arguments in this memory, the returned word and the memory
  after it. The memory after a call depends on the order in which the function allocates, so it is part of
  the choice and not of the contract. -/
  runs : ForeignCall → List CompCert.V318.Concrete.Value → CompCert.V318.Concrete.Memory.State →
    CompCert.V318.Concrete.Value → CompCert.V318.Concrete.Memory.State → Prop

/-- No answer and no call. -/
def ForeignAnswers.none : ForeignAnswers := ⟨fun _ _ _ => False, fun _ _ _ _ _ => False⟩

namespace ForeignCall

/-- The parameters that the C call leaves out. -/
def dropped (c : ForeignCall) : List Bool := c.params.map ForeignParam.isErased

/-- The parameters that the C call has. -/
def visible (c : ForeignCall) : List ForeignParam := c.params.filter fun p => !p.isErased

/-- The function reads a part with the property `p`. -/
def reads (c : ForeignCall) (p : Shape → Bool) : Bool := c.visible.any (·.any p)

/-- The arguments that the answer may share, by their position in the C call. -/
def strings (c : ForeignCall) : List Nat :=
  (List.range c.visible.length).filter fun i => (c.visible[i]?).any ForeignParam.isText

/-- The arguments `vs` of the Lean call are those of the C call `args` with the erased ones between
them, and the function reads `inputs` there. -/
def Reads (s : State) : List ForeignParam → List Value → List Value → List Answer → Prop
  | [], vs, args, inputs => vs = [] ∧ args = [] ∧ inputs = []
  | p :: ps, vs, args, inputs => ∃ v rest, vs = v :: rest ∧
      if p.isErased then Reads s ps rest args inputs else
        ∃ args' x inputs', args = v :: args' ∧ inputs = x :: inputs' ∧ p.Reads s v x ∧
          Reads s ps rest args' inputs'

/-- The arguments of the C call that the function releases. -/
def released {α : Type} (c : ForeignCall) (args : List α) : List α :=
  (c.visible.zip args).filterMap fun (p, v) => if p.isOwned then some v else none

/-- One release after the other. -/
def Releases : List Value → State → State → Prop
  | [], s, t => t = s
  | v :: vs, s, t => ∃ u, SynchronousRelease [v] s [] u ∧ Releases vs u t

/-- **The step of a foreign call**, with the answers `allowed` on what the function reads. -/
def StepWith (c : ForeignCall) (allowed : List Answer → Answer → Prop) (vs : List Value)
    (s t : State) (r : Value) : Prop :=
  ∃ args inputs x u v, Reads s c.params vs args inputs ∧ c.result.Has c.strings x ∧
    allowed inputs x ∧ x.Fits ∧ Increments (x.kept.map (args.getD · (.tagged 0))) s u ∧
    Releases (c.released args) u v ∧ x.run args v = (t, r)

/-- An argument at the place of a string is an object. -/
theorem Reads.isObject {s : State} : ∀ {ps : List ForeignParam} {vs args : List Value}
    {inputs : List Answer}, Reads s ps vs args inputs → ∀ i,
      ((ps.filter fun p => !p.isErased)[i]?).any ForeignParam.isText = true →
      (args.getD i (.tagged 0)).IsObject
  | [], _, _, _, _, _, on => by simp at on
  | p :: ps, _, _, _, ⟨_, _, _, more⟩, i, on => by
    cases erased : p.isErased
    · rw [erased] at more
      obtain ⟨_, _, _, rfl, _, one, more⟩ := more
      rw [List.filter_cons_of_pos (by rw [erased]; rfl)] at on
      cases i with
      | zero =>
        have text : ∀ {v : Value} {x : Answer}, Shape.Has [] .text x → x.At s v → v.IsObject := by
          rintro _ _ (⟨_, rfl⟩ | ⟨_, member, _⟩) held
          · obtain ⟨_, _, _, _, _, rfl, -⟩ := held
            trivial
          · cases member
        have place : p = .borrowed .text ∨ p = .owned .text := by
          have on : p.isText = true := on
          unfold ForeignParam.isText at on
          split at on
          · exact .inl rfl
          · exact .inr rfl
          · cases on
        rcases place with rfl | rfl <;> exact text one.1 one.2
      | succ i => exact Reads.isObject more i on
    · rw [erased] at more
      rw [List.filter_cons_of_neg (by rw [erased]; decide)] at on
      exact Reads.isObject more i on

/-- **The result of a call is an object** when no alternative of the declared type is a scalar. -/
theorem StepWith.isObject {c : ForeignCall} {allowed : List Answer → Answer → Prop} {vs : List Value}
    {s t : State} {r : Value} (step : c.StepWith allowed vs s t r) (boxed : c.result.boxed = true) :
    r.IsObject := by
  obtain ⟨args, inputs, x, u, v, reads, has, _, _, _, _, eq⟩ := step
  have object := x.run_isObject (s := v)
    (fun i inside => reads.isObject i (List.mem_filter.mp (has.shared i inside)).2) (has.boxed boxed)
  rwa [eq] at object

/-- The result of a call is a scalar of the declared kind. -/
theorem StepWith.isScalar {c : ForeignCall} {allowed : List Answer → Answer → Prop} {vs : List Value}
    {s t : State} {r : Value} (step : c.StepWith allowed vs s t r) {kind : ScalarKind} {count : Nat}
    (scalar : c.result = .scalar kind count) : ∃ n, r = .scalar (kind.of n) := by
  obtain ⟨_, _, x, _, v, _, has, _, _, _, _, eq⟩ := step
  rw [scalar] at has
  obtain ⟨n, _, rfl⟩ := has
  exact ⟨n, (congrArg Prod.snd eq).symm⟩

end ForeignCall

end CertiLean.Source.Model
