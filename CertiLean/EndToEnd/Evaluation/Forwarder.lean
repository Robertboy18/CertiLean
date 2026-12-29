/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Partial

/-!
# Returning a function through an anonymous forwarding closure

Lean can lift `fun x => f x` to an entry with no source declaration of its
own. Check the entry's Clight body as well as the producer. Saturating the
resulting closure supplies the captured function first, then the new words.
The entry must send precisely those words to the matching application primitive.
The theorem about construction needs no hypothesis about applying the function.
-/

@[expose] public section

namespace CertiLean.EmitC.Partial.Forwarder

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
open ClosureApplicationRuntimeLayer ClosureApplicationHeaderClight

local notation "ctx" => LP64ClightContext.context

/-- Recover the entry and the layout of its single call. All details are
checked by `Checked` against the actual definition in the program. -/
def candidate : Clight.Fundef → Option (Clight.Function × Layout)
  | .internal fn => (DirectCall.inspect fn).map (fn, ·)
  | .external .. => none

/-- The entry takes the same live word sequence as the application primitive. -/
def identitySlots (n : Nat) : Slots n :=
  ⟨n, List.range n, List.length_range, List.nodup_range, by
    apply List.all_eq_true.mpr
    exact fun _ h => decide_eq_true (List.mem_range.mp h)⟩

/-- Every input word occurs once, at its own position. -/
theorem selects (xs : List Value) {n : Nat} (size : n = xs.length) :
    (identitySlots n).Selects xs xs := by
  subst n
  refine ⟨rfl, ?_⟩
  change (List.range xs.length).map (fun i => xs[i]?) = xs.map some
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_range]
  exact List.getElem?_eq_getElem (by simpa using hi)

/-- The addressed function is a call and return with no argument processing.
Check its signature, the application symbol, its external definition and all
the arguments. -/
structure Checked (i : Closing.Input) (df : Clight.Fundef) (n : FixedArity)
    (fn : Clight.Function) (l : Layout) : Prop where
  internal : df = .internal fn
  abi : functionType fn = calleeFunctionType (n.value + 1)
  shape : l.Matches object fn
  order : (identitySlots (n.value + 1)).Matches l
  symbol : l.callee = LP64ClightContext.sourceIdentifier (fixedSpec ctx n).name
  called : lookupKey l.callee.toNat i.program.input.definitions =
    some (.function (.external (applyExternal ctx n) (signature l.operands) object
      Clight.defaultCallingConvention))

/-- Any postcondition of the application primitive that survives the local
stack frame also holds after calling the forwarding entry. The hypothesis
mentions the primitive and its exact arguments, never the entry itself. -/
def Forwards (p : CheckedProgram) (n : FixedArity) (fn : Clight.Function) : Prop :=
  functionType fn = calleeFunctionType (n.value + 1) ∧
  ∀ (rt : Interface) (m : Memory.State) (f : Value) (args : List Value)
    (post : Memory.State → Value → Prop),
    args.length = n.value →
    (∀ v ∈ f :: args, CastedValue (clightModel p rt) object v) →
    (∀ body, m.PreservesExistingBlocks body → ∃ tr v exit,
      rt.externalCall (applyExternal ctx n) (f :: args) body tr v exit ∧
      body.PreservesBlocksOutside m.validBlock exit ∧
      CastedValue (clightModel p rt) object v ∧ ∀ final, Leaves m body exit final → post final v) →
    ∃ final v, m.PreservesBlocksOutside m.validBlock final ∧ post final v ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) (f :: args) .stop m) tr (.returning v .stop final)

variable {i : Closing.Input} {df : Clight.Fundef} {n : FixedArity}
  {fn : Clight.Function} {l : Layout}

/-- The actual body passes the captured function and supplied arguments in order. -/
theorem Checked.forwards (ok : Checked i df n fn l) : Forwards i.program n fn := by
  refine ⟨ok.abi, ?_⟩
  intro rt m f args post len cast applyCall
  have size : n.value + 1 = (f :: args).length := by rw [List.length_cons, len]
  have passed := Slots.passes ok.order (selects _ size) i.program rt
  apply DirectCall.executes ok.shape (.pointer _ _) i.programCertificate.definitionNamesNodup
    (EndToEnd.mem_of_lookup (lookup_of_lookupKey ok.called)) rfl
    (ok.order.1.trans size) passed cast (fun _ h => h)
  intro body kept
  obtain ⟨tr, v, exit, called, frame, result, done⟩ := applyCall body kept
  exact ⟨exit, v, frame, result, done, DirectCall.external called⟩

universe u v w

/-- A field projection on each result gives an injective observation
of the entire dependent function, at every argument. -/
theorem observe {X : Sort u} {A : X → Sort v} {B : X → Sort w}
    (project : ∀ x, A x → B x) (faithful : ∀ x, Function.Injective (project x)) :
    Function.Injective (fun f : ∀ x, A x => fun x => project x (f x)) := by
  intro f g same
  exact funext fun x => faithful x (congrFun same x)

/-- A call returns the captured source function through an injective view
of the result. The actual entry of that same closure forwards every call. -/
def Computes (i : Closing.Input) (name : Lean.Name) (symbol : Clight.Ident)
    (fn : Clight.Function) (n : FixedArity) (s : Slots 1)
    {A : Sort u} {B : Sort v} (f : A) (view : B → A) (result : B) : Prop :=
  Partial.Computes i name symbol (.internal fn) (n.value + 1) [false] s
    (fun a : A => a) f view result ∧ Forwards i.program n fn

/-- Check both halves of a lifted eta expansion without ascribing a Lean
definition to the compiler-generated entry. -/
theorem total {producer : Layout} {ops : List Operand} {name : Lean.Name} {s : Slots 1}
    (entry : Checked i df n fn l)
    (ready : Ready i producer df (n.value + 1) ops name [false] s)
    {A : Sort u} {B : Sort v}
    (f : A) (view : B → A) (inj : Function.Injective view) (result : B)
    (source : f = view result) :
    Computes i name producer.callee fn n s f view result := by
  rw [entry.internal] at ready
  exact ⟨Partial.total (B := fun _ : A => A) ready (fun a => a) f view inj result source,
    entry.forwards⟩

end CertiLean.EmitC.Partial.Forwarder
