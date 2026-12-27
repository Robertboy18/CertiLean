/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Runtime.CalledExternalsKey
public import CertiLean.EndToEnd.Claim.Retained.Bounds
public import CertiLean.EndToEnd.Closing.RetainedTotal
public import CertiLean.Simulation.Dispatcher

/-! # Unary retained results at the generated runtime

The inputs are one operand, possibly the field of a unary constructor with a given tag
(`retainedRoot`), between `before` and `after` erased parameters passed as tagged zeros
(`retainedImages`); `RetainedValue` admits the operands whose image fits. `retainedHelpers` and
`retainedExternals` list the projection accessors and the two increment externals `lean_inc` and
`lean_inc_ref`, and `retainedFunctional` shows that the externals called from the function and
these helpers are functional. `retainedHeader` transfers `CountedReachedRuns` from the inline
header program to the checked program, and `retainedUnary` proves `TotalCorrect` at
`GeneratedRuntime Interface.empty` from `CountedReachedRuns` at runtimes whose calls of
`retainedExternals` it has, the tree signature
of the parameters (`treeParameters`), the lookup of the function's definition in the program, the
call graph checks, the arity and the equation computed by `retainedResult?`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF CompCert.V318 Concrete Concrete.Runtime EmitC Source.Claim

/-- Input trees for a direct return or the field of a unary constructor.
The source constructor's index is the heap tag. -/
def retainedRoot {A : Type} (tag : Option Nat) (e : Encoding A) (a : A) : Image :=
  match tag with
  | none => e.image a
  | some t => .ctor t [e.image a]

/-- Admit exactly the inputs with a buildable tree for the selected source representation. -/
def RetainedValue {A : Type} (tag : Option Nat) (e : Encoding A) :=
  { a : A // (retainedRoot tag e a).Fits }

/-- Erased parameters before and after the operand use tagged zero. -/
def retainedImages {A : Type} (before after : Nat) (tag : Option Nat)
    (e : Encoding A) (a : RetainedValue tag e) :=
  List.replicate before (Image.tagged 0) ++
    (retainedRoot tag e a.val :: List.replicate after (.tagged 0))

/-- The operand and all erased placeholders have a common readback depth. -/
theorem retainedImages_valid {A : Type} (before after : Nat) (tag : Option Nat)
    (e : Encoding A) (a : RetainedValue tag e) :
    ∃ n, ∀ i ∈ retainedImages before after tag e a, i.Buildable n := by
  apply Image.fits_all
  intro i mem
  have zero : (Image.tagged 0).Fits := ⟨1, Nat.zero_lt_succ _⟩
  rcases List.mem_append.mp mem with erased | rest
  · cases (List.mem_replicate.mp erased).2; exact zero
  rcases List.mem_cons.mp rest with rfl | erased
  · exact a.property
  · cases (List.mem_replicate.mp erased).2; exact zero

/-- The projection calls exactly the accessor chain in the header. -/
def retainedHelpers (tag : Option Nat) (ids : ProjectionHeaderClight.Identifiers) :
    List Clight.Ident :=
  if tag.isSome then [ids.objectGet, ids.objectPointerData, ids.toCtor] else []

/-- The only externals allowed by this fragment are increments. -/
def retainedExternals : List Clight.ExternalFunction :=
  [RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc",
    RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc_ref"]

/-- Both variants of the increment are functional, also when using the projection header. -/
theorem retainedFunctional (input : Input) {tag : Option Nat}
    {ids : ProjectionHeaderClight.Identifiers}
    (checked : calledExternalsCheckKey input.program
      (input.identifier :: retainedHelpers tag ids) retainedExternals = true) :
    ClightSemantics.ExternalsFunctional (clightModel input.program
      (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids))
      (CalledExternals input.program (input.identifier :: retainedHelpers tag ids)) := by
  intro external _ _ _ _ _ _ _ _ h left right
  have func : ClightSemantics.ExternalsFunctional (clightModel input.program
      (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)) GeneratedRuntime.Payload :=
    GeneratedRuntime.externalsFunctional excludesOn_empty
  refine func ?_ left right
  have member := mem_of_calledExternalsCheck (calledExternalsCheck_of_key checked) h
  simp only [retainedExternals, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [GeneratedRuntime.Payload, RefCountRuntimeLayer.Payload]

/-- Transfer the reached claim along the compiler's checked-program equality. -/
theorem retainedHeader (input : Input) (inline : input.inlineClosure = true)
    {primitives : CertiLean.Runtime.Primitives}
    (runs : CountedReachedRuns (input.headerProgram inline) (fun _ _ => input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection primitives
      (nonvoidEntries input.declaration.params.toList) input.function input.declaration input.code) :
    CountedReachedRuns input.program (fun _ _ => GeneratedRuntime Concrete.Runtime.Interface.empty
      input.program Program.GeneratedMainInlineHeader.identifiers.projection)
      Program.GeneratedMainInlineHeader.identifiers.projection primitives
      (nonvoidEntries input.declaration.params.toList) input.function input.declaration input.code := by
  rw [input.program_eq_headerProgram inline]
  exact runs

/-- Unary source correctness for a direct return or a retained field.
The equation relates the original Lean function to the result computed by the
actual LCNF. All graph, ABI and result premises are kernel reduction checks. -/
theorem retainedUnary (input : Input) (ids : ProjectionHeaderClight.Identifiers) {primitives : CertiLean.Runtime.Primitives}
    {base : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    (runs : CountedReachedRuns input.program base ids
      primitives (nonvoidEntries input.declaration.params.toList) input.function
      input.declaration input.code)
    (included : ∀ allocation heap, (base allocation heap).IncludedOn (· ∈ retainedExternals)
      (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids))
    (signature : treeParameters input.declaration.params.toList
      (input.function.parameters.map Prod.snd) = true)
    (entry : lookupKey input.identifier.toNat input.program.input.definitions =
      some (.function (.internal input.function)))
    (tag : Option Nat)
    (closed : callsClosedCheckKey input.program (input.identifier :: retainedHelpers tag ids) = true)
    (checked : calledExternalsCheckKey input.program (input.identifier :: retainedHelpers tag ids) retainedExternals = true)
    (before after : Nat) (size : before + (after + 1) = input.declaration.params.toList.length)
    {A B : Type} (enc : Encoding A) (out : Encoding B) (f : A → B)
    (computed : ∀ a, retainedResult? input.declaration.params.toList
      (retainedImages before after tag enc a) input.code = some (out.image (f a.val))) :
    TotalCorrect (clightMemorySystem input.program (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids) input.function)
      ((runs.treeInputs (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids)
        input.emptyInitialWorld signature (fun _ => .undefined)
        (fun a => (retainedImages before after tag enc a).map Image.tree)
        (fun _ => by simp [retainedImages, size])
        (by
          intro a tree member
          obtain ⟨n, fit⟩ := retainedImages_valid before after tag enc a
          obtain ⟨i, mem, rfl⟩ := List.mem_map.mp member
          exact (fit i mem).builds _ _)).atCalls fun _ _ h => h)
      ((MemRep.image ids out).outputs input.program (GeneratedRuntime Concrete.Runtime.Interface.empty input.program ids))
      (fun a => f a.val) := by
  exact runs.totalCorrect_of_retained _ input.emptyInitialWorld signature
    (fun allocation heap => (included allocation heap).mono fun _ =>
      mem_of_calledExternalsCheck (calledExternalsCheck_of_key checked))
    (fun _ _ => externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
      (callsClosedCheck_of_key closed))
    (externalCallsClosed_of_callsClosedCheck input.programCertificate.definitionNamesNodup
      (callsClosedCheck_of_key closed))
    (input.retainedFunctional checked)
    ⟨_, List.mem_cons_self, lookup_of_lookupKey entry⟩ (retainedImages before after tag enc) out
    (fun a => f a.val) (fun _ => by simp [retainedImages, size])
    (retainedImages_valid before after tag enc) computed

end CertiLean.EndToEnd.Closing.Input
