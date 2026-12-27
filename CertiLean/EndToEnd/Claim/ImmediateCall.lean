/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Claim.ObjectCall
public import CertiLean.Simulation.Claim.TotalNat

/-!
# Lean source → C correctness on immediate arguments, in every runtime interface

The callee route to total correctness on immediate arguments (`Source.Claim.Immediate`: scalars, and natural
numbers below the small-`Nat` bound `2 ^ 63` as the tagged words `lean_box(n)`), with a scalar or a
tagged `Nat` result or the result `lean_box(0)` of a type with one value, in every runtime
interface, from the run of the call in the silent runtime
interface `runtime.silent` (`Concrete.Runtime.Interface.silent`, no external call):

* `Source.Claim.totalCorrect_of_silentClosedBody`: a body of a closed module whose refinement holds
  in `runtime.silent` (a `ClightCallRun` there), on related arguments with a readback equation:
  the call has a run in `runtime.silent` with the Clight value of its result
  (`Source.Claim.callRun_of_closedBody`), which is an internal run in every runtime interface
  `runtime`, so total correctness holds in `runtime` (`Source.Claim.totalCorrect_of_silentStopRuns`), with
  no closure of the Clight function under its calls. The run calls no external function: a
  header function whose large branch is an external call (`lean_unsigned_to_nat`,
  `lean_usize_to_nat`, whose large branch calls `lean_big_usize_to_nat`) takes its small branch.
* `Source.Claim.holds_of_valueRelation_tagged`: a Clight value related to `.tagged n` is
  `lean_box(n)` with `n < 2 ^ 63` (`MemRep.nat`).
* `Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates` (a scalar result) and
  `Closing.Input.CalleeEntryReady.totalCorrect_of_silentTaggedImmediates` (a tagged result
  `lean_box(index b)` for an injective `index`; a `Nat` at `index := id`,
  `Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates`, and a result type with
  one value at `index := fun _ => 0`):
  the callee route of an input with its entry facts, the facts of its body and header-table
  functions or narrow conversions linked to it (`Header.ExternLink`), from the body validation at
  `runtime.silent` (`Closing.Input.CalleeEntryReady.callRuns_linked_at`), the readback equation
  of the declaration on the source values of the arguments, their generated types and the casts of
  their Clight values: total correctness in every runtime interface `runtime`, over the Clight values of the
  arguments (with `Source.Claim.argumentsRelation_immediates`). The body validation of the profile
  `Concrete.Runtime.BodyProfile.everyRuntime`, which has no fact of a layer of the runtime, holds at
  `runtime.silent` (`Tactic.Certify.calleeNatTotalTheorem?`).
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- **Total correctness at every runtime for a body of a closed module, from its refinement in the silent
runtime.** Let every terminating run of the body `code` in the model of
`Model.prims.closeCalls P`, entered from a state `state` on arguments of the parameter types of
`declaration` bound in the frame `Model.enter state`, be a `ClightCallRun` of `function` in the
silent runtime interface `runtime.silent` from `state` to `Model.leave state bodyState`, let
`declaration` be a declaration of `P` with the body `code`, and the bodies of `P` have lexically
scoped join points. If every world relates the source arguments `source a` to the Clight
arguments `clight a`, the source arguments have the parameter types of `declaration`, the Clight
arguments are fixed by the casts to the parameter types of `function` in `runtime.silent`, every
Clight value related to `res b` in a world holds `b` by `Rep`, and for every `a` the denotation of
`declaration` (`Readback.declDenote`) under the closed summaries of `P` over
`closeCallsSummaries P` at some fuel answers the call on `source a` from the empty state with
`res (f a)`, then in every runtime interface `runtime` every execution of `clightSystem` from a
call on `clight a` with a call continuation ends, and every outcome at which it ends holds
`f a` by `Rep`: the run of the call in `runtime.silent` (`callRun_of_closedBody`) is the one
execution in `runtime` (`totalCorrect_of_silentStopRuns`). -/
theorem totalCorrect_of_silentClosedBody {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    (refines :
      ∀ arguments state entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Model.prims.closeCalls P))
            declaration.params.toList arguments (Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Model.prims.closeCalls P)) .empty entryState code
            (.returned result bodyState) →
        ClightCallRun program runtime.silent projectionIds function resultTyped arguments state
          (Model.leave state bodyState) result)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {source : A → List CertiLean.Runtime.Value} {clight : A → List Concrete.Value}
    (related : ∀ a (allocation : BlockAllocation),
      allocation.ArgumentsRelation (source a) (clight a))
    {res : B → CertiLean.Runtime.Value} {Rep : B → Concrete.Value → Prop}
    {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    (represents : ∀ b (allocation : BlockAllocation) v,
      allocation.ValueRelation (res b) v → Rep b v)
    {f : A → B}
    (typed : ∀ a, ParametersTyped declaration.params.toList (source a))
    (casted : ∀ a memory, ArgumentsCasted program runtime.silent memory
      (function.parameters.map Prod.snd) (clight a))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration (source a)
          CertiLean.Runtime.State.empty).map Prod.snd =
        some (res (f a))) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime clight)
      (clightValueOutputs program runtime Rep distinguishes) f :=
  totalCorrect_of_silentStopRuns fun a memory =>
    let ⟨_, answered⟩ := readback a
    let ⟨_, run⟩ := callRun_of_closedBody refines mem value joinsScoped (typed a) answered
    let ⟨v, finalMemory, finalAllocation, _, steps, _, _, _, valueRelated, _⟩ :=
      run (fun _ => False) (BlockAllocation.entry memory.nextBlock) memory (clight a) function
        (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
        (AllocationStateRelation.ofEmptyHeap rfl rfl) (fun _ h => h.elim) (related a _)
        (casted a memory)
    let ⟨before, returned⟩ := steps.returning_of_callReturn
    ⟨v, before, finalMemory, returned, represents _ finalAllocation v valueRelated⟩

/-- A Clight value related to the tagged natural number `.tagged n` in a world is `lean_box(n)`,
with `n` below the small-`Nat` bound: it holds `n` by `MemRep.nat` (whose memory argument is not
used). -/
theorem holds_of_valueRelation_tagged {allocation : BlockAllocation} {n : Nat}
    {v : Concrete.Value} (related : allocation.ValueRelation (.tagged n) v) :
    MemRep.nat.holds Memory.empty n v := by
  cases related.representation with
  | tagged _ fits => exact ⟨fits, rfl⟩

end CertiLean.Source.Claim

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Source CertiLean.Source.Claim

variable {input : Closing.Input}

/-- **Lean source → C correctness for the callee route on immediate arguments with a scalar result, in every
runtime interface.** For an input whose `CalleeEntryReady` holds, the facts `body` of its body
(`CalleeBody`), a list `links` of extern names with Clight functions, each the function of the
table body or of the narrow conversion of its name (`Header.ExternLink`), and a body with lexically
scoped join points (`bodyScoped`), the body validation in the silent runtime interface
`runtime.silent` at the projection identifiers `projectionIds` over the function map
`input.linkedFunctions links` (`bodyReady`) gives the refinement there
(`CalleeEntryReady.callRuns_linked_at`), and with the generated types of the source values of the
immediate arguments `enc a` that fit, the casts of their Clight values and the readback equation of
the declaration, total correctness in every runtime interface `runtime` with the scalar result `res (f a)`
(`totalCorrect_of_silentClosedBody`, with the immediates related to their Clight values in every
world by `argumentsRelation_immediates`). -/
theorem CalleeEntryReady.totalCorrect_of_silentImmediates {A B : Type}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime.silent projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links) (ready.callee body input.program runtime.silent) input.code)
    (bodyScoped : Guard.scopedOk [] input.code = true)
    {enc : A → List Immediate} (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits)
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, ParametersTyped input.declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted input.program runtime.silent memory
      (input.function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries [input.declaration] (closeCallsSummaries [input.declaration])
            Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((enc a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd =
        some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (enc a).map Immediate.clight)
      (clightOutputs input.program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_silentClosedBody (P := [input.declaration]) (projectionIds := projectionIds)
    (ready.callRuns_linked_at body links linked runtime.silent projectionIds bodyReady)
    (List.mem_singleton_self _) ready.value
    (by
      intro d member body value
      rw [List.mem_singleton] at member
      subst member
      rw [ready.value] at value
      cases value
      exact bodyScoped)
    (fun a allocation => argumentsRelation_immediates allocation (enc a) (fits a))
    (res := fun b => .scalar (res b))
    (distinguishes := fun b b' _ h h' => inj b b' (h.symm.trans h'))
    (fun _ _ _ related => related.representation.target_unique (valueRelation_scalarValue _ _))
    typed casted readback

/-- **Lean source → C correctness for the callee route on immediate arguments with a tagged result, in every
runtime interface.** `CalleeEntryReady.totalCorrect_of_silentImmediates` for a body whose readback
equation answers the tagged natural number `.tagged (index (f a))`, for an injective `index`: in
every runtime interface `runtime` every execution of `clightSystem` from a call on the Clight
values of the immediates `enc a` with a call continuation ends, and every outcome at which it ends
is `.long (taggedWord (index (f a)))`, `lean_box(index (f a))`, with
`index (f a) < smallNatBound lean64` (`MemRep.nat` at `index (f a)`, by
`holds_of_valueRelation_tagged`). A `Nat` result is `index := id`
(`CalleeEntryReady.totalCorrect_of_silentNatImmediates`), and a result type with one value is
`index := fun _ => 0`, whose outcome is `lean_box(0)`. The run in `runtime.silent` calls no
external function, so a header function that would call `lean_big_usize_to_nat` on a large value
takes its small branch. -/
theorem CalleeEntryReady.totalCorrect_of_silentTaggedImmediates {A B : Type}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime.silent projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links) (ready.callee body input.program runtime.silent) input.code)
    (bodyScoped : Guard.scopedOk [] input.code = true)
    {enc : A → List Immediate} (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits)
    {index : B → Nat} (injective : ∀ b b', index b = index b' → b = b') {f : A → B}
    (typed : ∀ a, ParametersTyped input.declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted input.program runtime.silent memory
      (input.function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries [input.declaration] (closeCallsSummaries [input.declaration])
            Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((enc a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd =
        some (.tagged (index (f a)))) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (enc a).map Immediate.clight)
      (clightValueOutputs input.program runtime (fun b => MemRep.nat.holds Memory.empty (index b))
        fun b b' v h h' => injective b b' (MemRep.nat.functional Memory.empty _ _ v h h')) f :=
  totalCorrect_of_silentClosedBody (P := [input.declaration]) (projectionIds := projectionIds)
    (ready.callRuns_linked_at body links linked runtime.silent projectionIds bodyReady)
    (List.mem_singleton_self _) ready.value
    (by
      intro d member body value
      rw [List.mem_singleton] at member
      subst member
      rw [ready.value] at value
      cases value
      exact bodyScoped)
    (fun a allocation => argumentsRelation_immediates allocation (enc a) (fits a))
    (res := fun b => .tagged (index b))
    (fun _ _ _ related => holds_of_valueRelation_tagged related) typed casted readback

/-- **Lean source → C correctness for the callee route on immediate arguments with a tagged `Nat` result, in
every runtime interface.** `CalleeEntryReady.totalCorrect_of_silentTaggedImmediates` at
`index := id`: in every runtime interface `runtime` every execution of `clightSystem` from a call
on the Clight values of the immediates `enc a` with a call continuation ends, and every outcome at
which it ends is `.long (taggedWord (f a))`, `lean_box(f a)`, with `f a < smallNatBound lean64`
(`MemRep.nat`). -/
theorem CalleeEntryReady.totalCorrect_of_silentNatImmediates {A : Type}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime.silent projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links) (ready.callee body input.program runtime.silent) input.code)
    (bodyScoped : Guard.scopedOk [] input.code = true)
    {enc : A → List Immediate} (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits) {f : A → Nat}
    (typed : ∀ a, ParametersTyped input.declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted input.program runtime.silent memory
      (input.function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries [input.declaration] (closeCallsSummaries [input.declaration])
            Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((enc a).map Immediate.source)
          CertiLean.Runtime.State.empty).map Prod.snd =
        some (.tagged (f a))) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (enc a).map Immediate.clight)
      (clightValueOutputs input.program runtime (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) f :=
  ready.totalCorrect_of_silentTaggedImmediates body links linked runtime projectionIds bodyReady
    bodyScoped fits (index := id) (fun _ _ h => h) typed casted readback

end CertiLean.EndToEnd.Closing.Input
