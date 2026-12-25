/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Contract.BigSizeToInt
import CertiLean.Contract.Nat.Compare
import CertiLean.Simulation.Contract.Route
import CertiLean.Simulation.Dispatcher
import CertiLean.Tactic.Axioms

/-!
# Tests for the runtime contracts (`Simulation.Contract`)

* Every declaration of `MpzGhost`, `Contract` and `ContractLayer` depends on no axiom outside
  `propext`, `Classical.choice` and `Quot.sound`.
* The concrete runtime: the contract layer over the compiler IR → C refinement runtime `EndToEnd.dispatcher program`
  includes the layer at every ghost and keeps every data rule of the dispatcher; adding rules
  keeps the layer, and extending it again gives back the same runtime.
* The concrete ghost: `MpzGhost.ofHeap` ties the heap of a state holding one MPZ object for
  `2^64` at address `0`, mapped to block `2`.
* Non-vacuity: from that state, the source step `Nat.decEq [2^64, 5]` runs, and the link answers
  it by a call of `lean_nat_big_eq` on the pointer and `lean_box 5` that returns `0`; the rule of
  `lean_nat_big_eq` admits that call and no other result or final memory; from the empty state,
  `Nat.decLt [3, 5]` runs on two tagged words and the link takes the word comparison.
* Non-vacuity on `Int`: with an MPZ object for `-2^40` at address `0`, the source step
  `Int.decEq [-2^40, -3]` runs, the link answers it by a call of `lean_int_big_eq` that returns
  `0`, and the rule of `lean_int_big_eq` admits that call; from the empty state,
  `Int.decEq [-3, -3]` on two tagged words takes the word comparison.
* The statements of the `Nat` comparisons over `MpzGhost.natOf` and natural numbers are
  corollaries of the comparison family, at `c.domain = .nat`.
* The memory-reading invariant along a body: the big allocation, the big state and every memory
  satisfy `MpzTied` at the ghost `MpzGhost.withWord` of the big state (`MpzGhost.withWord_mpzTied`);
  calls that refine refine under the invariant that always holds, and the call outcome of a
  `ClightCallRun` (`LetCallOutcome.nonempty_of_callRun_of_avoids` with a `ClightCallRun`) is the instance
  of the outcome of a `ClightCallRunWhen` at that invariant.
* The call route over a concrete program: at the runtime with the contracts at the ghost
  `MpzGhost.withWord` of the big state, the comparisons of `NatComparison.slicesProgram` refine
  under `MpzTied` for the empty module, with no premise left (`NatComparison.callsRefineAt_prim`).
* The contract route of a body: `let r := Nat.decEq a b; return r` passes `ContractLine.check []`
  in the empty module, the same body with `Nat.add` passes it and fails it when `Nat.add` is an
  excluded name, and `let r := Int.ofNat a; return r` passes it.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract

#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.Contract
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.ContractLayer

/-! ## The concrete runtime -/

/-- The compiler IR → C refinement runtime with the contracts. -/
def contractDispatcher (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  ContractLayer.extend (CertiLean.EndToEnd.dispatcher program) ghost

/-- It includes the contract layer. -/
theorem contractDispatcher_includes (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.Includes (contractDispatcher program ghost) ghost :=
  ContractLayer.includes_extend _ _

/-- It keeps every data rule of the dispatcher. -/
theorem contractDispatcher_data (program : CheckedProgram) (ghost : MpzGhost) :
    DataRuntimeIncludes (contractDispatcher program ghost) program
      CertiLean.EndToEnd.dispatcherIds :=
  (CertiLean.EndToEnd.dataRuntimeIncludes_dispatcher program).lift _

/-- Adding further rules to it keeps the contract layer. -/
theorem contractDispatcher_lift (program : CheckedProgram) (ghost : MpzGhost)
    (added :
      Clight.ExternalFunction → List Value → Memory.State →
        (contractDispatcher program ghost).Trace → Value → Memory.State → Prop) :
    ContractLayer.Includes (externalUnion (contractDispatcher program ghost) added) ghost :=
  (contractDispatcher_includes program ghost).lift added

/-- Extending it again with the contracts gives back the same runtime. -/
theorem contractDispatcher_extend (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.extend (contractDispatcher program ghost) ghost =
      contractDispatcher program ghost :=
  ContractLayer.extend_eq_of_includes (ContractLayer.includesOf_extend _ _)

/-! ## The concrete ghost -/

/-- A state whose heap holds one MPZ object for `2^64` at address `0`. -/
def bigState : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocate (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 64))).1

/-- The block allocation that maps address `0` to block `2`. -/
def bigAllocation : BlockAllocation where
  sourceNext := 1
  targetNext := .bit1 .one
  embedding := {
    toBlock := fun _ => .bit0 .one
    maps_below := fun _ => by decide
    injective_below := fun {left right} (hl : left < 1) (hr : right < 1) _ =>
      (Nat.lt_one_iff.mp hl).trans (Nat.lt_one_iff.mp hr).symm }

theorem bigState_ties (memory : Memory.State) :
    (MpzGhost.ofHeap bigAllocation bigState.heap).Ties bigAllocation bigState.heap memory :=
  MpzGhost.ofHeap_ties _ _ _

/-! ## Non-vacuity -/

theorem big_natRep : CertiLean.Source.Model.NatRep bigState (2 ^ 64) (.heap 0) :=
  Or.inr ⟨by decide, 0, _, rfl, rfl, rfl⟩

theorem five_natRep (state : CertiLean.Runtime.State) :
    CertiLean.Source.Model.NatRep state 5 (.tagged 5) :=
  Or.inl ⟨by decide, rfl⟩

theorem big_related : bigAllocation.ValueRelation (.heap 0) (.pointer (.bit0 .one) Offset.zero) :=
  EmbeddedValueRelation.heap_iff.mpr ⟨by decide, rfl⟩

theorem tagged_related (allocation : BlockAllocation) {n : Nat}
    (fits : n < CertiLean.Source.Model.bound) :
    allocation.ValueRelation (.tagged n) (.long (taggedWord n)) :=
  ⟨.tagged n fits, trivial⟩

/-- The source step of `Nat.decEq [2^64, 5]` from `bigState`. -/
theorem big_step :
    CertiLean.Source.Model.Prim NatComparison.eq.source [.heap 0, .tagged 5] bigState bigState
      (CertiLean.Source.Model.boolVal false) :=
  .natDecEq big_natRep (five_natRep bigState)

/-- The link answers it by a call of `lean_nat_big_eq` that returns `0`, at the compiler IR → C refinement runtime
with the contracts and the concrete ghost. -/
theorem big_external (program : CheckedProgram) (memory : Memory.State) :
    (contractDispatcher program (MpzGhost.ofHeap bigAllocation bigState.heap)).externalCall
      NatComparison.eq.entry.external
      [.pointer (.bit0 .one) Offset.zero, .long (taggedWord 5)] memory
      (contractDispatcher program (MpzGhost.ofHeap bigAllocation bigState.heap)).emptyTrace
      (.int 0) memory := by
  obtain ⟨-, target, inline, related⟩ :=
    NatComparison.inline_of_prim (contractDispatcher_includes program _) .eq
      (bigState_ties memory) big_step big_related (tagged_related bigAllocation (by decide))
  have target_eq : target = .int 0 :=
    related.target_unique (NatComparison.boolResult_related bigAllocation false)
  subst target_eq
  rcases inline with ⟨_, _, pointer, -⟩ | ⟨-, call⟩
  · cases pointer
  · exact call

/-- The rule of `lean_nat_big_eq` admits the call on the pointer to `2^64` and `lean_box 5` that
returns `0` and leaves the memory unchanged. -/
theorem big_rule (memory : Memory.State) :
    NatComparison.eq.Rule (MpzGhost.ofHeap bigAllocation bigState.heap)
      [.pointer (.bit0 .one) Offset.zero, .long (taggedWord 5)] memory (.int 0) memory :=
  ⟨_, _, 2 ^ 64, 5, rfl, fun both => both.1,
    NumberDomain.read_of_rep .nat (bigState_ties memory) ⟨2 ^ 64, rfl, big_natRep⟩ big_related,
    NumberDomain.read_of_rep .nat (bigState_ties memory) ⟨5, rfl, five_natRep bigState⟩
      (tagged_related bigAllocation (by decide)),
    rfl, rfl⟩

/-- Every call the rule admits on those arguments returns `0` and leaves the memory unchanged. -/
theorem big_rule_unique {memory finalMemory : Memory.State} {result : Value}
    (call : NatComparison.eq.Rule (MpzGhost.ofHeap bigAllocation bigState.heap)
      [.pointer (.bit0 .one) Offset.zero, .long (taggedWord 5)] memory result finalMemory) :
    result = .int 0 ∧ finalMemory = memory :=
  NatComparison.rule_det call (big_rule memory)

/-- From the empty state, `Nat.decLt [3, 5]` on two tagged words takes the word comparison. -/
theorem small_inline (program : CheckedProgram) (ghost : MpzGhost) (memory : Memory.State)
    (allocation : BlockAllocation) :
    NatComparison.lt.Inline (contractDispatcher program ghost)
      (.long (taggedWord 3)) (.long (taggedWord 5)) memory (.int 1) := by
  have ties : ghost.Ties allocation CertiLean.Runtime.State.empty.heap memory :=
    fun _ _ _ _ found => by simp [CertiLean.Runtime.State.empty,
      CertiLean.Runtime.Heap.empty] at found
  obtain ⟨-, target, inline, related⟩ :=
    NatComparison.inline_of_prim (contractDispatcher_includes program ghost) .lt ties
      (.natDecLt (a := 3) (b := 5) (Or.inl ⟨by decide, rfl⟩) (five_natRep _))
      (tagged_related allocation (n := 3) (by decide)) (tagged_related allocation (by decide))
  have target_eq : target = .int 1 :=
    related.target_unique (NatComparison.boolResult_related allocation true)
  exact target_eq ▸ inline

/-! ## The memory-reading invariant along a body -/

/-- At the entry, the big allocation, the big state and every memory satisfy the memory-reading
invariant at the ghost `MpzGhost.withWord` of the big state. -/
theorem bigState_mpzTied (memory : Memory.State) :
    MpzTied (MpzGhost.withWord bigAllocation bigState.heap) bigAllocation bigAllocation bigState
      memory :=
  MpzGhost.withWord_mpzTied _ _ _

/-- Calls that refine refine under the invariant that always holds. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {functions : Lean.Name → Option Clight.Function}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefine program runtime projectionIds P functions calls) :
    CallsRefineWhen (fun _ _ => True) program runtime projectionIds P functions calls :=
  refines.when fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The statement of `LetCallOutcome.nonempty_of_callRun_of_avoids` with a `ClightCallRun` of the
callee: its instance at the invariant that always holds. -/
example
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState evaluatedState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {sourceResult : Runtime.Value}
    {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop}
    {arguments : List Runtime.Value}
    {argumentValues : List Value}
    {block : Block}
    {reserved : Block → Prop}
    (initialRelation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState initialMemory)
    (run :
      ClightCallRun program runtime projectionIds function resultTyped arguments sourceState
        evaluatedState sourceResult)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (argumentsCasted :
      ArgumentsCasted program runtime initialMemory (function.parameters.map Prod.snd)
        argumentValues)
    (reads : ∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type))
    (byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type)
    (resultCasted : ∀ (laterAllocation : BlockAllocation) (value : Value),
      laterAllocation.ValueRelation sourceResult value →
        ClightSemantics.CastedValue (clightModel program runtime)
          destination.generatedLocal.binding.type value)
    (caller : Clight.Function)
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident)
    (avoids : allocation.embedding.Avoids reserved)
    (reservedValid : ∀ block, reserved block → initialMemory.validBlock block) :
    ∃ outcome : LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
        evaluatedState initialMemory destination sourceResult,
      initialMemory.PreservesReservedBlocks reserved outcome.callMemory ∧
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller targetLocals callerTemps continuation) initialMemory)
          traces
          (.executing caller .skip continuation targetLocals
            (callerTemps.set temporary outcome.resultValue) outcome.callMemory) := by
  obtain ⟨outcome, frame, -, steps⟩ :=
    LetCallOutcome.nonempty_of_callRun_of_avoids (good := fun _ _ _ => True) initialRelation
      (run.when fun _ _ _ _ _ _ _ => trivial) trivial argumentsRelated argumentsCasted reads
      destinationLookup byValue resultCasted caller callerTemps continuation temporary avoids
      reservedValid
  exact ⟨outcome, frame, steps⟩

end CertiLean.CompCert.V318.Concrete.Runtime

/-! ## The call route over a concrete program -/

/-- The comparisons of `NatComparison.slicesProgram` refine on the call route under the
memory-reading invariant at the ghost `MpzGhost.withWord` of the big state, at the dispatcher with
the contracts at that ghost, for the empty module. -/
theorem slices_callsRefineAt
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) :
    CallsRefineAt (MpzTied (MpzGhost.withWord bigAllocation bigState.heap) bigAllocation)
      NatComparison.slicesProgram
      (contractDispatcher NatComparison.slicesProgram
        (MpzGhost.withWord bigAllocation bigState.heap))
      projectionIds [] (NatComparison.functions (fun _ => true) NatComparison.slicesIdentifiers)
      CertiLean.Source.Model.prim :=
  NatComparison.callsRefineAt_prim (fun c _ => NatComparison.slice_slicesProgram c)
    (contractDispatcher_data _ _).isScalar (MpzGhost.withWord_framed _ _)
    (contractDispatcher_includes _ _) (fun _ member => nomatch member)

#print axioms big_external
#print axioms small_inline
#print axioms big_rule_unique
#print axioms slices_callsRefineAt
#print axioms bigState_mpzTied

/-! ## The contract route of a body -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF

/-- The body `let r := Nat.decEq a b; return r` passes the contract line check in the empty
module. -/
theorem decEq_contractLine :
    ContractLine.check [] []
      (.let { fvarId := ⟨`r⟩, binderName := `r, type := .const ``Bool []
              value := .fap ``Nat.decEq #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }
        (.return ⟨`r⟩)) = true := by
  decide

/-- The body `let r := Nat.add a b; return r` passes it, and fails it when `Nat.add` is an excluded
name. -/
theorem add_contractLine :
    ContractLine.check [] []
        (.let { fvarId := ⟨`r⟩, binderName := `r, type := .const ``Nat []
                value := .fap ``Nat.add #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }
          (.return ⟨`r⟩)) = true ∧
      ContractLine.check [``Nat.add] []
        (.let { fvarId := ⟨`r⟩, binderName := `r, type := .const ``Nat []
                value := .fap ``Nat.add #[.fvar ⟨`a⟩, .fvar ⟨`b⟩] }
          (.return ⟨`r⟩)) = false := by
  decide

/-- The body `let r := Int.ofNat a; return r` passes it: the premise `line` of the tied route
(`CalleeBodyReady.framedLocatedRecursive_mpzTied`) holds for a body that calls `Int.ofNat`. -/
example :
    ContractLine.check [] []
      (.let { fvarId := ⟨`r⟩, binderName := `r, type := .const ``Int []
              value := .fap ``Int.ofNat #[.fvar ⟨`a⟩] }
        (.return ⟨`r⟩)) = true := by
  decide

end CertiLean.CompCert.V318.Concrete.Runtime


/-! ## Non-vacuity on `Int` -/

/-- A state whose heap holds one MPZ object for `-2^40` at address `0`. -/
def negativeState : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocate
    { CertiLean.Runtime.HeapObject.initialMPZ 0 with payload := .mpz (-2 ^ 40) }).1

theorem negativeState_ties (memory : Memory.State) :
    (MpzGhost.ofHeap bigAllocation negativeState.heap).Ties bigAllocation negativeState.heap
      memory :=
  MpzGhost.ofHeap_ties _ _ _

theorem negative_intRep : CertiLean.Source.Model.IntRep negativeState (-2 ^ 40) (.heap 0) :=
  Or.inr ⟨by decide, 0, _, rfl, rfl, rfl⟩

theorem three_intRep (state : CertiLean.Runtime.State) :
    CertiLean.Source.Model.IntRep state (-3)
      (.tagged (CertiLean.Source.Model.intPayload (-3))) :=
  Or.inl ⟨by decide, rfl⟩

/-- The source step of `Int.decEq [-2^40, -3]` from `negativeState`. -/
theorem negative_step :
    CertiLean.Source.Model.Prim NatComparison.intEq.source
      [.heap 0, .tagged (CertiLean.Source.Model.intPayload (-3))] negativeState negativeState
      (CertiLean.Source.Model.boolVal false) :=
  .intDecEq negative_intRep (three_intRep negativeState)

/-- The link answers it by a call of `lean_int_big_eq` on the pointer and `lean_box` of the
payload of `-3` that returns `0`, at the compiler IR → C refinement runtime with the contracts and the concrete
ghost. -/
theorem negative_external (program : CheckedProgram) (memory : Memory.State) :
    (contractDispatcher program (MpzGhost.ofHeap bigAllocation negativeState.heap)).externalCall
      NatComparison.intEq.entry.external
      [.pointer (.bit0 .one) Offset.zero,
        .long (taggedWord (CertiLean.Source.Model.intPayload (-3)))] memory
      (contractDispatcher program (MpzGhost.ofHeap bigAllocation negativeState.heap)).emptyTrace
      (.int 0) memory := by
  obtain ⟨-, target, inline, related⟩ :=
    NatComparison.inline_of_prim (contractDispatcher_includes program _) .intEq
      (negativeState_ties memory) negative_step big_related
      (tagged_related bigAllocation (by decide))
  have target_eq : target = .int 0 :=
    related.target_unique (NatComparison.boolResult_related bigAllocation false)
  subst target_eq
  rcases inline with ⟨_, _, pointer, -⟩ | ⟨-, call⟩
  · cases pointer
  · exact call

/-- The rule of `lean_int_big_eq` admits that call, reading `-2^40` from the MPZ object and `-3`
from its tagged word; by `NatComparison.rule_det` it admits no other result or final memory. -/
theorem negative_rule (memory : Memory.State) :
    NatComparison.intEq.Rule (MpzGhost.ofHeap bigAllocation negativeState.heap)
      [.pointer (.bit0 .one) Offset.zero,
        .long (taggedWord (CertiLean.Source.Model.intPayload (-3)))] memory (.int 0) memory :=
  ⟨_, _, -2 ^ 40, -3, rfl, fun both => both.1,
    NumberDomain.read_of_rep .int (negativeState_ties memory) negative_intRep big_related,
    NumberDomain.read_of_rep .int (negativeState_ties memory) (three_intRep negativeState)
      (tagged_related bigAllocation (by decide)),
    rfl, rfl⟩

/-- From the empty state, `Int.decEq [-3, -3]` on two tagged words takes the word comparison. -/
theorem negative_small_inline (program : CheckedProgram) (ghost : MpzGhost)
    (memory : Memory.State) (allocation : BlockAllocation) :
    NatComparison.intEq.Inline (contractDispatcher program ghost)
      (.long (taggedWord (CertiLean.Source.Model.intPayload (-3))))
      (.long (taggedWord (CertiLean.Source.Model.intPayload (-3)))) memory (.int 1) := by
  have ties : ghost.Ties allocation CertiLean.Runtime.State.empty.heap memory :=
    fun _ _ _ _ found => by simp [CertiLean.Runtime.State.empty,
      CertiLean.Runtime.Heap.empty] at found
  obtain ⟨-, target, inline, related⟩ :=
    NatComparison.inline_of_prim (contractDispatcher_includes program ghost) .intEq ties
      (.intDecEq (three_intRep _) (three_intRep _))
      (tagged_related allocation (by decide)) (tagged_related allocation (by decide))
  have target_eq : target = .int 1 :=
    related.target_unique (NatComparison.boolResult_related allocation true)
  exact target_eq ▸ inline

#print axioms negative_external
#print axioms negative_rule
#print axioms negative_small_inline

/-! ## The statements of the `Nat` comparisons over `MpzGhost.natOf` -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison

open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.NatCompareClight

/-- A natural number that `MpzGhost.natOf` reads is what a comparison over `Nat` reads. -/
theorem read_of_natOf {c : NatComparison} (nat : c.domain = .nat) {ghost : MpzGhost}
    {memory : Memory.State} {v : Value} {n : Nat} (found : ghost.natOf memory v = some n) :
    c.domain.read ghost memory v = some (n : Int) := by
  rw [nat]
  simp [NumberDomain.read, found]

/-- The relations of the `Nat` comparisons, on natural numbers. -/
example (a b : Nat) :
    eq.test a b = decide (a = b) ∧ lt.test a b = decide (a < b) ∧
      le.test a b = decide (a ≤ b) := by
  simp [test, Int.ofNat_inj]

/-- The rule over natural numbers, through `MpzGhost.natOf`. -/
example {c : NatComparison} (nat : c.domain = .nat) {ghost : MpzGhost} {arguments : List Value}
    {memory : Memory.State} {result : Value} {finalMemory : Memory.State} :
    c.Rule ghost arguments memory result finalMemory ↔
      ∃ x y, ∃ a b : Nat, arguments = [x, y] ∧ ¬ (IsTaggedWord x ∧ IsTaggedWord y) ∧
        ghost.natOf memory x = some a ∧ ghost.natOf memory y = some b ∧
        result = .int (if c.test a b then 1 else 0) ∧ finalMemory = memory := by
  constructor
  · rintro ⟨x, y, a, b, rfl, fast, readX, readY, rfl, rfl⟩
    rw [nat] at readX readY
    simp only [NumberDomain.read] at readX readY
    obtain ⟨m, foundX, rfl⟩ := Option.map_eq_some_iff.mp readX
    obtain ⟨n, foundY, rfl⟩ := Option.map_eq_some_iff.mp readY
    exact ⟨x, y, m, n, rfl, fast, foundX, foundY, rfl, rfl⟩
  · rintro ⟨x, y, a, b, rfl, fast, readX, readY, rfl, rfl⟩
    exact ⟨x, y, a, b, rfl, fast, read_of_natOf nat readX, read_of_natOf nat readY, rfl, rfl⟩

/-- The statement of `prim_inv` over natural numbers. -/
example {c : NatComparison} (nat : c.domain = .nat) {va vb result : SourceValue}
    {state finalState : CertiLean.Runtime.State}
    (step : CertiLean.Source.Model.Prim c.source [va, vb] state finalState result) :
    ∃ a b : Nat, CertiLean.Source.Model.NatRep state a va ∧
      CertiLean.Source.Model.NatRep state b vb ∧ finalState = state ∧
        result = CertiLean.Source.Model.boolVal (c.test a b) := by
  obtain ⟨a, b, ha, hb, rfl, rfl⟩ := prim_inv step
  rw [nat] at ha hb
  obtain ⟨m, rfl, ha⟩ := ha
  obtain ⟨n, rfl, hb⟩ := hb
  exact ⟨m, n, ha, hb, rfl, rfl⟩

/-- The statement of the retired `wordTest_taggedWord`, from `wordTest_of_read`. -/
example (c : NatComparison) (nat : c.domain = .nat) {a b : Nat}
    (ha : a < CertiLean.Source.Model.bound) (hb : b < CertiLean.Source.Model.bound) :
    c.wordTest (taggedWord a) (taggedWord b) = c.test a b := by
  have read : ∀ {n : Nat}, n < CertiLean.Source.Model.bound →
      c.domain.read (MpzGhost.ofHeap bigAllocation bigState.heap) Memory.empty
        (.long (taggedWord n)) = some (n : Int) := fun small =>
    read_of_natOf nat (by
      simp [MpzGhost.natOf, MpzGhost.taggedWord_odd small, MpzGhost.taggedWord_toNat small]
      omega)
  exact wordTest_of_read c (read ha) (read hb)

/-- The statement of the retired `tagged_of_natRep`, by cases on the `NatRep`. -/
example {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {n : Nat} {source : SourceValue} {target : Value}
    (rep : CertiLean.Source.Model.NatRep state n source)
    (related : allocation.ValueRelation source target)
    (tagged : IsTaggedWord target) :
    n < CertiLean.Source.Model.bound ∧ target = .long (taggedWord n) := by
  rcases rep with ⟨small, rfl⟩ | ⟨-, address, object, rfl, -, -⟩
  · cases related.representation with
    | tagged _ _ => exact ⟨small, rfl⟩
  · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact tagged.elim

/-- The statement of `binary_long` over natural numbers. -/
example (program : CheckedProgram) (runtime : Runtime.Interface) (c : NatComparison)
    (nat : c.domain = .nat) {wx wy : UInt64} (oddX : wx % 2 = 1) (oddY : wy % 2 = 1)
    (memory : Memory.State) :
    (clightModel program runtime).binary c.operation (.long wx) objectPointer (.long wy)
        objectPointer memory =
      some (Scalar.valueOfBool (c.test (wx.toNat / 2 : Nat) (wy.toNat / 2 : Nat))) := by
  rw [binary_long program runtime c (by cases c <;> first | rfl | cases nat), wordTest_of_read c (ghost := MpzGhost.ofHeap bigAllocation bigState.heap)
    (memory := Memory.empty)
    (read_of_natOf (n := wx.toNat / 2) nat (by simp [MpzGhost.natOf, oddX]))
    (read_of_natOf (n := wy.toNat / 2) nat (by simp [MpzGhost.natOf, oddY]))]

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- The statement of the retired `cast_of_natOf`, from `cast_of_read`. -/
example {ghost : MpzGhost} {memory : Memory.State} {v : Value} {n : Nat}
    (read : ghost.natOf memory v = some n) (castMemory : Memory.State) :
    (clightModel program runtime).cast v objectPointer objectPointer castMemory = some v :=
  cast_of_read (c := .eq) (read_of_natOf rfl read) castMemory

/-- The statement of the retired `readback_of_natOf`, from `readback_of_read`. -/
example {ghost : MpzGhost} {memory : Memory.State} {v : Value} {n : Nat}
    (read : ghost.natOf memory v = some n) :
    ClightSemantics.AssignmentReadback (clightModel program runtime) objectPointer v :=
  readback_of_read (c := .eq) (read_of_natOf rfl read)

end Concrete

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface} {c : NatComparison}
  {ids : Identifiers}

/-- The statement of `arguments_of_entry` over `MpzGhost.natOf`. -/
example (nat : c.domain = .nat) {function : Clight.Function} {ghost : MpzGhost} {x y : Value}
    {a b : Nat} {initialMemory bodyMemory : Memory.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (parameters_eq : function.parameters = parameters objectPointer ids)
    (entry :
      Clight1FunctionEntry program runtime function [x, y] initialMemory locals temps bodyMemory)
    (readX : ghost.natOf initialMemory x = some a) (readY : ghost.natOf initialMemory y = some b) :
    Arguments (clightModel program runtime) locals bodyMemory objectPointer ids x y :=
  arguments_of_entry parameters_eq entry (read_of_natOf nat readX) (read_of_natOf nat readY)

/-- The statement of `environment_of_entry` over `MpzGhost.natOf`. -/
example (nat : c.domain = .nat) (slice : c.Slice program ids) {ghost : MpzGhost} {x y : Value}
    {a b : Nat} {initialMemory bodyMemory : Memory.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (entry :
      Clight1FunctionEntry program runtime
        (clight1CompareFunction .word c.operation objectPointer ids) [x, y] initialMemory locals
        temps bodyMemory)
    (readX : ghost.natOf initialMemory x = some a) (readY : ghost.natOf initialMemory y = some b) :
    Environment (clightModel program runtime) locals bodyMemory objectPointer ids c.entry.external
      x y :=
  environment_of_entry slice entry (read_of_natOf nat readX) (read_of_natOf nat readY)

/-- The statement of `scalarBranch_of_tagged` over `MpzGhost.natOf`. -/
example (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (c : NatComparison) (nat : c.domain = .nat) {ghost : MpzGhost} {x y : Value} {a b : Nat}
    {readMemory : Memory.State} (memory : Memory.State)
    (readX : ghost.natOf readMemory x = some a) (readY : ghost.natOf readMemory y = some b)
    (tagged : IsTaggedWord x ∧ IsTaggedWord y) :
    ScalarBranch (clightModel program runtime) memory c.operation objectPointer x y
      (.int (if c.test a b then 1 else 0)) :=
  scalarBranch_of_tagged isScalar c (by cases c <;> first | rfl | cases nat) memory
    (read_of_natOf nat readX) (read_of_natOf nat readY) tagged

/-- The statement of `heapBranch_of_not_tagged` over `MpzGhost.natOf`. -/
example (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {ghost : MpzGhost} (contracts : ContractLayer.Includes runtime ghost) (c : NatComparison)
    (nat : c.domain = .nat) {x y : Value} {a b : Nat} {memory : Memory.State}
    (readX : ghost.natOf memory x = some a) (readY : ghost.natOf memory y = some b)
    (notTagged : ¬ (IsTaggedWord x ∧ IsTaggedWord y)) :
    HeapBranch (clightModel program runtime) memory c.entry.external x y
      (.int (if c.test a b then 1 else 0)) :=
  heapBranch_of_not_tagged isScalar contracts c (read_of_natOf nat readX)
    (read_of_natOf nat readY) notTagged

/-- The statement of `compare_callReturn` over `MpzGhost.natOf`. -/
example (nat : c.domain = .nat) (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) {x y : Value} {a b : Nat}
    (readX : ∀ memory, ghost.natOf memory x = some a)
    (readY : ∀ memory, ghost.natOf memory y = some b) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function) (temporary : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ∃ traces, ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1CompareFunction .word c.operation objectPointer ids)) [x, y]
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary (.int (if c.test a b then 1 else 0))) finalMemory) := by
  have word : c.fastPath = .word := by cases c <;> first | rfl | cases nat
  rw [← word]
  exact compare_callReturn slice isScalar contracts memory
    (fun later _ => read_of_natOf nat (readX later))
    (fun later _ => read_of_natOf nat (readY later))

/-- The statement of `dec_callReturn` over `MpzGhost.natOf`. -/
example (nat : c.domain = .nat) (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) {x y : Value} {a b : Nat}
    (readX : ∀ memory, ghost.natOf memory x = some a)
    (readY : ∀ memory, ghost.natOf memory y = some b) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function) (temporary : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ∃ traces, ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal (clight1DecFunction objectPointer ids)) [x, y]
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary (.int (if c.test a b then 1 else 0))) finalMemory) :=
  dec_callReturn slice isScalar contracts memory (fun later _ => read_of_natOf nat (readX later))
    (fun later _ => read_of_natOf nat (readY later))

end Concrete

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison

/-! ## The call knot at a world predicate

The statements of the retired `ClightCallRunWhen.mono` and `moduleCallRunWhen_of_closedCall`: the
knot at an invariant of the world, the source state and the memory proves them as they are, since
`ClightCallRunWhen good` is `ClightCallRunAt` at the invariant that ignores the memory.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC

/-- The statement of the retired `ClightCallRunWhen.mono`, from `ClightCallRunAt.mono`. -/
example {good : BlockAllocation → CertiLean.Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (weaken : resultTyped result → weaker result)
    (run :
      ClightCallRunWhen good program runtime projectionIds function resultTyped arguments state
        finalState result) :
    ClightCallRunWhen good program runtime projectionIds function weaker arguments state
      finalState result :=
  ClightCallRunAt.mono weaken run

/-- The statement of the retired `moduleCallRunWhen_of_closedCall`, from
`moduleCallRunAt_of_closedCall`, with its body premise, the retired `BodiesRefineWhen good`, as the
`BodiesRefineAt` it stood for. `BodiesRefineAt` states the run of a body from the arguments of the
parameters that are not void, so the statement takes the premise `length`: every function of
`functions` at a declaration of `P` has one C parameter per parameter that is not void. -/
example {good : BlockAllocation → CertiLean.Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineWhen good program runtime projectionIds P functions primitives.call)
    (bodies :
      BodiesRefineAt (fun allocation state _ => good allocation state) program runtime
        projectionIds P primitives functions)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      typedCalls P
        (Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave)
        name arguments state finalState result) :
    ModuleCallRunWhen good program runtime projectionIds P functions name arguments state
      finalState result :=
  moduleCallRunAt_of_closedCall primitiveRuns bodies length call

end CertiLean.CompCert.V318.Concrete.Runtime
