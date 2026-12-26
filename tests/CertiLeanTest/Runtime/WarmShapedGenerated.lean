/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.EndToEnd.Contract.HeaderWarmShapedInitial
import CertiLean.Tactic.Axioms

/-!
# The warm claim of a generated function that reads once cells, with a run

`pickI` returns an `Int` literal from each arm of a `cases` on a list; Lean extracts both
literals as closed terms read through once cells (`lean_obj_once`). From the certificate of
`certilean pickI`, the warm shaped claim at the table of its two generated once targets is
`pickI_warm`; at the initial memory with the cells stored it is `pickI_initial`. The source run of
`pickI []` reads the cell of `pickI._closed_0` (`pickI_nil_run`), and with it the call of the
generated Clight function from the warm memory returns a value related to the stored value
(`pickI_nil_returns`). The once targets come from the type of the generated claim (`#onces_of`),
the witness from `Shaped.shapedWitness`, and the body and parameters are kernel-checked against
the generated declaration.
-/

namespace CertiLeanTest.Runtime.WarmShapedGenerated

/-- `1` at the empty list, `0` otherwise. -/
def pickI : List Nat → Int
  | [] => 1
  | _ :: _ => 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickI

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

open Lean Meta Elab Tactic in
/-- Close `∀ xs, a = b` by kernel definitional equality at every `xs`. -/
elab "kernel_rfl_all" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  if type.hasMVar || type.hasFVar then
    throwError "kernel_rfl_all: the goal must be closed{indentExpr type}"
  let proof ← forallTelescope type fun xs body => do
    let some (_, lhs, _) := body.eq? | throwError "kernel_rfl_all: not an equation"
    mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl lhs) body)
  let levels := (collectLevelParams {} type).params
  let name ← withOptions (Elab.async.set · false) do mkAuxLemma levels.toList type proof
  goal.assign (mkConst name (levels.toList.map .param))
  replaceMainGoal []

/-- No comparison, conversion or constructor of `lean.h` is selected. -/
def noSelection : Closing.ContractSelection where
  selected := fun _ => false
  ids := Contract.NatComparison.slicesIdentifiers
  ofNatSelected := fun _ _ => false
  ofNatIds := fun _ => OfNatClight.sliceIdentifiers
  ofIntSelected := fun _ => false
  ofIntIds := fun _ => OfNatClight.sliceIdentifiers
  scalarToInt64 := Contract.OfNat.scalarToInt64Identifier
  ofBitVecSelected := fun _ => false
  ofBitVecIds := fun _ => OfNatClight.sliceIdentifiers
  ofBitVecMk := Contract.OfBitVec.mkIdentifiers
  decIds := Contract.OfBitVec.decIdentifiers

/-- The slices of the empty selection hold in every program. -/
theorem noSelection_slices (program : CheckedProgram) : noSelection.Slices program where
  comparisons := fun _ unselected => absurd unselected Bool.false_ne_true
  ofNat := fun _ _ unselected => absurd unselected Bool.false_ne_true
  ofInt := fun _ unselected => absurd unselected Bool.false_ne_true
  ofBitVec := fun _ unselected => absurd unselected Bool.false_ne_true

open Lean Elab Command Meta in
/-- `#onces_of c => d` defines `d` as the list of once targets in the type of the constant `c`
(the targets of a claim of `certilean`), with their casts to the header program removed. -/
elab "#onces_of " src:ident " => " dst:ident : command => liftTermElabM do
  let some c := (← getEnv).find? src.getId | throwError "unknown {src.getId}"
  let some list := c.type.find? fun e => e.isAppOfArity ``List.cons 3 &&
      (e.getArg! 0).isAppOf ``CertiLean.CompCert.V318.Concrete.Runtime.OnceTarget
    | throwError "no once list"
  let rec elems (e : Expr) (fuel : Nat) : List Expr :=
    match fuel with
    | 0 => []
    | fuel + 1 => if e.isAppOfArity ``List.cons 3 then e.getArg! 1 :: elems (e.getArg! 2) fuel else []
  let xs := (elems list 100).map fun x =>
    if x.isAppOfArity ``CertiLean.CompCert.V318.Concrete.Runtime.OnceTarget.cast 4 then x.appArg! else x
  let some first := xs.head? | throwError "empty"
  let ty ← inferType first
  let value ← mkListLit ty xs
  let type ← inferType value
  addDecl (.defnDecl (← mkDefinitionValInferringUnsafe dst.getId [] type value .abbrev))

#onces_of CertiLeanTest.Runtime.WarmShapedGenerated.pickI.certified.refines => CertiLeanTest.Runtime.WarmShapedGenerated.oncesI

/-- The table of once cells of the generated targets. -/
noncomputable def cellsI := oncesI.map OnceTarget.entry

/-- The parameter of `pickI` has a constructor shape. -/
noncomputable def shapesI : ShapeContext := fun id =>
  if id == (pickI.certified.input.declaration.params[0]!).fvarId then some (.constructor [])
  else none

/-- The shape signature of `pickI`: its parameter shapes and no result shape. -/
noncomputable def signatureI : ShapeSignature := ⟨fun _ => shapesI, fun _ => none⟩

/-- The call table of `pickI`: the two generated once targets. -/
noncomputable def tableI : BodyModule pickI.certified.input.program
    (pickI.certified.input.contractTableFunctions [] noSelection Contract.IntOfNat.lp64Identifiers
      [] cellsI) where
  onces := oncesI

/-- Both closed terms of `pickI` have the IR type `tobj`. -/
theorem oncesI_tobj : (oncesI.all fun target => target.typeName == `tobj) = true := by kernel_rfl

/-- **The warm claim of the generated function `pickI`** at every map of stored values of its IR
types: `CalleeEntryReady.headerContractWarmShapedCallRefines_linked` at the generated callee, the
table of its two once targets and the witness of `Shaped.shapedWitness`, with every check by the
kernel. -/
theorem pickI_warm (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cellsI, GeneratedValueType (value entry.1) entry.2.1) :
    HeaderContractWarmShapedCallRefines
      (fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry)
      pickI.certified.input.program shapesI pickI.certified.input.directContext [] cellsI value
      pickI.certified.input.function pickI.certified.input.declaration pickI.certified.input.code := by
  refine pickI.certified.ready.toCalleeEntryReady.headerContractWarmShapedCallRefines_linked
    pickI.certified.ready.calleeBody pickI.certified.inline_closure [] (fun _ none => nomatch none)
    (noSelection_slices _) (intIds := Contract.IntOfNat.lp64Identifiers) (signature := signatureI)
    (pointers := []) (cells := cellsI)
    ?module (fun _ _ => rfl) ?static ?cells (fun _ none => nomatch none) (fun _ _ => rfl) tableI rfl
    rfl (excluded := []) (checked := [])
    (witness := .objectTag [.body (.once 0 (.rc .leaf)), .body (.once 1 (.rc .leaf))]) ?validated
    value valueTyped
  case module => kernel_rfl
  case static => kernel_rfl
  case cells => kernel_rfl
  case validated => kernel_rfl_all

/-- Stored values of the cells: `lean_box(1)` for `pickI._closed_0`, `lean_box(0)` otherwise. -/
def valueI (name : Name) : SourceValue :=
  if name == `CertiLeanTest.Runtime.WarmShapedGenerated.pickI._closed_0 then .tagged 1 else .tagged 0

/-- The stored values have the IR types of the cells. -/
theorem valueI_typed : ∀ entry ∈ cellsI, GeneratedValueType (valueI entry.1) entry.2.1 := by
  intro entry member
  obtain ⟨target, targetMember, rfl⟩ := List.mem_map.mp member
  have named : target.typeName = `tobj := by
    simpa using List.all_eq_true.mp oncesI_tobj target targetMember
  show GeneratedValueType (valueI target.name) (.const target.typeName [])
  rw [named]
  unfold valueI
  split <;> exact .tagged _ _ rfl

/-- The stored values are objects. -/
theorem valueI_object (name : Name) : CertiLean.Runtime.Value.IsObject (valueI name) := by
  unfold valueI; split <;> trivial

/-- The warm claim of `pickI` at the initial memory with its cells stored
(`HeaderContractWarmShapedCallRefines.cellInitialRuns`). -/
theorem pickI_initial :
    HeaderWarmShapedCellInitialRuns
      (fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry)
      pickI.certified.input.program shapesI cellsI valueI pickI.certified.input.function
      pickI.certified.input.declaration pickI.certified.input.code := by
  refine HeaderContractWarmShapedCallRefines.cellInitialRuns (digits := .witness) (input := pickI.certified.input)
    mpzTied_emptySourceAt (chunk := fun _ => .int64) ?fits ?checked ?distinct ?targets
    (pickI_warm valueI valueI_typed)
  case fits =>
    intro entry _
    rw [OnceStatics.slotChunk_of_isObject (valueI_object entry.1)]
    exact Nat.le_refl _
  case checked => kernel_rfl
  case distinct => exact of_decide_eq_true (by kernel_rfl)
  case targets =>
    intro entry _ next
    have related : EmbeddedValueRelation (BlockAllocation.entry next).embedding (valueI entry.1)
        (.long (taggedWord (match valueI entry.1 with | .tagged n => n | _ => 0))) := by
      unfold valueI; split
      · exact ⟨.tagged 1 (by decide), trivial⟩
      · exact ⟨.tagged 0 (by decide), trivial⟩
    exact ⟨_, related, OnceStatics.readBack_of_isObject related (valueI_object entry.1)⟩

/-! ### A terminating source run of `pickI []` that reads a once cell -/

open Lean.Compiler.LCNF (Code Decl Param)

/-- The source model of the warm claim of `pickI` at the values `valueI`. -/
noncomputable abbrev modelI : CertiLean.RuntimeModel :=
  CertiLean.Runtime.model
    ((Source.Model.prims.withWarmCells (Closing.tablesStored [] cellsI valueI)).closeCalls
      [pickI.certified.input.declaration])

/-- The impure body of `pickI`: `cases x.5` with the arm `let _x.6 := pickI._closed_0;
inc[persistent] _x.6; return _x.6` for `[]` and the arm reading `pickI._closed_1` for `_ :: _`. -/
abbrev pickICode : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) (uniqFVarId 5) #[
    .ctorAlt { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
      (.let ⟨uniqFVarId 6, .num `_x 6, .const `tobj [], .fap `CertiLeanTest.Runtime.WarmShapedGenerated.pickI._closed_0 #[]⟩
        (.inc (uniqFVarId 6) 1 true true (.return (uniqFVarId 6)))),
    .ctorAlt { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
      (.let ⟨uniqFVarId 7, .num `_x 7, .const `tobj [], .fap `CertiLeanTest.Runtime.WarmShapedGenerated.pickI._closed_1 #[]⟩
        (.inc (uniqFVarId 7) 1 true true (.return (uniqFVarId 7))))])

/-- The generated body of `pickI` is `pickICode`. -/
theorem pickI_code : pickI.certified.input.code = pickICode := by kernel_rfl

/-- The parameter `x.5` of `pickI`, of type `tobj`. -/
theorem pickI_params :
    pickI.certified.input.declaration.params.toList =
      [{ fvarId := uniqFVarId 5, binderName := .num `x 5, type := .const `tobj [],
         borrow := true }] := by kernel_rfl

/-- The cell of `pickI._closed_0` holds `lean_box(1)`. -/
theorem pickI_stored :
    Closing.tablesStored [] cellsI valueI `CertiLeanTest.Runtime.WarmShapedGenerated.pickI._closed_0 = some (.tagged 1) := by
  kernel_rfl

/-- `pickI []` from the empty source state: the parameter is bound to the tagged `[]`, the body
reads the once cell of `pickI._closed_0` (a warm read: its stored value `valueI`) and returns it. -/
theorem pickI_nil_run :
    ∃ entryState bodyState,
      bindParams modelI pickI.certified.input.declaration.params.toList [.tagged 0]
          (Source.Model.enter (emptySourceAt 0)) = some entryState ∧
        Exec modelI JoinEnv.empty entryState pickI.certified.input.code
          (.returned (.tagged 1) bodyState) := by
  rw [pickI_params, pickI_code]
  let entryI := CertiLean.Runtime.State.write (Source.Model.enter (emptySourceAt 0))
    (uniqFVarId 5) (.tagged 0)
  refine ⟨entryI, CertiLean.Runtime.State.write entryI (uniqFVarId 6) (.tagged 1), rfl, ?_⟩
  have call : modelI.call `CertiLeanTest.Runtime.WarmShapedGenerated.pickI._closed_0 [] entryI entryI (.tagged 1) := by
    refine Source.closedCall_prim ?_
    show (Source.Model.prims.withWarmCells (Closing.tablesStored [] cellsI valueI)).call
      `CertiLeanTest.Runtime.WarmShapedGenerated.pickI._closed_0 [] entryI entryI (.tagged 1)
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored pickI_stored]
    exact .read pickI_stored (fun _ none => nomatch none)
  exact Exec.cases (discr := CertiLean.Runtime.Value.tagged 0) (tag := 0)
    (by first | rfl | simp [modelI, CertiLean.Runtime.model, entryI,
      CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]) rfl rfl
    (.letStep (.fullApply .nil call)
      (.increment (value := CertiLean.Runtime.Value.tagged 1)
        (by first | rfl | simp [modelI, CertiLean.Runtime.model,
          CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]) (.persistent _ _ _ _)
        (.return (by first | rfl | simp [modelI, CertiLean.Runtime.model,
          CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]))))

/-- The tagged `[]` has the generated type of the parameter. -/
theorem pickI_typed :
    ParametersTyped pickI.certified.input.declaration.params.toList [.tagged 0] := by
  rw [pickI_params]
  exact .cons (.tagged 0 _ rfl) .nil

/-- The tagged `[]` has the parameter shape in every heap. -/
theorem pickI_shaped (heap : CertiLean.Runtime.Heap) :
    ParametersShaped shapesI heap pickI.certified.input.declaration.params.toList [.tagged 0] := by
  have shape : shapesI (uniqFVarId 5) = some (.constructor []) := by kernel_rfl
  rw [pickI_params]
  refine ⟨?_, trivial⟩
  intro required named
  rw [shape] at named
  cases named
  exact .constructorTagged [] 0 (by decide)

/-- **`pickI []` from the initial memory with the once cells stored.** The program of `pickI` has
an initial memory `memory`, and a memory `warmMemory` with its frontier that differs from it only
at the slot and cell blocks of the two once cells of `pickI` (which hold the stored values
`valueI`) from which the call of the Clight function of `pickI` with the word of `[]` returns, to
every caller, a value related to the stored value of `pickI._closed_0`: the warm claim of the
generated function (`pickI_warm`) at the initial world (`pickI_initial`) applied to the source run
`pickI_nil_run`. -/
theorem pickI_nil_returns :
    ∃ memory, Global.initialMemory pickI.certified.input.program.input = some memory ∧
      ∃ warmMemory : Memory.State, warmMemory.nextBlock = memory.nextBlock ∧
        (∀ block, ¬ OnceStatics.CellBlock pickI.certified.input.program.input
            (cellsI.map fun entry => (entry.1, entry.2.2)) block →
          memory.AgreesAt warmMemory block) ∧
        ∀ (caller : Clight.Function)
          (callerLocals : ClightSemantics.LocalEnvironment
            (clightModel pickI.certified.input.program
              (headerContractRuntime pickI.certified.input.program
                (BlockAllocation.entry memory.nextBlock) (emptySourceAt 0).heap)))
          (callerTemps : ClightSemantics.TempEnvironment
            (clightModel pickI.certified.input.program
              (headerContractRuntime pickI.certified.input.program
                (BlockAllocation.entry memory.nextBlock) (emptySourceAt 0).heap)))
          (continuation : ClightSemantics.Continuation
            (clightModel pickI.certified.input.program
              (headerContractRuntime pickI.certified.input.program
                (BlockAllocation.entry memory.nextBlock) (emptySourceAt 0).heap)))
          (temporary : Clight.Ident),
          ∃ (resultValue : Value) (finalMemory : Memory.State) (finalAllocation : BlockAllocation),
            ∃ traces,
            ClightSemantics.Steps
                (clightModel pickI.certified.input.program
                  (headerContractRuntime pickI.certified.input.program
                    (BlockAllocation.entry memory.nextBlock) (emptySourceAt 0).heap))
                (Laws.Clight1FunctionEntry pickI.certified.input.program
                  (headerContractRuntime pickI.certified.input.program
                    (BlockAllocation.entry memory.nextBlock) (emptySourceAt 0).heap))
              (.calling (.internal pickI.certified.input.function) [.long (taggedWord 0)]
                (.call (some temporary) caller callerLocals callerTemps continuation) warmMemory)
              traces
              (.executing caller .skip continuation callerLocals
                (callerTemps.set temporary resultValue) finalMemory) ∧
            finalAllocation.ValueRelation (.tagged 1) resultValue := by
  obtain ⟨memory, initialized, warmMemory, warmNext, agrees, runs⟩ := pickI_initial
  refine ⟨memory, initialized, warmMemory, warmNext, agrees, ?_⟩
  intro caller callerLocals callerTemps continuation temporary
  obtain ⟨entryState, bodyState, bound, execution⟩ := pickI_nil_run
  obtain ⟨_, ready⟩ := pickI.certified.ready.toCalleeEntryReady.parametersReady
    (Closing.Input.nonvoid_of_nonvoidCheck (by kernel_rfl))
  have related := Source.Claim.argumentsRelation_immediates (BlockAllocation.entry memory.nextBlock)
    [.tagged 0] (by simp [Source.Claim.Immediate.Fits]; decide)
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, -, -, -, valueRelated, -⟩ :=
    runs .witness [.tagged 0] entryState bodyState (.tagged 1) pickI_typed (pickI_shaped _) bound execution
      [.long (taggedWord 0)] caller callerLocals callerTemps continuation temporary related
      (argumentsCasted_of_calleeParametersReady ready pickI_typed related)
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, valueRelated⟩

/--
info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms pickI_warm pickI_initial pickI_nil_run pickI_nil_returns

end CertiLeanTest.Runtime.WarmShapedGenerated
