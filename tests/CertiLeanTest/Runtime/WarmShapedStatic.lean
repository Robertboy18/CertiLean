/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Contract.HeaderWarmShapedGround
import CertiLeanTest.Runtime.WarmShapedGenerated

/-!
# The warm claim of a generated function that reads ground statics, with a run

`pickS` returns a pair from each arm of a `cases` on a list; Lean extracts both pairs as closed
terms that the generated C reads as constant objects (ground statics). From the certificate of
`certilean pickS`, the warm shaped claim at the table of its two statics and no once cell
is `pickS_warm`, at every map of stored values. The source run of `pickS []` reads the static
`pickS._closed_0` and returns its value (`pickS_nil_run`) from every source state in which that
value is persistent: the address of an object with no count (`State.Persistent`). At the
initial memory of the program the statics have a world of their constant objects
(`Closing.Input.groundValueInitialWorld`), whose objects are uncounted
(`GroundValueInitialWorld.persistent_values`), so the run starts from the source state of that
world at the heap values of the addresses of the statics (`pickS_nil_initial`). The warm claim
gives the run of the generated Clight function from that world under its counts
(`pickS_static_initial`, `HeaderContractWarmShapedCallRefines.staticInitialRuns`), and with the
source run the call with the word of `[]` returns a value related to the address of the object of
`pickS._closed_0` (`pickS_nil_returns`). `CountsReady` asks for writable count words only of
counted objects, and the constant objects of every such world are uncounted, so the premise holds
at that world (`GroundValueInitialWorld.countsReady`) and the call returns with no premise
(`pickS_nil_returns_initial`). The table
comes from the type of the generated claim (`#statics_of`), and the body and parameters are
kernel-checked against the generated declaration.
-/

namespace CertiLeanTest.Runtime.WarmShapedStatic

/-- `(3, 4)` at the empty list, `(5, 6)` otherwise. -/
def pickS : List Nat → Nat × Nat
  | [] => (3, 4)
  | _ :: _ => (5, 6)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickS

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pickS.certified.refines pickS.certified.total

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLeanTest.Runtime.WarmShapedGenerated (noSelection noSelection_slices)

open Lean Elab Command Meta in
/-- `#statics_of c => d` defines `d` as the table of statics in the type of the constant `c` (the
pointers of the claim of `certilean`). -/
elab "#statics_of " src:ident " => " dst:ident : command => liftTermElabM do
  let some c := (← getEnv).find? src.getId | throwError "unknown {src.getId}"
  let some statics := c.type.find? fun e => e.isAppOfArity ``StaticValues.mk 2
    | throwError "no table of statics"
  let pointers := statics.getArg! 0
  if pointers.hasLooseBVars then throwError "the table depends on a bound variable"
  let type ← inferType pointers
  addDecl (.defnDecl (← mkDefinitionValInferringUnsafe dst.getId [] type pointers .abbrev))

#statics_of CertiLeanTest.Runtime.WarmShapedStatic.pickS.certified.refines => CertiLeanTest.Runtime.WarmShapedStatic.staticsS

/-- The table has the two closed terms of `pickS`, `_closed_0` first. -/
theorem staticsS_names :
    staticsS.map Prod.fst =
      [`CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0,
        `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_1] := by kernel_rfl

/-- The parameter of `pickS` has a constructor shape. -/
noncomputable def shapesS : ShapeContext := fun id =>
  if id == (pickS.certified.input.declaration.params[0]!).fvarId then some (.constructor [])
  else none

/-- The shape signature of `pickS`: its parameter shapes and no result shape. -/
noncomputable def signatureS : ShapeSignature := ⟨fun _ => shapesS, fun _ => none⟩

/-- The call table of `pickS`: its two ground statics. -/
noncomputable def tableS : BodyModule pickS.certified.input.program
    (pickS.certified.input.contractTableFunctions [] noSelection Contract.IntOfNat.lp64Identifiers
      staticsS []) where
  statics := staticsS

/-- **The warm claim of the generated function `pickS`** at every map of stored values:
`CalleeEntryReady.headerContractWarmShapedCallRefines_linked` at the generated callee, the table
of its two ground statics, no once cell and a witness that reads a static in each arm, with every
check by the kernel. -/
theorem pickS_warm (value : Name → SourceValue) :
    HeaderContractWarmShapedCallRefines
      (fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry)
      pickS.certified.input.program shapesS pickS.certified.input.directContext staticsS [] value
      pickS.certified.input.function pickS.certified.input.declaration pickS.certified.input.code := by
  refine pickS.certified.ready.toCalleeEntryReady.headerContractWarmShapedCallRefines_linked
    pickS.certified.ready.calleeBody pickS.certified.inline_closure [] (fun _ none => nomatch none)
    (noSelection_slices _) (intIds := Contract.IntOfNat.lp64Identifiers) (signature := signatureS)
    (pointers := staticsS) (cells := [])
    ?module (fun _ _ => rfl) ?static ?cells (fun _ _ => rfl) (fun _ none => nomatch none) tableS
    rfl rfl (excluded := []) (checked := [])
    (witness := .objectTag [.body (.read (.rc .leaf)), .body (.read (.rc .leaf))]) ?validated
    value (fun _ none => nomatch none)
  case module => kernel_rfl
  case static => kernel_rfl
  case cells => kernel_rfl
  case validated => kernel_rfl_all

/-! ### A terminating source run of `pickS []` that reads a ground static -/

/-- The source model of the warm claim of `pickS` at the values `value`. -/
noncomputable abbrev modelS (value : Name → SourceValue) : CertiLean.RuntimeModel :=
  CertiLean.Runtime.model
    ((Source.Model.prims.withWarmCells (Closing.tablesStored staticsS [] value)).closeCalls
      [pickS.certified.input.declaration])

/-- The impure body of `pickS`: `cases x.7` with the arm `let _x.8 := pickS._closed_0;
inc[persistent] _x.8; return _x.8` for `[]` and the arm reading `pickS._closed_1` for `_ :: _`. -/
abbrev pickSCode : Code .impure :=
  .cases (.mk `tobj (.const `obj []) (uniqFVarId 7) #[
    .ctorAlt { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
      (.let ⟨uniqFVarId 8, .num `_x 8, .const `obj [], .fap `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0 #[]⟩
        (.inc (uniqFVarId 8) 1 false true (.return (uniqFVarId 8)))),
    .ctorAlt { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
      (.let ⟨uniqFVarId 9, .num `_x 9, .const `obj [], .fap `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_1 #[]⟩
        (.inc (uniqFVarId 9) 1 false true (.return (uniqFVarId 9))))])

/-- The generated body of `pickS` is `pickSCode`. -/
theorem pickS_code : pickS.certified.input.code = pickSCode := by kernel_rfl

/-- The parameter `x.7` of `pickS`, of type `tobj`. -/
theorem pickS_params :
    pickS.certified.input.declaration.params.toList =
      [{ fvarId := uniqFVarId 7, binderName := .num `x 7, type := .const `tobj [],
         borrow := true }] := by kernel_rfl

/-- The static `pickS._closed_0` has its value in the stored values of the table. -/
theorem pickS_stored (value : Name → SourceValue) :
    Closing.tablesStored staticsS [] value
        `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0 =
      some (value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0) := by
  have named : `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0 ∈ staticsS.map Prod.fst := by
    rw [staticsS_names]; simp
  obtain ⟨entry, member, name⟩ := List.mem_map.1 named
  rw [← name]
  exact Closing.tablesStored_of_static member

/-- **`pickS []` reads a ground static.** From every source state `state` in which the stored
value of `pickS._closed_0` is persistent, the parameter is bound to the tagged `[]` in the frame
`Source.Model.enter state`, and the body reads the static (a warm read of its stored value) and
returns it. -/
theorem pickS_nil_run (value : Name → SourceValue) (state : CertiLean.Runtime.State)
    (persistent : state.Persistent
      (value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0)) :
    ∃ entryState bodyState,
      bindParams (modelS value) pickS.certified.input.declaration.params.toList [.tagged 0]
          (Source.Model.enter state) = some entryState ∧
        Exec (modelS value) JoinEnv.empty entryState pickS.certified.input.code
          (.returned (value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0)
            bodyState) := by
  rw [pickS_params, pickS_code]
  let entryS := CertiLean.Runtime.State.write (Source.Model.enter state) (uniqFVarId 7)
    (.tagged 0)
  have kept : entryS.Persistent
      (value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0) := persistent
  refine ⟨entryS, CertiLean.Runtime.State.write entryS (uniqFVarId 8)
    (value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0), rfl, ?_⟩
  have call : (modelS value).call `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0 []
      entryS entryS (value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0) := by
    refine Source.closedCall_prim ?_
    show (Source.Model.prims.withWarmCells (Closing.tablesStored staticsS [] value)).call
      `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0 [] entryS entryS
      (value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0)
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored (pickS_stored value)]
    exact .read (pickS_stored value) kept
  exact Exec.cases (discr := CertiLean.Runtime.Value.tagged 0) (tag := 0)
    (by first | rfl | simp [modelS, CertiLean.Runtime.model, entryS,
      CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]) rfl rfl
    (.letStep (.fullApply .nil call)
      (.increment (value := value `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0)
        (by first | rfl | simp [modelS, CertiLean.Runtime.model,
          CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]) (.persistent _ _ _ _)
        (.return (by first | rfl | simp [modelS, CertiLean.Runtime.model,
          CertiLean.Runtime.State.read, CertiLean.Runtime.State.write]))))

/-- The C names of the two statics of `pickS`, whose LP64 identifiers make the table `staticsS`. -/
def namesS : List (Name × String) :=
  [(`CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0,
      "lp_certiLean_CertiLeanTest_Runtime_WarmShapedStatic_pickS___closed__0"),
    (`CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_1,
      "lp_certiLean_CertiLeanTest_Runtime_WarmShapedStatic_pickS___closed__1")]

/-- **`pickS []` from the initial memory.** The initial memory of the program of `pickS` has a
world of the constant objects of its two statics (`Closing.Input.groundValueInitialWorld`, after
the kernel's checks `Closing.Input.groundReadCheck` and `Closing.Input.groundValueCheck`), and from
the source state of that world, at the heap values of the addresses of the statics, the body of
`pickS []` reads the static `pickS._closed_0` and returns the address of its object: that object
is uncounted (`GroundValueInitialWorld.persistent_values`), so `pickS_nil_run` applies. -/
theorem pickS_nil_initial :
    ∃ memory, Global.initialMemory pickS.certified.input.program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld pickS.certified.input.program
          pickS.certified.input.recording.internalized.declarations.toList staticsS [] memory
          address allocation objects ∧
        ∃ entryState bodyState,
          bindParams (modelS (GroundStatics.mk staticsS address).values.value)
              pickS.certified.input.declaration.params.toList [.tagged 0]
              (Source.Model.enter (GroundStatics.initialSourceOf allocation.sourceNext objects)) =
            some entryState ∧
          Exec (modelS (GroundStatics.mk staticsS address).values.value) JoinEnv.empty entryState
            pickS.certified.input.code
            (.returned (.heap (address `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0))
              bodyState) := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ :=
    Closing.Input.groundValueInitialWorld (input := pickS.certified.input) (pointers := staticsS)
      (names := namesS) (strings := []) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  have member : staticsS[0]'(by decide) ∈ staticsS := List.getElem_mem _
  exact ⟨memory, initialized, address, allocation, objects, world,
    pickS_nil_run _ _ (world.persistent_values member)⟩

/-- The tagged `[]` has the generated type of the parameter. -/
theorem pickS_typed :
    ParametersTyped pickS.certified.input.declaration.params.toList [.tagged 0] := by
  rw [pickS_params]
  exact .cons (.tagged 0 _ rfl) .nil

/-- The tagged `[]` has the parameter shape in every heap. -/
theorem pickS_shaped (heap : CertiLean.Runtime.Heap) :
    ParametersShaped shapesS heap pickS.certified.input.declaration.params.toList [.tagged 0] := by
  have shape : shapesS (uniqFVarId 7) = some (.constructor []) := by kernel_rfl
  rw [pickS_params]
  refine ⟨?_, trivial⟩
  intro required named
  rw [shape] at named
  cases named
  exact .constructorTagged [] 0 (by decide)

/-- The warm claim of `pickS` from the world of the initial memory with the objects of its
statics (`HeaderContractWarmShapedCallRefines.staticInitialRuns`, with the kernel's checks of the
table). -/
theorem pickS_static_initial :
    HeaderWarmShapedStaticInitialRuns
      (fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry)
      pickS.certified.input.program pickS.certified.input.recording.internalized.declarations.toList
      staticsS [] shapesS pickS.certified.input.function pickS.certified.input.declaration
      pickS.certified.input.code :=
  HeaderContractWarmShapedCallRefines.staticInitialRuns (input := pickS.certified.input)
    (fun allocation state memory => MpzGhost.withWord_mpzTied allocation state memory)
    (names := namesS) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) pickS_warm

/-- **`pickS []` from the initial memory.** The program of `pickS` has an initial memory `memory`
with a world of the objects of its statics, and the call of the Clight function of `pickS` with the
word of `[]` returns, to every caller, a value related to the address of the object of
`pickS._closed_0`: `pickS_static_initial` applied to the source run `pickS_nil_run`, whose stored
value is persistent there (`GroundValueInitialWorld.persistent_values`). -/
theorem pickS_nil_returns :
    ∃ memory, Global.initialMemory pickS.certified.input.program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld pickS.certified.input.program
          pickS.certified.input.recording.internalized.declarations.toList staticsS [] memory
          address allocation objects ∧
        (∀ (caller : Clight.Function)
            (callerLocals : ClightSemantics.LocalEnvironment
              (clightModel pickS.certified.input.program
                (headerContractRuntime pickS.certified.input.program allocation
                  (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)))
            (callerTemps : ClightSemantics.TempEnvironment
              (clightModel pickS.certified.input.program
                (headerContractRuntime pickS.certified.input.program allocation
                  (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)))
            (continuation : ClightSemantics.Continuation
              (clightModel pickS.certified.input.program
                (headerContractRuntime pickS.certified.input.program allocation
                  (GroundStatics.initialSourceOf allocation.sourceNext objects).heap)))
            (temporary : Clight.Ident),
            ∃ (resultValue : Value) (finalMemory : Memory.State)
              (finalAllocation : BlockAllocation),
              ∃ traces,
              ClightSemantics.Steps
                  (clightModel pickS.certified.input.program
                    (headerContractRuntime pickS.certified.input.program allocation
                      (GroundStatics.initialSourceOf allocation.sourceNext objects).heap))
                  (Laws.Clight1FunctionEntry pickS.certified.input.program
                    (headerContractRuntime pickS.certified.input.program allocation
                      (GroundStatics.initialSourceOf allocation.sourceNext objects).heap))
                (.calling (.internal pickS.certified.input.function) [.long (taggedWord 0)]
                  (.call (some temporary) caller callerLocals callerTemps continuation) memory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              finalAllocation.ValueRelation
                (.heap (address `CertiLeanTest.Runtime.WarmShapedStatic.pickS._closed_0))
                resultValue) := by
  obtain ⟨memory, initialized, address, allocation, objects, world, runs⟩ := pickS_static_initial
  refine ⟨memory, initialized, address, allocation, objects, world, ?_⟩
  intro caller callerLocals callerTemps continuation temporary
  have member : staticsS[0]'(by decide) ∈ staticsS := List.getElem_mem _
  obtain ⟨entryState, bodyState, bound, execution⟩ :=
    pickS_nil_run _ _ (world.persistent_values member)
  obtain ⟨_, ready⟩ := pickS.certified.ready.toCalleeEntryReady.parametersReady
    (Closing.Input.nonvoid_of_nonvoidCheck (by kernel_rfl))
  have related := Source.Claim.argumentsRelation_immediates allocation [.tagged 0]
    (by simp [Source.Claim.Immediate.Fits]; decide)
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, -, -, -, valueRelated, -⟩ :=
    runs [.tagged 0] entryState bodyState _ pickS_typed (pickS_shaped _) bound execution
      [.long (taggedWord 0)] caller callerLocals callerTemps continuation temporary related
      (argumentsCasted_of_calleeParametersReady ready pickS_typed related)
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, valueRelated⟩

/--
info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms pickS_warm pickS_code pickS_nil_run pickS_nil_initial pickS_static_initial
  pickS_nil_returns

end CertiLeanTest.Runtime.WarmShapedStatic
