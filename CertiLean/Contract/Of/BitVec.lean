/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Of.Nat
public import CertiLean.Simulation.Concrete.Data.Decrement

/-!
# `lean_uintN_of_nat_mk` on the concrete model under the contract

The Clight1 `lean_uint8_of_nat_mk`, `lean_uint16_of_nat_mk`, `lean_uint32_of_nat_mk`,
`lean_uint64_of_nat_mk` and `lean_usize_of_nat_mk` (`OfNatClight.clight1OfNatMkFunction`,
lean.h:2254, :2292, :2329, :2367, :2445), the C functions of the externs `UInt8.ofBitVec`, …,
`USize.ofBitVec`, of the form `{ uintN_t r = lean_uintN_of_nat(a); lean_dec(a); return r; }`,
in the concrete model `clightModel program runtime`, where `runtime` includes the adapted
`lean_is_scalar` (`IsScalarRuntimeLayer.Includes`) and the contract of `lean_unbox`
(`ContractLayer.Includes`). Every theorem is stated at every kind (`Source.ScalarKind`), on the
tagged `Nat` `n` with `n < 2 ^ 63` (`smallNatBound lean64`, the domain of the source step
`Source.Model.Prim.uintOfBitVec`).

* `OfNatClight.clight1_ofNatMk_steps`: the body in any Clight model: the call of
  `lean_uintN_of_nat` into `_t'1`, the store of `r`, the call of `lean_dec` and the return of `r`.
* `decScalar_callSteps`: the call of the Clight1 `lean_dec` on a tagged word runs its scalar path
  (`DecRef.exists_decScalarExecution`) from every caller frame back to the caller, with the
  caller's temporaries, at every runtime that includes the adapted `lean_is_scalar`.
* `MkSlice program kind ids mk dec`: the program facts the body needs: those of
  `lean_uintN_of_nat` (`Contract.OfNat.Slice`), `mk.ofNat` the Clight1 `lean_uintN_of_nat` of
  `kind`, `mk.dec` the function `dec` at the type of `lean_dec`, and the variable `r` apart from the
  parameter and the two functions. `mkSlice_mkSlicesProgram`: a concrete program with the slices of
  the five kinds at every `dec` of that type.
* `ReturnsOnTagged program runtime dec`: a call of `dec` on a tagged word returns to every caller
  frame, with every block of the memory kept. Two functions meet it: the external `lean_dec` of
  `lean.h` under the rules of the reference counts (`externalDec`, `returnsOnTagged_external`), and
  the Clight1 `lean_dec` over `decIds` with its `lean_is_scalar`
  (`OfBitVecSlice.returnsOnTagged`, the program facts being `OfBitVecSlice program kind ids mk
  decIds`; `ofBitVecSlice_ofBitVecSlicesProgram` is a concrete program with them).
* `mk_callReturn`: under both, the call on the tagged word of `n` returns `resultValue kind n` to
  every caller frame. `mkCallRunAt`: **the call refines the source step**
  `Source.Model.Prim.uintOfBitVec` under every invariant that a call keeping the state and every
  existing block keeps, such as `MpzTied` at a ghost with the frame law
  (`MpzTied.of_preservesExistingBlocks`). `callsRefineAt_mk`: the typed calls of the modeled
  externs refine on the call route over `ofBitVecFunctions`, under every such invariant.
  `callsRefineAt_external` is that theorem at the external `lean_dec`; `ofBitVec_callReturn`,
  `ofBitVecCallRunAt` and `callsRefineAt_ofBitVec` are the three at the Clight1 `lean_dec`.

On a tagged `n`, `lean_dec` only tests `lean_is_scalar`. A `UInt64.ofBitVec` or `USize.ofBitVec`
on a natural number of `2 ^ 63` or more passes an MPZ object: `lean_uintN_of_nat` then calls
`lean_uintN_of_big_nat` and `lean_dec` calls `lean_dec_ref` on the heap. Neither is modeled, and
nothing is claimed for that branch. These are compiler IR → C refinement results (operational
refinement): some run of the call returns the related result, under the contract of `lean_unbox`.
-/

@[expose] public section

namespace CertiLean.EmitC.OfNatClight

open CertiLean.CompCert.V318

/-- The body of the Clight1 `lean_uintN_of_nat_mk` reads its parameter from memory. -/
theorem clight1OfNatMkFunction_body (kind : Kind) (pointer : Clight.CType)
    (argument : Clight.Ident) (mk : MkIdentifiers) :
    (clight1OfNatMkFunction kind pointer argument mk).body =
      ofNatMkStatement kind pointer mk (.variable argument pointer) :=
  rfl

section Steps

open ClightSemantics

/--
The Clight1 `lean_uintN_of_nat_mk` of `kind` in any Clight model: the function value of
`mk.ofNat` finds `ofNatFundef`, of the type `bigType kind pointer`, whose call on `[x]` returns
`converted` to the temporary `_t'1` in `innerMemory` (`ofNatCall`); the variable `r` lives at
`block`, storing the cast `stored` of `converted` there leaves `storedMemory`; the function value
of `mk.dec` finds `decFundef`, of the type `decType pointer`, whose call on `[x]` returns without
a result in `decMemory` (`decCall`); `r` then reads `loaded`, whose cast to the return type is
`result`. Then the function returns `result` and frees its locals.
-/
theorem clight1_ofNatMk_steps {model : Model} {functionEntry : FunctionEntry model}
    {kind : Kind} {pointer : Clight.CType} {argumentIdentifier : Clight.Ident}
    {mk : MkIdentifiers} {ofNatFundef decFundef : Clight.Fundef}
    {x ofNatValue decValue converted stored loaded result : model.Value}
    {ofNatTraces decTraces : List model.Trace} {block : model.Block}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory innerMemory storedMemory decMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1OfNatMkFunction kind pointer argumentIdentifier mk) [x]
        initialMemory locals temps bodyMemory)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable argumentIdentifier pointer) x)
    (argumentCast : model.cast x pointer pointer bodyMemory = some x)
    (classifyOfNat :
      model.classifyFunction (bigType kind pointer) =
        some ([pointer], kind.width.type, Clight.defaultCallingConvention))
    (evalOfNat : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable mk.ofNat (bigType kind pointer))
        ofNatValue)
    (findOfNat : model.findFunction ofNatValue = some ofNatFundef)
    (ofNatType : fundefType ofNatFundef = bigType kind pointer)
    (ofNatCall : ∀ (temps : TempEnvironment model) (continuation : Continuation model),
      Steps model functionEntry
        (.calling ofNatFundef [x]
          (.call (some mk.temporary) (clight1OfNatMkFunction kind pointer argumentIdentifier mk)
            locals temps continuation) bodyMemory)
        ofNatTraces
        (.executing (clight1OfNatMkFunction kind pointer argumentIdentifier mk) .skip
          continuation locals (temps.set mk.temporary converted) innerMemory))
    (resultBlock : locals mk.result = some (block, kind.width.type))
    (storeCast :
      model.cast converted kind.width.type kind.width.type innerMemory = some stored)
    (store :
      model.assign kind.width.type innerMemory block model.zeroOffset model.fullBitfield stored
        storedMemory)
    (decArgument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory (.variable argumentIdentifier pointer) x)
    (decArgumentCast : model.cast x pointer pointer storedMemory = some x)
    (classifyDec :
      model.classifyFunction (decType pointer) =
        some ([pointer], .void, Clight.defaultCallingConvention))
    (evalDec : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory (.variable mk.dec (decType pointer)) decValue)
    (findDec : model.findFunction decValue = some decFundef)
    (decFundefType : fundefType decFundef = decType pointer)
    (decCall : ∀ (temps : TempEnvironment model) (continuation : Continuation model),
      Steps model functionEntry
        (.calling decFundef [x]
          (.call none (clight1OfNatMkFunction kind pointer argumentIdentifier mk) locals temps
            continuation) storedMemory)
        decTraces
        (.executing (clight1OfNatMkFunction kind pointer argumentIdentifier mk) .skip
          continuation locals temps decMemory))
    (resultRead : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps decMemory (.variable mk.result kind.width.type) loaded)
    (returnCast : model.cast loaded kind.width.type kind.width.type decMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) decMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (clight1OfNatMkFunction kind pointer argumentIdentifier mk)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) := by
  have body := clight1OfNatMkFunction_body kind pointer argumentIdentifier mk
  rw [ofNatMkStatement] at body
  have callArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable argumentIdentifier pointer]
        [pointer] [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have decCallArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps storedMemory [.variable argumentIdentifier pointer]
        [pointer] [x] :=
    fun temps => .cons (decArgument temps) decArgumentCast .nil
  have resultLocation : ∀ temps : TempEnvironment model,
      EvalLValue model locals temps innerMemory (.variable mk.result kind.width.type)
        block model.zeroOffset model.fullBitfield :=
    fun _ => .local resultBlock
  have temporaryEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set mk.temporary converted) innerMemory
        (.tempVariable mk.temporary kind.width.type) converted :=
    fun _ => CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  clight_steps [entry, body, classifyOfNat, evalOfNat, findOfNat, ofNatType, callArgument,
    ofNatCall, resultLocation, temporaryEval, storeCast, store, classifyDec, evalDec, findDec,
    decFundefType, decCallArgument, decCall, resultRead, returnCast, freeLocals]

end Steps

end CertiLean.EmitC.OfNatClight

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OfNatClight
  (clight1OfNatFunction clight1OfNatMkFunction Identifiers MkIdentifiers)
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat
  (clightKind resultValue resultValue_related kinds functionIdentifier)

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
The call of the Clight1 `lean_dec` over the identifiers `decIds` on the tagged word of `payload`,
at a runtime that includes the adapted `lean_is_scalar`, under the facts of its scalar path (the
definition names distinct, `decIds.isScalar` the adapted `lean_is_scalar`, the temporary and
`decIds.isScalar` not the parameter): from `memory`, the call without a result from every caller
frame runs back to the caller, which executes `skip` with its own temporaries, in a memory that
preserves every block of `memory`. Only `lean_is_scalar` runs; `lean_dec_ref` is not called.
-/
theorem decScalar_callSteps (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {decIds : CtorReleaseHeaderClight.Identifiers}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember :
      (decIds.isScalar, .function (CtorReleaseHeaderClight.isScalarFundef decIds)) ∈
        program.input.definitions)
    (callDistinct : decIds.projection.callTemporary ≠ decIds.projection.objectParameter)
    (isScalarDistinct : decIds.isScalar ≠ decIds.projection.objectParameter)
    (memory : Memory.State) (payload : Nat) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction decIds))
            [.long (taggedWord payload)]
            (.call none caller callerLocals callerTemps continuation) memory)
          (GeneratedMain.Clight1Execution.RefCount.decScalarTraces (clightModel program runtime)
            (AdaptedHeader.isScalarTraces (clightModel program runtime)))
          (.executing caller .skip continuation callerLocals callerTemps finalMemory) := by
  have execution := DecRef.exists_decScalarExecution program runtime namesNodup isScalarMember
    callDistinct isScalarDistinct memory payload
  rw [IsScalarRuntimeLayer.extend_eq_of_includes isScalar] at execution
  obtain ⟨finalMemory, ⟨⟨_, execution⟩⟩, preservation⟩ := execution
  exact ⟨finalMemory, preservation, execution.steps⟩

end Concrete

/-- The program facts of `lean_uintN_of_nat_mk` of `kind` in the checked program `program` at the
identifiers `ids` of `lean_uintN_of_nat` and `mk` of its body, when `lean_dec` is the function
`dec`: those of `lean_uintN_of_nat` (`Contract.OfNat.Slice`); `mk.ofNat` is the Clight1
`lean_uintN_of_nat` of `kind` over `ids`; `mk.dec` is `dec`, of the type `void (lean_object *)`;
neither function is the parameter `ids.argument` or the variable `mk.result`, which are distinct.
`lean_uintN_of_big_nat` is not needed: the theorems run the scalar path of the conversion only. -/
structure MkSlice (program : CheckedProgram) (kind : Source.ScalarKind) (ids : Identifiers)
    (mk : MkIdentifiers) (dec : Clight.Fundef) : Prop
    extends Contract.OfNat.Slice program ids where
  ofNatMember :
    (mk.ofNat, .function (.internal
      (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer ids))) ∈
      program.input.definitions
  decMember : (mk.dec, .function dec) ∈ program.input.definitions
  decType : ClightSemantics.fundefType dec = OfNatClight.decType NatComparison.objectPointer
  ofNat_not_mem : mk.ofNat ∉ [ids.argument, mk.result]
  dec_not_mem : mk.dec ∉ [ids.argument, mk.result]
  argument_ne_result : ids.argument ≠ mk.result

/-- The call of the function `dec` on a tagged word returns: from every memory, on the word of every
number, the call without a result from every caller frame runs back to the caller, which executes
`skip` with its own temporaries, in a memory that preserves every block; the traces do not depend
on the caller frame. `lean_dec` is such a function: its Clight1 body
(`OfBitVecSlice.returnsOnTagged`) and the external function of the header
(`returnsOnTagged_external`). -/
def ReturnsOnTagged (program : CheckedProgram) (runtime : Runtime.Interface)
    (dec : Clight.Fundef) : Prop :=
  ∀ (memory : Memory.State) (payload : Nat),
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling dec [.long (taggedWord payload)]
            (.call none caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps finalMemory)

/-- The external function `lean_dec` that the headers declare
(`OwnershipDecrementHeaderClight.decSpec`), under `LP64ClightContext.context`. -/
def externalDec : Clight.Fundef :=
  RuntimeHeaderClight.externalFundef LP64ClightContext.context
    (OwnershipDecrementHeaderClight.decSpec LP64ClightContext.context)

/-- The call of the external `lean_dec` returns on a tagged word at every runtime with the rules of
the reference counts (`RefCountRuntimeLayer.Call.taggedDec`: `lean_dec` does nothing on a scalar,
`lean.h:750`). -/
theorem returnsOnTagged_external {program : CheckedProgram} {runtime : Runtime.Interface}
    (refCounts : RefCountRuntimeLayer.Includes runtime) :
    ReturnsOnTagged program runtime externalDec := fun memory payload =>
  ⟨memory, .refl memory, _, fun _ _ _ _ =>
    .cons (.externalFunction
        (refCounts.call (.taggedDec (IsScalarRuntimeLayer.taggedWord_odd payload))))
      (.cons .returnState (.refl _))⟩

/-- The program facts of `lean_uintN_of_nat_mk` of `kind` in the checked program `program` at the
identifiers `ids` of `lean_uintN_of_nat`, `mk` of its body and `decIds` of `lean_dec`: those of
`lean_uintN_of_nat` (`Contract.OfNat.Slice`); `mk.ofNat` is the Clight1 `lean_uintN_of_nat` of
`kind` over `ids`; `mk.dec` is the Clight1 `lean_dec` over `decIds`, whose `decIds.isScalar` is the
adapted `lean_is_scalar` at the pointer type `lean_object *`, and whose temporary and
`lean_is_scalar` are not its parameter; neither function is the parameter `ids.argument` or the
variable `mk.result`, which are distinct. `lean_dec_ref` and `lean_uintN_of_big_nat` are not
needed: the theorems run the scalar paths only. -/
structure OfBitVecSlice (program : CheckedProgram) (kind : Source.ScalarKind) (ids : Identifiers)
    (mk : MkIdentifiers) (decIds : CtorReleaseHeaderClight.Identifiers) : Prop
    extends Contract.OfNat.Slice program ids where
  ofNatMember :
    (mk.ofNat, .function (.internal
      (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer ids))) ∈
      program.input.definitions
  decMember :
    (mk.dec, .function (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction decIds))) ∈
      program.input.definitions
  decIsScalarMember :
    (decIds.isScalar, .function (CtorReleaseHeaderClight.isScalarFundef decIds)) ∈
      program.input.definitions
  decPointer : decIds.projection.objectPointerType = NatComparison.objectPointer
  decCallTemporary_ne_objectParameter :
    decIds.projection.callTemporary ≠ decIds.projection.objectParameter
  decIsScalar_ne_objectParameter : decIds.isScalar ≠ decIds.projection.objectParameter
  ofNat_not_mem : mk.ofNat ∉ [ids.argument, mk.result]
  dec_not_mem : mk.dec ∉ [ids.argument, mk.result]
  argument_ne_result : ids.argument ≠ mk.result

/-- The type of the Clight1 `lean_dec` over `decIds` is `void (lean_object *)` at its pointer
type. -/
theorem decFunction_type (decIds : CtorReleaseHeaderClight.Identifiers) :
    ClightSemantics.fundefType
        (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction decIds)) =
      OfNatClight.decType decIds.projection.objectPointerType :=
  rfl

/-- The slice with the Clight1 `lean_dec` is the slice at that function. -/
theorem OfBitVecSlice.toMkSlice {program : CheckedProgram} {kind : Source.ScalarKind}
    {ids : Identifiers} {mk : MkIdentifiers} {decIds : CtorReleaseHeaderClight.Identifiers}
    (slice : OfBitVecSlice program kind ids mk decIds) :
    MkSlice program kind ids mk
      (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction decIds)) :=
  { slice with decType := by rw [decFunction_type, slice.decPointer] }

/-- The call of the Clight1 `lean_dec` of a slice returns on a tagged word at every runtime with the
adapted `lean_is_scalar` (`decScalar_callSteps`). -/
theorem OfBitVecSlice.returnsOnTagged {program : CheckedProgram} {runtime : Runtime.Interface}
    {kind : Source.ScalarKind} {ids : Identifiers} {mk : MkIdentifiers}
    {decIds : CtorReleaseHeaderClight.Identifiers}
    (slice : OfBitVecSlice program kind ids mk decIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) :
    ReturnsOnTagged program runtime
      (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction decIds)) :=
  fun memory payload =>
  let ⟨finalMemory, preservation, run⟩ :=
    decScalar_callSteps isScalar slice.namesNodup slice.decIsScalarMember
      slice.decCallTemporary_ne_objectParameter slice.decIsScalar_ne_objectParameter memory payload
  ⟨finalMemory, preservation, _, run⟩

/-- The identifier of the function `lean_uintN_of_nat_mk` of `kind` in `ofBitVecSlicesProgram`:
`21` to `25`. -/
def mkFunctionIdentifier : Source.ScalarKind → Clight.Ident
  | .uint8 => .bit1 (.bit0 (.bit1 (.bit0 .one)))
  | .uint16 => .bit0 (.bit1 (.bit1 (.bit0 .one)))
  | .uint32 => .bit1 (.bit1 (.bit1 (.bit0 .one)))
  | .uint64 => .bit0 (.bit0 (.bit0 (.bit1 .one)))
  | .usize => .bit1 (.bit0 (.bit0 (.bit1 .one)))

/-- The identifier of `lean_dec` in `ofBitVecSlicesProgram`: `26`. -/
def decIdentifier : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit1 .one)))

/-- The identifiers of the body of `lean_uintN_of_nat_mk` of `kind` in `ofBitVecSlicesProgram`:
`lean_uintN_of_nat` at `functionIdentifier kind`, `lean_dec` at `decIdentifier`, the variable `r`
at `27` and the temporary `_t'1` at `28`. -/
def mkIdentifiers (kind : Source.ScalarKind) : MkIdentifiers where
  ofNat := functionIdentifier kind
  dec := decIdentifier
  result := .bit1 (.bit1 (.bit0 (.bit1 .one)))
  temporary := .bit0 (.bit0 (.bit1 (.bit1 .one)))

/-- The identifiers of `lean_dec` in `ofBitVecSlicesProgram`: the structure `lean_object` of
`LP64ClightContext.context`, the parameter at `OfNatClight.sliceIdentifiers.argument`, the
temporary at `OfNatClight.sliceIdentifiers.isScalarTemporary`, `lean_is_scalar` at
`OfNatClight.sliceIdentifiers.isScalar`, `lean_dec` at `decIdentifier` and `lean_dec_ref` at `29`,
which the program does not declare. The scalar path reads no other identifier; they are all `1`. -/
def decIdentifiers : CtorReleaseHeaderClight.Identifiers where
  projection :=
    { objectComposite := LP64ClightContext.sourceIdentifier "lean_object"
      ctorComposite := .one
      referenceCountField := .one
      scalarSizeField := .one
      otherField := .one
      tagField := .one
      headerField := .one
      objectsField := .one
      objectParameter := OfNatClight.sliceIdentifiers.argument
      indexParameter := .one
      offsetParameter := .one
      callTemporary := OfNatClight.sliceIdentifiers.isScalarTemporary
      toCtor := .one
      objectPointerData := .one
      objectGet := .one
      usizeGet := .one
      uint8Get := .one
      uint16Get := .one
      uint32Get := .one
      uint64Get := .one
      floatGet := .one
      float32Get := .one }
  box :=
    { box := .one
      boxParameter := .one
      mkOk := .one
      mkOkParameter := .one
      mkOkResult := .one
      mkOkAllocTemporary := .one
      allocCtor := .one
      ctorSet := .one }
  isScalar := OfNatClight.sliceIdentifiers.isScalar
  getRc := .one
  subRc := .one
  subParameter := .one
  decRefCold := .one
  decRef := .bit1 (.bit0 (.bit1 (.bit1 .one)))
  dec := decIdentifier
  release := .one
  objectsLocal := .one
  secondCallTemporary := .one

/-- A checked program with the slices of `lean_uintN_of_nat_mk` of every kind at
`OfNatClight.sliceIdentifiers` and `mkIdentifiers`: `lean_is_scalar` at `1`, `lean_unbox` at `2`,
the function `dec` for `lean_dec` at `decIdentifier`, the five functions `lean_uintN_of_nat` at
`functionIdentifier` and the five functions `lean_uintN_of_nat_mk` at `mkFunctionIdentifier`
(`lean_uintN_of_big_nat` and `lean_dec_ref`, which the large branches call, are not declared), and
no composite type. -/
def mkSlicesProgram (dec : Clight.Fundef) : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        (OfNatClight.sliceIdentifiers.isScalar,
            .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ::
          (OfNatClight.sliceIdentifiers.unbox, .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)) ::
          (decIdentifier, .function dec) ::
          (kinds.map fun kind =>
            (functionIdentifier kind, .function (.internal
              (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer
                OfNatClight.sliceIdentifiers)))) ++
          kinds.map fun kind =>
            (mkFunctionIdentifier kind, .function (.internal
              (clight1OfNatMkFunction (clightKind kind) NatComparison.objectPointer
                OfNatClight.sliceIdentifiers.argument (mkIdentifiers kind))))
      publicNames := kinds.map mkFunctionIdentifier
      main := mkFunctionIdentifier .uint8 }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- Every kind is in `kinds`. -/
theorem mem_kinds (kind : Source.ScalarKind) : kind ∈ kinds := by
  cases kind <;> simp [kinds]

/-- `mkSlicesProgram dec` has the slice of `lean_uintN_of_nat_mk` of every kind at
`OfNatClight.sliceIdentifiers`, `mkIdentifiers kind` and `dec`, for every function `dec` of the type
`void (lean_object *)`, such as the external `lean_dec` (`externalDec`). -/
theorem mkSlice_mkSlicesProgram {dec : Clight.Fundef}
    (decType : ClightSemantics.fundefType dec = OfNatClight.decType NatComparison.objectPointer)
    (kind : Source.ScalarKind) :
    MkSlice (mkSlicesProgram dec) kind OfNatClight.sliceIdentifiers (mkIdentifiers kind) dec where
  namesNodup := by
    show (List.map Prod.fst (_ :: _ :: _ :: _)).Nodup
    simp only [List.map_cons]
    decide
  isScalarMember := .head _
  unboxMember := .external (.tail _ (.head _))
  isScalar_not_mem := by decide
  unbox_not_mem := by decide
  ofNatMember :=
    .tail _ (.tail _ (.tail _ (List.mem_append_left _
      (List.mem_map.2 ⟨kind, mem_kinds kind, rfl⟩))))
  decMember := .tail _ (.tail _ (.head _))
  decType
  ofNat_not_mem := by cases kind <;> decide
  dec_not_mem := by cases kind <;> decide
  argument_ne_result := by cases kind <;> decide

/-- `mkSlicesProgram` with the Clight1 `lean_dec` over `decIdentifiers`. -/
abbrev ofBitVecSlicesProgram : CheckedProgram :=
  mkSlicesProgram (.internal (GeneratedMain.DataRuntimeHeaderClight.decFunction decIdentifiers))

/-- `ofBitVecSlicesProgram` has the slice of `lean_uintN_of_nat_mk` of every kind at
`OfNatClight.sliceIdentifiers`, `mkIdentifiers kind` and `decIdentifiers`. -/
theorem ofBitVecSlice_ofBitVecSlicesProgram (kind : Source.ScalarKind) :
    OfBitVecSlice ofBitVecSlicesProgram kind OfNatClight.sliceIdentifiers (mkIdentifiers kind)
      decIdentifiers where
  namesNodup := by decide
  isScalarMember := .head _
  unboxMember := .external (.tail _ (.head _))
  isScalar_not_mem := by decide
  unbox_not_mem := by decide
  ofNatMember :=
    .tail _ (.tail _ (.tail _ (List.mem_append_left _
      (List.mem_map.2 ⟨kind, mem_kinds kind, rfl⟩))))
  decMember := .tail _ (.tail _ (.head _))
  decIsScalarMember := .head _
  decPointer := rfl
  decCallTemporary_ne_objectParameter := by decide
  decIsScalar_ne_objectParameter := by decide
  ofNat_not_mem := by cases kind <;> decide
  dec_not_mem := by cases kind <;> decide
  argument_ne_result := by cases kind <;> decide

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface} {kind : Source.ScalarKind}
  {ids : Identifiers} {mk : MkIdentifiers} {decIds : CtorReleaseHeaderClight.Identifiers}

/--
The call of the Clight1 `lean_uintN_of_nat_mk` of `kind` in the concrete model under the slice at
the function `dec` (`MkSlice`), which returns on tagged words (`released`), on the tagged word of
`n < 2 ^ 63`, at a runtime that includes the adapted `lean_is_scalar` and the contracts at `ghost`:
from `memory`, the call from every caller frame runs back to the caller,
which executes `skip` with `resultValue kind n` (`n` modulo the width of `kind`) in the
temporary, in a memory that preserves every block of `memory`. The body calls `lean_uintN_of_nat`
(`Contract.OfNat.ofNat_callReturn`), stores its result in the variable `r`, a block that `memory`
does not have, calls `lean_dec` on the tagged word, which returns and keeps the parameter and `r`
(`released`), and returns `r`. The traces do not depend on the caller frame.
-/
theorem mk_callReturn {dec : Clight.Fundef} (slice : MkSlice program kind ids mk dec)
    (released : ReturnsOnTagged program runtime dec)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) {n : Nat}
    (small : n < 2 ^ 63) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling
            (.internal (clight1OfNatMkFunction (clightKind kind) NatComparison.objectPointer
              ids.argument mk))
            [.long (taggedWord n)]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (resultValue kind n)) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (clight1OfNatMkFunction (clightKind kind) NatComparison.objectPointer ids.argument mk)
      [.long (taggedWord n)] memory
      (by simpa [clight1OfNatMkFunction] using slice.argument_ne_result)
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  obtain ⟨resultBlock, resultLookup⟩ :=
    entry.variableLookup (identifier := mk.result) (type := (clightKind kind).width.type)
      (List.mem_singleton_self _)
  let ofNatFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.ofNatMember locals (entry.localAbsent slice.ofNat_not_mem)
  obtain ⟨innerMemory, innerPreservation, _, innerRun⟩ :=
    Contract.OfNat.ofNat_callReturn slice.toSlice isScalar contracts kind small bodyMemory
  obtain ⟨_, _, returnCast⟩ := Contract.OfNat.ofNat_casts program runtime innerMemory kind n
  have casted := (byValueAssignment program runtime).castedAfterCast returnCast
  have byValue : ClightSemantics.ByValueType (clightKind kind).width.type := by
    cases kind <;> first | exact .int _ _ _ | exact .long _ _
  have invariant :=
    (Memory.functionEntry_localAllocationInvariant program runtime entry).ofPreservesExistingBlocks
      innerPreservation
  obtain ⟨storedMemory, assignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := program) (runtime := runtime)
      invariant).scalar (value := resultValue kind n) byValue resultLookup
  have resultFresh : ¬ memory.validBlock resultBlock :=
    Memory.functionEntry_blocksOfLocalsFresh program runtime entry (resultBlock, 0, _)
      (List.mem_map.mpr ⟨(mk.result, (resultBlock, _)),
        (locals.elementsLookup mk.result (resultBlock, _)).mpr resultLookup, rfl⟩)
  let innerRead := Laws.LocalRead.afterEntryPreservation entry read innerPreservation
  have different : resultBlock ≠ innerRead.block := fun same =>
    slice.argument_ne_result
      (Memory.functionEntry_localBlocksInjective program runtime entry innerRead.lookup
        resultLookup same.symm)
  let argumentRead : Clight1.InternalExecution.LocalRead (clightModel program runtime) locals
      storedMemory ids.argument NatComparison.objectPointer (.long (taggedWord n)) :=
    { block := innerRead.block
      lookup := innerRead.lookup
      dereference := (Laws.assignmentSeparation program runtime).preservesOtherDereference
        different assignment innerRead.dereference }
  obtain ⟨decMemory, decPreservation, _, decRun⟩ := released storedMemory n
  let decFunction :=
    (Laws.globalEnvironment program runtime storedMemory).resolveFunctionMember
      slice.namesNodup slice.decMember locals (entry.localAbsent slice.dec_not_mem)
  have evalDec : ∀ later : ClightSemantics.TempEnvironment (clightModel program runtime),
      ClightSemantics.EvalExpr (clightModel program runtime) locals later storedMemory
        (.variable mk.dec (OfNatClight.decType NatComparison.objectPointer))
        decFunction.value := by
    intro later
    rw [← slice.decType]
    exact decFunction.evaluation later
  have storedValid : storedMemory.validBlock resultBlock :=
    (Memory.LocalAllocationInvariant.assign (runtime := runtime) invariant assignment).blockValid
      resultLookup
  let resultRead :=
    Laws.localReadOfPreservesExistingBlocks
      (identifier := mk.result) (type := (clightKind kind).width.type)
      { block := resultBlock
        lookup := resultLookup
        dereference :=
          (byValueAssignment program runtime).byValueReadback byValue casted assignment }
      decPreservation storedValid
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      ((Memory.LocalAllocationInvariant.assign (runtime := runtime) invariant
        assignment).ofPreservesExistingBlocks decPreservation)
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have preservation : memory.PreservesExistingBlocks finalMemory :=
    ((((Memory.functionEntry_preservesExistingBlocks program runtime entry).trans
      innerPreservation).assignLocation resultFresh assignment).trans decPreservation).freeList
      (Memory.functionEntry_blocksOfLocalsFresh program runtime entry) freeLocals
  exact ⟨finalMemory, preservation, OfNatClight.clight1_ofNatMk_steps entry
    (fun _ => read.evaluation) rfl rfl ofNatFunction.evaluation ofNatFunction.findFunction rfl
    (fun temps continuation => innerRun _ _ _ temps continuation) resultLookup
    (casted innerMemory) assignment (fun _ => argumentRead.evaluation) rfl rfl evalDec
    decFunction.findFunction slice.decType
    (fun temps continuation => decRun _ locals temps continuation)
    (fun _ => resultRead.evaluation) (casted decMemory) freeLocals⟩

/-- `mk_callReturn` with the Clight1 `lean_dec` over the identifiers `decIds` (`OfBitVecSlice`),
which returns on tagged words (`OfBitVecSlice.returnsOnTagged`). -/
theorem ofBitVec_callReturn (slice : OfBitVecSlice program kind ids mk decIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost) {n : Nat}
    (small : n < 2 ^ 63) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling
            (.internal (clight1OfNatMkFunction (clightKind kind) NatComparison.objectPointer
              ids.argument mk))
            [.long (taggedWord n)]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (resultValue kind n)) finalMemory) :=
  mk_callReturn slice.toMkSlice (slice.returnsOnTagged isScalar) isScalar contracts small memory

end Concrete

section Refinement

variable {program : CheckedProgram} {runtime : Runtime.Interface} {kind : Source.ScalarKind}
  {ids : Identifiers} {mk : MkIdentifiers} {decIds : CtorReleaseHeaderClight.Identifiers}

/--
**`lean_uintN_of_nat_mk` refines the source `ofBitVec` externs under every invariant their calls
keep.** Under the slice of `lean_uintN_of_nat_mk` of `kind` at the function `dec` (`MkSlice`), which
returns on tagged words (`released`), at a runtime that includes the adapted `lean_is_scalar` and
the contracts at a ghost `ghost` (every ghost: the call reads no MPZ object), a source step of the
`ofBitVec` extern `name` of `kind` (`ScalarKind.ofBitVecName`: `UInt8.ofBitVec`, …,
`USize.ofBitVec`) from `state` to `finalState` with the result `result` has a `ClightCallRunAt good`
of the Clight1 `lean_uintN_of_nat_mk` of `kind`, for every invariant `good` of the world, the source
state and the memory that a call keeping the state and every existing block keeps (`keeps`), such as
`MpzTied ghost entry` at a ghost with the frame law (`MpzTied.of_preservesExistingBlocks`). The
source step takes a tagged `n < 2 ^ 63` (`Source.Model.Prim.uintOfBitVec`), so
`lean_uintN_of_big_nat` does not run and `lean_dec` releases nothing.
-/
theorem mkCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {dec : Clight.Fundef} (slice : MkSlice program kind ids mk dec)
    (released : ReturnsOnTagged program runtime dec)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {name : Lean.Name} {arguments : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (named : kind.ofBitVecName = name)
    (step : Source.Model.Prim name arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (clight1OfNatMkFunction (clightKind kind) NatComparison.objectPointer ids.argument mk)
      resultTyped arguments state finalState result := by
  obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uintOfBitVec_inv named step
  exact Contract.OfNat.callRunAt_of_tagged (resultValue_related · kind n)
    (mk_callReturn slice released isScalar contracts
      (by rw [← CertiLean.Runtime.smallNatBound_lean64]; exact small)) keeps typed

/-- `mkCallRunAt` with the Clight1 `lean_dec` over the identifiers `decIds` (`OfBitVecSlice`), which
returns on tagged words (`OfBitVecSlice.returnsOnTagged`). -/
theorem ofBitVecCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : OfBitVecSlice program kind ids mk decIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {name : Lean.Name} {arguments : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (named : kind.ofBitVecName = name)
    (step : Source.Model.Prim name arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds
      (clight1OfNatMkFunction (clightKind kind) NatComparison.objectPointer ids.argument mk)
      resultTyped arguments state finalState result :=
  mkCallRunAt slice.toMkSlice (slice.returnsOnTagged isScalar) isScalar contracts keeps named step
    typed

/-- The kind whose `ofBitVec` extern (`UInt8.ofBitVec`, …, `USize.ofBitVec`) is the canonical name
of `name`, if any. -/
def ofBitVecSource? (name : Lean.Name) : Option Source.ScalarKind :=
  kinds.find? fun kind => kind.ofBitVecName = Source.canonical name

/-- `ofBitVecSource?` finds the kind of the canonical name. -/
theorem ofBitVecName_of_ofBitVecSource? {name : Lean.Name} {kind : Source.ScalarKind}
    (found : ofBitVecSource? name = some kind) : kind.ofBitVecName = Source.canonical name := by
  unfold ofBitVecSource? at found
  simpa using List.find?_some found

/-- The Clight functions of the `ofBitVec` externs of the kinds `selected`: every name whose
canonical name is the `ofBitVec` extern of a kind `kind` with `selected kind` maps to the Clight1
`lean_uintN_of_nat_mk` of `kind` over the parameter `(ids kind).argument` and the identifiers
`mk kind`, and no other name maps to a function. -/
def ofBitVecFunctions (selected : Source.ScalarKind → Bool) (ids : Source.ScalarKind → Identifiers)
    (mk : Source.ScalarKind → MkIdentifiers) : Lean.Name → Option Clight.Function :=
  fun name =>
    ((ofBitVecSource? name).filter selected).map fun kind =>
      clight1OfNatMkFunction (clightKind kind) NatComparison.objectPointer (ids kind).argument
        (mk kind)

/--
**The `ofBitVec` externs refine on the call route under every invariant their calls keep.** For
identifiers `ids kind` and `mk kind` of every kind of `selected` under the slice of
`lean_uintN_of_nat_mk` of `program` at the function `dec` (`MkSlice`), which returns on tagged words
(`released`), at a runtime that includes the adapted `lean_is_scalar` and the contracts at a ghost
`ghost` (every ghost), every module `P` that declares no name whose canonical name is an `ofBitVec`
extern (`undeclared`), and every invariant `good` that a call keeping the state and every existing
block keeps (`keeps`), the typed calls of the modeled externs (`Source.Model.prim`) refine over
`ofBitVecFunctions selected ids mk` under `good` (`CallsRefineAt good`): a call of
`UInt8.ofBitVec`, …, `USize.ofBitVec`, or of another constant with its C function
(`Source.Model.Prim.toCanonical`), keeps the state, and `mkCallRunAt` runs it on Clight.
Instance: `good := MpzTied ghost entry` at a ghost with the frame law
(`MpzTied.of_preservesExistingBlocks`), the call premise of
`CalleeBodyReady.framedLocatedRecursive_mpzTied`.
-/
theorem callsRefineAt_mk {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → Identifiers} {mk : Source.ScalarKind → MkIdentifiers}
    {dec : Clight.Fundef}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      MkSlice program kind (ids kind) (mk kind) dec)
    (released : ReturnsOnTagged program runtime dec)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind,
      Source.canonical d.name ≠ kind.ofBitVecName) :
    CallsRefineAt good program runtime projectionIds P (ofBitVecFunctions selected ids mk)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  obtain ⟨kind, found, rfl⟩ := Option.map_eq_some_iff.1 mapped
  obtain ⟨found, chosen⟩ := Option.filter_eq_some_iff.1 found
  have named := ofBitVecName_of_ofBitVecSource? found
  have step : Source.Model.Prim kind.ofBitVecName arguments state finalState result := by
    rw [named]
    exact Source.Model.Prim.toCanonical call
  obtain ⟨_, _, rfl, rfl, _⟩ := Source.Model.Prim.uintOfBitVec_inv rfl step
  refine ⟨fun _ => rfl, mkCallRunAt (slices kind chosen) released isScalar contracts
    (fun _ _ _ _ _ relation => keeps relation) rfl step ?_⟩
  rintro ⟨d, member, declared⟩
  exact (undeclared d member kind (by rw [declared]; exact named.symm)).elim

/-- `callsRefineAt_mk` with the Clight1 `lean_dec` over the identifiers `decIds`
(`OfBitVecSlice`), which returns on tagged words when a kind is selected
(`OfBitVecSlice.returnsOnTagged`). -/
theorem callsRefineAt_ofBitVec {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → Identifiers} {mk : Source.ScalarKind → MkIdentifiers}
    {decIds : CtorReleaseHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      OfBitVecSlice program kind (ids kind) (mk kind) decIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind,
      Source.canonical d.name ≠ kind.ofBitVecName) :
    CallsRefineAt good program runtime projectionIds P (ofBitVecFunctions selected ids mk)
      Source.Model.prim := by
  by_cases some : ∃ kind, selected kind = true
  · obtain ⟨kind, chosen⟩ := some
    exact callsRefineAt_mk (fun kind chosen => (slices kind chosen).toMkSlice)
      ((slices kind chosen).returnsOnTagged isScalar) isScalar contracts keeps undeclared
  · intro name arguments state finalState result _ function mapped
    obtain ⟨kind, found, rfl⟩ := Option.map_eq_some_iff.1 mapped
    exact absurd ⟨kind, (Option.filter_eq_some_iff.1 found).2⟩ some

/-- `callsRefineAt_mk` with the external `lean_dec` of the header (`externalDec`), at a runtime that
also has the rules of the reference counts (`refCounts`). -/
theorem callsRefineAt_external {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → Identifiers} {mk : Source.ScalarKind → MkIdentifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      MkSlice program kind (ids kind) (mk kind) externalDec)
    (refCounts : RefCountRuntimeLayer.Includes runtime)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind,
      Source.canonical d.name ≠ kind.ofBitVecName) :
    CallsRefineAt good program runtime projectionIds P (ofBitVecFunctions selected ids mk)
      Source.Model.prim :=
  callsRefineAt_mk slices (returnsOnTagged_external refCounts) isScalar contracts keeps undeclared

end Refinement

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfBitVec
