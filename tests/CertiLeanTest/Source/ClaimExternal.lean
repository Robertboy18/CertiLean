/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.ClaimExternal
import CertiLean.EndToEnd.Claim.Object
import CertiLean.Simulation.Concrete.Layers.RefCountFunctional
import CertiLeanExamples.KeepOpt
import CertiLeanExamples.FirstExport.Execution
import CertiLean.Simulation.Dispatcher
import CertiLean.Tactic.Axioms

/-!
# Tests for Lean source → C correctness across reference-count calls

`keepOpt (p : @& Option UInt32) := p` (`EndToEnd.KeepOpt`), whose generated body is
`lean_inc(v_p_1_); return v_p_1_;` with the external `lean_inc` of the replacement header:

* `loweredClosed`: the set of `keepOpt`'s Clight function is closed under calls into itself and
  into the reference-count payloads `RefCountRuntimeLayer.Payload` (`ExternalCallsClosed`), by
  `externalCallsClosed_of_definitions` from the function table of `KeepOpt.checked`;
* `callsFunctional`: the reference-count calls of
  `RefCountRuntimeLayer.extend Runtime.Interface.empty` are functional in every program
  (`RefCountRuntimeLayer.externalsFunctional_extend`);
* `objectFieldOutputs`: results of type `Option UInt32` as `lean_box(0)` or a pointer to an object
  whose field holds `lean_box(n)` in the memory of the call;
* `keepOpt_returnsCorrectly`: the existential form, from `KeepOpt.returns`;
* `keepOpt_totalCorrect_callMemory`: total correctness of `keepOpt` at its Lean definition over
  `clightMemorySystem`, with the returned value read in the memory of the call (the final memory
  is not read), by
  `totalCorrect_of_externalCallsClosed_memory`; `keepOpt_totalCorrect`: the same over
  `clightSystem`, through `clightSystem_projection`.

`firstExport (p : Option UInt32 × UInt32) := p.1` (`EndToEnd.FirstExport`), whose generated body
calls `lean_ctor_get`, `lean_inc` and `lean_dec_ref`, which calls `lean_dec_ref_cold` when the
pair's count reaches 0:

* `firstExportClosed`: the internal functions of `firstExportNames` (the generated function,
  `lean_ctor_get` and `lean_dec_ref` with the header functions they call) are closed under calls
  into themselves and into `RefCountRuntimeLayer.Payload`, by `externalCallsClosed_of_names` from
  the kernel check `firstExportNames_check`;
* `firstExportInputs`, `argumentImage_field`: the arguments `(o, n)` placed by the heap image
  `FirstExport.argumentImage o n` in any memory, where the field of `some k` holds `lean_box(k)`;
* `firstExport_returnsCorrectly`: the existential form (`ReturnsCorrectly`, neither partial correctness nor
  total correctness on its own), from `FirstExport.returns`;
* `firstExport_totalCorrect_callMemory`, `firstExport_totalCorrect`: total correctness of `firstExport` at
  its Lean definition over `clightMemorySystem` and `clightSystem`, with the returned value read in
  the memory of the call (the final memory is not read), with the functional cold release
  (`RefCountRuntimeLayer.ColdRelease.functional`).
-/

namespace CertiLeanTest.Source.ClaimExternal

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The global name of `lean_inc` in `KeepOpt.checked`. -/
def incName : Clight.Ident := LP64ClightContext.sourceIdentifier "lean_inc"

/-- The declaration of `lean_inc` in the replacement header: the external
`void lean_inc(lean_object *)`. -/
def incFundef : Clight.Fundef :=
  .external (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
    [objectPointer] .void Clight.defaultCallingConvention

/-- `KeepOpt.checked` declares `lean_inc` as `incFundef`. -/
theorem lookup_inc :
    KeepOpt.checked.input.definitions.lookup incName = some (.function incFundef) := by
  kernel_rfl

/-- The callee expression `lean_inc` of `keepOpt`'s body. -/
def incCallee : Clight.Expr := .variable incName (ClightSemantics.fundefType incFundef)

open Classical in
/-- The callee predicate: the expression `incCallee`. -/
noncomputable def isIncCallee (expression : Clight.Expr) : Bool := decide (expression = incCallee)

/-- The Clight function of `keepOpt`. -/
def Lowered (function : Clight.Function) : Prop := function = KeepOpt.lowered.function

variable {runtime : Concrete.Runtime.Interface}

/-- `Lowered` is closed under calls into itself and into the reference-count payloads with
`isIncCallee` in `clightModel KeepOpt.checked runtime` with the Clight1 entry. -/
theorem loweredClosed :
    ClightSemantics.ExternalCallsClosed (clightModel KeepOpt.checked runtime)
      (Clight1FunctionEntry KeepOpt.checked runtime) Lowered RefCountRuntimeLayer.Payload
      isIncCallee := by
  refine externalCallsClosed_of_definitions (program := KeepOpt.checked)
    KeepOpt.programCertificate.definitionNamesNodup ?_ ?_
  · rintro _ rfl
    rw [KeepOpt.lowered_body]
    simp [isIncCallee, incCallee, incName, incFundef, ClightSemantics.fundefType,
      Clight.Statement.callsWithin]
  · intro expression h
    have h : expression = incCallee := @of_decide_eq_true _ (Classical.propDecidable _) h
    subst h
    refine ⟨incName, incFundef, rfl, mem_of_lookup lookup_inc,
      Or.inr ⟨_, _, _, _, rfl, Or.inl rfl⟩, ?_⟩
    rintro _ rfl
    rw [KeepOpt.lowered_parameters, KeepOpt.lowered_variables]
    decide

/-- The reference-count calls of `RefCountRuntimeLayer.extend Runtime.Interface.empty`, the
cold release `lean_dec_ref_cold` included, are functional in every program: the
`ExternalsFunctional` premise of total correctness. -/
theorem callsFunctional (program : CheckedProgram) :
    ClightSemantics.ExternalsFunctional
      (clightModel program (RefCountRuntimeLayer.extend Runtime.Interface.empty))
      RefCountRuntimeLayer.Payload :=
  RefCountRuntimeLayer.externalsFunctional_extend fun _ h => h

/-- Results of type `Option UInt32` returned as objects of the memory of the call: `none` as
`lean_box(0)` (the word 1), `some n` as a pointer to offset 0 of a block whose field at byte 8
holds `lean_box(n)` in the memory of the call. -/
def objectFieldOutputs (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) :
    Outputs (ClightCall program runtime) (Option UInt32) Concrete.Value where
  Rep x
    | none, v => v = .long 1
    | some n, v => ∃ block, v = .pointer block Offset.zero ∧
        x.memory.load .int64 block 8 = some (.long (taggedWord n.toNat))
  distinguishes x b b' v h h' := by
    cases b with
    | none =>
      cases b' with
      | none => rfl
      | some n' =>
        obtain ⟨_, rfl, _⟩ := h'
        cases h
    | some n =>
      cases b' with
      | none =>
        obtain ⟨_, rfl, _⟩ := h
        cases h'
      | some n' =>
        obtain ⟨block, rfl, hload⟩ := h
        obtain ⟨block', hv, hload'⟩ := h'
        cases hv
        have hword := Value.long.inj (Option.some.inj (hload.symm.trans hload'))
        have := congrArg UInt64.toNat hword
        simp only [taggedWord, UInt64.toNat_ofNat'] at this
        have hn := n.toNat_lt
        have hn' := n'.toNat_lt
        congr 1
        apply UInt32.toNat.inj
        omega

/-- The field of the object `(objectArgument m (some n)).1` holds `lean_box(n)`. -/
theorem objectArgument_field (m : Memory.State) (n : UInt32) :
    (objectArgument m (some n)).1.load .int64 m.nextBlock 8 =
      some (.long (taggedWord n.toNat)) := by
  obtain ⟨_, _, store⟩ := exists_objectArgument_allocation m n
  rw [Memory.State.load_store_same store]
  simp [Memory.decode, Memory.encode, Memory.projectBytes_injectBytes,
    Memory.natOfBytes_bytesOfUInt64]

/-- **The existential form for `keepOpt`.** Every represented call of `keepOpt`'s Clight
function, in `RefCountRuntimeLayer.extend base` for every `base`, has a run that returns its
argument, which represents `keepOpt o` (`KeepOpt.returns`). -/
theorem keepOpt_returnsCorrectly (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly
      (clightRun KeepOpt.checked (RefCountRuntimeLayer.extend base) KeepOpt.lowered.function)
      (objectInputs KeepOpt.checked (RefCountRuntimeLayer.extend base))
      (objectFieldOutputs KeepOpt.checked (RefCountRuntimeLayer.extend base)) KeepOpt.keepOpt := by
  rintro o ⟨arguments, memory, continuation⟩ ⟨m, hmemory, harguments⟩
  simp only at hmemory harguments
  subst hmemory harguments
  obtain ⟨traces, finalMemory, steps⟩ := KeepOpt.returns base o m continuation
  refine ⟨_, ⟨traces, finalMemory, steps⟩, ?_⟩
  cases o with
  | none => rfl
  | some n => exact ⟨m.nextBlock, rfl, objectArgument_field m n⟩

/-- **Total correctness of a body that calls `lean_inc`, over `clightMemorySystem`.** Every execution of
`keepOpt`'s Clight function in `RefCountRuntimeLayer.extend Runtime.Interface.empty`, from a call
on the C representation of `o : Option UInt32` placed in any memory (`objectInputs`) with a call
continuation, ends, and every outcome (returned value and final memory) at which it ends has a
value that represents `keepOpt o` in the memory of the call (`objectFieldOutputs`, pulled back
along `Prod.fst`; the final memory is not read), by
`totalCorrect_of_externalCallsClosed_memory` with `loweredClosed` and `callsFunctional`. -/
theorem keepOpt_totalCorrect_callMemory :
    TotalCorrect
      (clightMemorySystem KeepOpt.checked (RefCountRuntimeLayer.extend Runtime.Interface.empty)
        KeepOpt.lowered.function)
      ((objectInputs KeepOpt.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty)).atCalls fun _ _ h => h)
      ((objectFieldOutputs KeepOpt.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty)).comap Prod.fst)
      KeepOpt.keepOpt :=
  totalCorrect_of_externalCallsClosed_memory loweredClosed (callsFunctional _) rfl
    (fun _ _ h => h) (fun _ _ _ h => h) (keepOpt_returnsCorrectly _).memory

/-- **Total correctness of a body that calls `lean_inc`.** Every execution of `keepOpt`'s Clight function in
`RefCountRuntimeLayer.extend Runtime.Interface.empty`, from a call on the C representation of
`o : Option UInt32` placed in any memory (`objectInputs`) with a call continuation, ends, and every
outcome at which it ends represents `keepOpt o` in the memory of the call (`objectFieldOutputs`):
`keepOpt_totalCorrect_callMemory` through `clightSystem_projection`. -/
theorem keepOpt_totalCorrect :
    TotalCorrect
      (clightSystem KeepOpt.checked (RefCountRuntimeLayer.extend Runtime.Interface.empty)
        KeepOpt.lowered.function)
      ((objectInputs KeepOpt.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty)).atCalls fun _ _ h => h)
      (objectFieldOutputs KeepOpt.checked (RefCountRuntimeLayer.extend Runtime.Interface.empty))
      KeepOpt.keepOpt :=
  (clightSystem_projection _ _ _).totalCorrect keepOpt_totalCorrect_callMemory

/-! ### `firstExport`, whose body releases its argument -/

/-- The source names of the internal C functions that a call of `firstExport` runs: its own,
`lean_ctor_get` and its helpers, and `lean_dec_ref` and its helpers. -/
def firstExportNames : List String :=
  ["t3_first_export", "lean_ctor_get", "lean_ctor_obj_cptr", "lean_to_ctor", "lean_dec_ref",
    "lean_internal_get_rc", "lean_internal_sub_rc"]

/-- The external C functions that the functions of `firstExportNames` call: `lean_inc` and
`lean_dec_ref_cold`. -/
def firstExportExternals : List String := ["lean_inc", "lean_dec_ref_cold"]

/-- Each name of `firstExportNames` defines an internal function whose body calls only the
functions of `firstExportExternals ++ firstExportNames` and whose parameters and locals avoid
their names, by `kernel_rfl` (a helper for `firstExportClosed`, no compilation claim). -/
theorem firstExportNames_check :
    namesClosedCheck FirstExport.checked firstExportExternals firstExportNames = true := by
  kernel_rfl

/-- `FirstExport.checked` declares `lean_inc` and `lean_dec_ref_cold` as the externals of
`RefCountRuntimeLayer.Payload` (a helper, no compilation claim). -/
theorem firstExportFundef_external :
    namedFundef FirstExport.checked "lean_inc" = some (.external
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [objectPointer] .void Clight.defaultCallingConvention) ∧
    namedFundef FirstExport.checked "lean_dec_ref_cold" = some (.external
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec_ref_cold")
      [objectPointer] .void Clight.defaultCallingConvention) :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- The functions named by `firstExportNames` are closed under calls into themselves and into the
reference-count payloads in `clightModel FirstExport.checked runtime` with the Clight1 entry, by
`externalCallsClosed_of_names` with `firstExportNames_check`: the `ExternalCallsClosed` premise of
total correctness. -/
theorem firstExportClosed :
    ClightSemantics.ExternalCallsClosed (clightModel FirstExport.checked runtime)
      (Clight1FunctionEntry FirstExport.checked runtime)
      (NamedFunctions FirstExport.checked firstExportNames) RefCountRuntimeLayer.Payload
      (namedCallee FirstExport.checked (firstExportExternals ++ firstExportNames)) :=
  externalCallsClosed_of_names (program := FirstExport.checked)
    FirstExport.programCertificate.definitionNamesNodup firstExportNames_check
    fun name member _ h => by
      simp only [firstExportExternals, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [firstExportFundef_external.1] at h
        cases h
        exact ⟨_, _, _, _, rfl, .inl rfl⟩
      · rw [firstExportFundef_external.2] at h
        cases h
        exact ⟨_, _, _, _, rfl, .inr (.inr (.inr (.inr (.inl rfl))))⟩

/-- The inputs of `firstExport`: `(o, n)` placed by its heap image `FirstExport.argumentImage o n`
in the caller's memory `m`, and the call passes the pointer to the pair. -/
def firstExportInputs (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) :
    Inputs (Option UInt32 × UInt32) (ClightCall program runtime) :=
  clightSetupInputs program runtime fun p m =>
    (((FirstExport.argumentImage p.1 p.2).1.target m).1,
      [(FirstExport.argumentImage p.1 p.2).2.target
        ((FirstExport.argumentImage p.1 p.2).1.target m).2])

/-- In the memory of the image of `(some k, n)`, the C value of `some k` is a pointer to offset 0
of the block `m.nextBlock`, whose field at byte 8 holds `lean_box(k)` (a helper for the output
relation, no compilation claim). -/
theorem argumentImage_field (m : Memory.State) (k n : UInt32) :
    (objectImage (some k)).2.target ((FirstExport.argumentImage (some k) n).1.target m).2 =
        .pointer m.nextBlock Offset.zero ∧
      ((FirstExport.argumentImage (some k) n).1.target m).1.load .int64 m.nextBlock 8 =
        some (.long (taggedWord k.toNat)) := by
  refine ⟨rfl, ?_⟩
  have load : ((objectImage (some k)).1.target m).1.load .int64 m.nextBlock 8 =
      some (.long (taggedWord k.toNat)) := by
    rw [← congrArg Prod.fst (objectArgument_eq m (some k))]
    exact objectArgument_field m k
  obtain ⟨block, hblock, valid, -⟩ := HeapImage.writable_target (objectImage (some k)).1 m
    (.pointer m.nextBlock Offset.zero) (List.mem_singleton_self _)
  cases hblock
  have transition := ConstructorImage.allocate_transition
    ⟨0, [.ref 0, .tagged n.toNat], [], []⟩ ((objectImage (some k)).1.target m).1
  have fresh : ¬ ((objectImage (some k)).1.target m).1.validBlock
      ((objectImage (some k)).1.target m).1.nextBlock := by
    simp [Memory.State.validBlock]
  have preservation := preservesExistingBlocks_storeObjectFields fresh 0
    ([ImageValue.ref 0, .tagged n.toNat].map
      (ImageValue.target [.pointer m.nextBlock Offset.zero])) _
    transition.preservesExistingBlocks
  exact ((preservation.agrees _ valid).load .int64 8).symm.trans load

/-- **The existential form for `firstExport`.** Every represented call of `firstExport`'s Clight
function, in `RefCountRuntimeLayer.extend base` for every `base`, has a run that returns the C
value of the pair's first field, which represents `firstExport (o, n)` (`FirstExport.returns`).
This is `ReturnsCorrectly`, neither partial correctness nor total correctness on its own. -/
theorem firstExport_returnsCorrectly (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly
      (clightRun FirstExport.checked (RefCountRuntimeLayer.extend base)
        FirstExport.lowered.function)
      (firstExportInputs FirstExport.checked (RefCountRuntimeLayer.extend base))
      (objectFieldOutputs FirstExport.checked (RefCountRuntimeLayer.extend base))
      FirstExport.firstExport := by
  rintro ⟨o, n⟩ ⟨arguments, memory, continuation⟩ ⟨m, hmemory, harguments⟩
  simp only at hmemory harguments
  subst hmemory harguments
  obtain ⟨traces, finalMemory, steps⟩ := FirstExport.returns base o n m continuation
  refine ⟨_, ⟨traces, finalMemory, steps⟩, ?_⟩
  cases o with
  | none => rfl
  | some k => exact ⟨m.nextBlock, (argumentImage_field m k n).1, (argumentImage_field m k n).2⟩

/-- **Total correctness of a body that releases its argument, over `clightMemorySystem`.** Every execution
of `firstExport`'s Clight function in `RefCountRuntimeLayer.extend Runtime.Interface.empty`, from a
call on the C representation of `(o, n)` placed by its heap image in any memory
(`firstExportInputs`) with a call continuation, ends, and every outcome (returned value and final
memory) at which it ends has a value that represents `firstExport (o, n)` in the memory of the
call (`objectFieldOutputs`, pulled back along `Prod.fst`; the final memory is not read). The run
calls `lean_ctor_get`, `lean_inc` and `lean_dec_ref`, which
may call `lean_dec_ref_cold`; the proof is `totalCorrect_of_externalCallsClosed_memory` with
`firstExportClosed` and `callsFunctional`. -/
theorem firstExport_totalCorrect_callMemory :
    TotalCorrect
      (clightMemorySystem FirstExport.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty) FirstExport.lowered.function)
      ((firstExportInputs FirstExport.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty)).atCalls fun _ _ h => h)
      ((objectFieldOutputs FirstExport.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty)).comap Prod.fst)
      FirstExport.firstExport :=
  totalCorrect_of_externalCallsClosed_memory firstExportClosed (callsFunctional _)
    ⟨"t3_first_export", by simp [firstExportNames], by kernel_rfl⟩ (fun _ _ h => h)
    (fun _ _ _ h => h) (firstExport_returnsCorrectly _).memory

/-- **Total correctness of a body that releases its argument.** Every execution of `firstExport`'s Clight
function in `RefCountRuntimeLayer.extend Runtime.Interface.empty`, from a call on the C
representation of `(o, n)` placed by its heap image in any memory (`firstExportInputs`) with a
call continuation, ends, and every outcome at which it ends represents `firstExport (o, n)` in the
memory of the call (`objectFieldOutputs`): `firstExport_totalCorrect_callMemory` through
`clightSystem_projection`. -/
theorem firstExport_totalCorrect :
    TotalCorrect
      (clightSystem FirstExport.checked (RefCountRuntimeLayer.extend Runtime.Interface.empty)
        FirstExport.lowered.function)
      ((firstExportInputs FirstExport.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty)).atCalls fun _ _ h => h)
      (objectFieldOutputs FirstExport.checked
        (RefCountRuntimeLayer.extend Runtime.Interface.empty))
      FirstExport.firstExport :=
  (clightSystem_projection _ _ _).totalCorrect firstExport_totalCorrect_callMemory

#assert_axioms prefix CertiLeanTest.Source.ClaimExternal

end CertiLeanTest.Source.ClaimExternal
