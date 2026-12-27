/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.IntOfNat
public import CertiLean.Contract.Nat.Arith
public import CertiLean.Runtime.Header.Inline.CallSite
public import CertiLean.Runtime.Header.NatAbs
public import CertiLean.Simulation.Concrete.Data.Release

/-!
# `lean_int_to_nat` on the concrete model

The Clight1 `lean_int_to_nat` of `Runtime/Header/NatAbs.lean` (lean.h:2204-2211), which
`lean_nat_abs` calls on both of its branches, in the concrete model `clightModel program runtime`,
where `runtime` includes the adapted `lean_is_scalar` (`IsScalarRuntimeLayer.Includes`):

* `Slice` is the program facts that the run needs: distinct definition names, the adapted
  `lean_is_scalar` at `ids.isScalar`, which is not the parameter `a`.
  `Slice.lp64` is the slice of every program with these facts at the LP64 identifiers
  (`lp64Identifiers`), and `slice_slicesProgram` a program that has it.
* `intToNat_tagged_callReturn`: on a tagged word the function returns its argument, from every
  caller frame, in a memory that preserves every block of the memory at the call.
* `intToNat_heap_callRun`: on a pointer at an even offset the function calls the external at
  `ids.big` (`ExternalTarget`) on its argument and returns what it returns, from every caller
  frame, for every outcome of the external that keeps the frontier from going down and changes no
  block that is fresh since the call.
* `Slow`, `family`: the contract of `lean_big_int_to_nat` (lean.h:2203), which
  `lean_int_to_nat` calls on an `Int` that is not a tagged word, as a `Contract.Family` of its
  own, apart from `Contract.NatArith.family`, so that only the claims of functions that call
  `lean_int_to_nat` assume it: on a value that is not a tagged word and that the ghost reads as an
  `Int` `i ≥ 0` (an MPZ object), the function consumes its argument (a `lean_obj_arg`,
  `Effect.consumed`: the `lean_dec` of the argument, `Releases`) and returns `i.toNat`, built in
  the memory that the release leaves (`Contract.NatArith.Returns`, `NatArith.Builds`). The contract
  is a premise (`ContractLayer.IncludesOf family.entries`), never an axiom. `domain_exists`:
  **non-vacuity**, the domain is inhabited at `MpzGhost.ofExtent`, which admits every call of it
  whose argument has a writable count (`Family.ofExtent_admits`).
* `intToNat_heap_callReturn`: **the heap branch under the contract of `lean_big_int_to_nat`**
  (`Slow.bigIntToNat`): on an MPZ object that the ghost reads as `i ≥ 0`, at every runtime that
  includes the contract of `family`, the function consumes the object and returns `i.toNat` built
  in the memory that the release leaves (`Effect.consumed`, `Contract.NatArith.Returns`), for every
  program with the slice and the external target. `bigTarget_slicesProgram`: `slicesProgram` has
  that target.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.NatAbsClight (Identifiers toNatFunction)
open CertiLean.Runtime.Header.Inline (ExternalTarget)

/-- The program facts of `lean_int_to_nat` in the checked program `program` at the identifiers
`ids`: distinct definition names, `ids.isScalar` the adapted external `lean_is_scalar`, and
`ids.isScalar` not the parameter `a`. -/
structure Slice (program : CheckedProgram) (ids : Identifiers) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (ids.isScalar, .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ∈
      program.input.definitions
  isScalar_not_mem : ids.isScalar ∉ [ids.toNatArgument]

/-- The identifiers of `lean_int_to_nat` and `lean_nat_abs` in `LP64ClightContext.context`
(`identifiersIn_lp64`). -/
def lp64Identifiers : Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  box := LP64ClightContext.sourceIdentifier "lean_box"
  inc := LP64ClightContext.sourceIdentifier "lean_inc"
  intLt := LP64ClightContext.sourceIdentifier "lean_int_lt"
  intNeg := LP64ClightContext.sourceIdentifier IntArithClight.negName
  toNat := LP64ClightContext.sourceIdentifier NatAbsClight.toNatName
  big := LP64ClightContext.sourceIdentifier NatAbsClight.bigName
  toNatArgument := LP64ClightContext.sourceIdentifier "a"
  argument := LP64ClightContext.sourceIdentifier "i"
  bigTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_big"
  isScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_is_scalar"
  negTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_neg"
  negatedTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_negated"
  keptTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_kept"
  zeroTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_zero"
  lessTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_less"

/-- `NatAbsClight.identifiersIn` succeeds at `LP64ClightContext.context` with
`lp64Identifiers`. -/
theorem identifiersIn_lp64 :
    NatAbsClight.identifiersIn LP64ClightContext.context = .ok lp64Identifiers :=
  rfl

/-- `NatAbsClight.definitionsIn` succeeds at `LP64ClightContext.context`: the external
`lean_big_int_to_nat`, then `lean_int_to_nat` and `lean_nat_abs` at `lp64Identifiers`. -/
theorem definitionsIn_lp64 :
    NatAbsClight.definitionsIn LP64ClightContext.context =
      .ok [(lp64Identifiers.big, .function (.external
          (NatAbsClight.bigExternal LP64ClightContext.context) [NatComparison.objectPointer]
          NatComparison.objectPointer Clight.defaultCallingConvention)),
        (lp64Identifiers.toNat, .function (.internal
          (toNatFunction NatComparison.objectPointer lp64Identifiers))),
        (LP64ClightContext.sourceIdentifier NatAbsClight.symbol, .function (.internal
          (NatAbsClight.function NatComparison.objectPointer lp64Identifiers)))] :=
  rfl

/-- `Slice` at `lp64Identifiers` for every checked program with distinct definition names that
defines the adapted `lean_is_scalar` at its LP64 identifier. -/
theorem Slice.lp64 {program : CheckedProgram}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember :
      (lp64Identifiers.isScalar,
          .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ∈
        program.input.definitions) :
    Slice program lp64Identifiers :=
  { namesNodup, isScalarMember
    isScalar_not_mem := by decide }

/-! ## The contract of `lean_big_int_to_nat` -/

/-- The runtime function that `lean_int_to_nat` (lean.h:2204-2211, which `lean_nat_abs` calls)
calls on an `Int` that is not a tagged word: `lean_big_int_to_nat` (lean.h:2203). -/
inductive Slow
  | bigIntToNat

/-- The runtime functions of `family`. -/
def Slow.all : List Slow := [.bigIntToNat]

/-- The extern Lean function whose `lean.h` function calls the runtime function: `Int.natAbs`
(`lean_nat_abs`, through `lean_int_to_nat`). -/
def Slow.source : Slow → Lean.Name
  | .bigIntToNat => ``Int.natAbs

/--
The contract of `lean_big_int_to_nat` as a `Contract.Family`: on a value `x` that is not a tagged
word and that the ghost reads as an `Int` `i ≥ 0` (an MPZ object: `lean_int_to_nat` returns a
tagged word itself), the function consumes `x` (`Effect.consumed`) and returns `i.toNat`: the
release of `x` (`Releases`), then the tagged word of `i.toNat` below `2 ^ 63` or a fresh MPZ
object (`Contract.NatArith.Returns`). Its contract is `family.entries`.
-/
def family : Family Slow Nat where
  all := Slow.all
  mem_all s := by cases s; simp [Slow.all]
  spec _ :=
    ⟨"lean_big_int_to_nat", [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  Domain _ ghost memory arguments n :=
    ∃ x i, arguments = [x] ∧ ¬ IsTaggedWord x ∧ ghost.intOf memory x = some i ∧ 0 ≤ i ∧
      n = i.toNat
  effect _ arguments :=
    match arguments with
    | [x] => .consumed x
    | _ => .built
  Returns := NatArith.Returns
  domain_unique := by
    intro _ _ _ _ _ _ domain domain'
    obtain ⟨x, i, rfl, -, hx, -, rfl⟩ := domain
    obtain ⟨x', i', same, -, hx', -, rfl⟩ := domain'
    cases same
    rw [Option.some.inj (hx.symm.trans hx')]
  result_eq := NatArith.Returns.result_eq
  returns_exists := by
    intro ghost _ memory _ n satisfiable domain ready
    obtain ⟨x, i, rfl, -⟩ := domain
    exact satisfiable.outcome_exists ready (NatArith.builds_exists · n)
      (Outcome := (NatArith.Returns ghost memory · n)) id (fun retained => by cases retained)
      fun releases builds => ⟨_, releases, builds⟩

/-- **The domain is inhabited.** The block of `MpzGhost.ofExtent_allocate`, read at
`MpzGhost.ofExtent` as the `Int` `2 ^ 63`, is a call of the domain. -/
theorem domain_exists (s : Slow) :
    ∃ memory arguments n, family.Domain s MpzGhost.ofExtent memory arguments n := by
  let memory := (Memory.empty.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1
  have big : MpzGhost.ofExtent.intOf memory (.pointer Memory.empty.nextBlock Offset.zero) =
      some ((2 ^ 63 : Nat) : Int) := by
    simp only [MpzGhost.intOf, ite_true, memory, MpzGhost.ofExtent_allocate]
    exact ite_eq_right (by decide)
  exact ⟨memory, [.pointer Memory.empty.nextBlock Offset.zero], _, _, _, rfl, id, big, by decide,
    rfl⟩

-- The row of the family: `lean_nat_abs`, the `lean.h` function of `Int.natAbs`, calls its
-- runtime function through `lean_int_to_nat`.
attribute [contract_family_of domain_exists called_by Slow.all Slow.source] family

/-- A checked program with the slice at `lp64Identifiers`: the adapted `lean_is_scalar`, the
external of the contract of `lean_big_int_to_nat` and the Clight1 `lean_int_to_nat`, at their LP64
identifiers, and no composite type. -/
def slicesProgram : CheckedProgram where
  input :=
    { compositeTypes := []
      definitions :=
        [(lp64Identifiers.isScalar,
            .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)),
          (lp64Identifiers.big, .function (NatAbsClight.bigFundef NatComparison.objectPointer
            (family.entry .bigIntToNat).external)),
          (lp64Identifiers.toNat, .function (.internal
            (toNatFunction NatComparison.objectPointer lp64Identifiers)))]
      publicNames := [lp64Identifiers.toNat]
      main := lp64Identifiers.toNat }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- `slicesProgram` has the slice at `lp64Identifiers`. -/
theorem slice_slicesProgram : Slice slicesProgram lp64Identifiers :=
  Slice.lp64 (by decide +kernel) (.head _)

/-- `slicesProgram` defines the external of the contract of `lean_big_int_to_nat` at the LP64
identifier of `lean_big_int_to_nat`, which is not the parameter `a` of `lean_int_to_nat`. -/
theorem bigTarget_slicesProgram :
    ExternalTarget slicesProgram (toNatFunction NatComparison.objectPointer lp64Identifiers)
      lp64Identifiers.big (family.entry .bigIntToNat).external
      [NatComparison.objectPointer] NatComparison.objectPointer Clight.defaultCallingConvention :=
  ⟨slice_slicesProgram.namesNodup, .tail _ (.head _), by decide⟩

section Concrete

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

/--
The scalar branch: the call of the Clight1 `lean_int_to_nat` in the concrete model under the
slice, on an odd word `word` (a tagged `Int`), at a runtime that includes the adapted
`lean_is_scalar`: from `memory`, the call from every caller frame runs back to the caller, which
executes `skip` with `word` in the temporary, in a memory that preserves every block of `memory`.
The traces do not depend on the caller frame.
-/
theorem intToNat_tagged_callReturn (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {word : UInt64} (odd : word % 2 = 1) (memory : Memory.State) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (toNatFunction NatComparison.objectPointer ids)) [.long word]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target (.long word)) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (toNatFunction NatComparison.objectPointer ids) [.long word] memory
      (by simp [toNatFunction])
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals (entry.localAbsent slice.isScalar_not_mem)
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocals program runtime entry
  exact ⟨finalMemory, preservation, NatAbsClight.clight1_intToNat_scalar_steps entry
    (fun _ => read.evaluation) rfl rfl isScalarFunction.evaluation isScalarFunction.findFunction
    (isScalar.call (.tagged odd)) rfl freeLocals⟩

/--
The heap branch for every outcome of the external: the call of the Clight1 `lean_int_to_nat` in
the concrete model under the slice, on a pointer at an even offset, at a runtime that includes the
adapted `lean_is_scalar`, where `ids.big` names the external `external` (`bigTarget`). Let the
external, from every memory `later` that preserves the blocks of `memory`, return `result` on the
argument, leaving `callMemory` with the frontier not lower, no block changed that is valid in
`later` and not in `memory`, `result` fixed by the cast from `lean_object *` and `outcome`. Then
the entry reaches `bodyMemory`, which preserves the blocks of `memory`, from which the external
returns `result` in `callMemory` with `outcome`, and the call from every caller frame runs back to
the caller, which executes `skip` with `result` in the temporary, in a final memory that agrees
with `callMemory` on every block valid in `memory` and at the frontier block of `bodyMemory`, and
has the frontier of `callMemory`. The traces do not depend on the caller frame.
-/
theorem intToNat_heap_callRun (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {external : Clight.ExternalFunction}
    (bigTarget : ExternalTarget program (toNatFunction NatComparison.objectPointer ids) ids.big
      external [NatComparison.objectPointer] NatComparison.objectPointer
      Clight.defaultCallingConvention)
    {block : Block} {offset : Offset} (even : offset % 2 = 0) (memory : Memory.State)
    (outcome : Memory.State → Value → Memory.State → Prop)
    (call : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ∃ result callMemory,
        runtime.externalCall external [.pointer block offset] later runtime.emptyTrace result
            callMemory ∧
          later.nextBlock.toNat ≤ callMemory.nextBlock.toNat ∧
          (∀ other, ¬ memory.validBlock other → later.validBlock other →
            later.AgreesAt callMemory other) ∧
          (clightModel program runtime).cast result NatComparison.objectPointer
            NatComparison.objectPointer callMemory = some result ∧
          outcome later result callMemory) :
    ∃ bodyMemory result callMemory finalMemory,
      memory.PreservesExistingBlocks bodyMemory ∧ outcome bodyMemory result callMemory ∧
      (∀ other, memory.validBlock other → callMemory.AgreesAt finalMemory other) ∧
      finalMemory.nextBlock = callMemory.nextBlock ∧
      callMemory.AgreesAt finalMemory bodyMemory.nextBlock ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (toNatFunction NatComparison.objectPointer ids))
            [.pointer block offset]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target result) finalMemory) := by
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime
      (toNatFunction NatComparison.objectPointer ids) [.pointer block offset] memory
      (by simp [toNatFunction])
      (fun _ member => by
        rw [List.mem_singleton.1 member]
        exact .pointer _ _)
      rfl
  have bodyPreservation : memory.PreservesExistingBlocks bodyMemory :=
    Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨result, callMemory, externalCall, callFrontier, callAgrees, returnCast, holds⟩ :=
    call bodyMemory bodyPreservation
  obtain ⟨read⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  let isScalarFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember slice.namesNodup
      slice.isScalarMember locals (entry.localAbsent slice.isScalar_not_mem)
  let bigFunction :=
    (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember
      bigTarget.namesNodup bigTarget.member locals (entry.localAbsent bigTarget.absent)
  have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
  have localFresh : ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
      ¬ memory.validBlock localBlock := by
    intro identifier localBlock type lookup
    exact Memory.functionEntry_blocksOfLocalsFresh program runtime entry (localBlock, 0, _)
      (List.mem_map.mpr ⟨(identifier, (localBlock, type)),
        (locals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
  obtain ⟨finalMemory, freeLocals⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := runtime)
      (invariant.ofAgreesAt_of_le callFrontier fun lookup =>
        callAgrees _ (localFresh lookup) (invariant.blockValid lookup))
      (Memory.functionEntry_localBlocksInjective program runtime entry)
  have notFreed : ∀ range ∈ (clightModel program runtime).blocksOfLocals locals,
      bodyMemory.nextBlock ≠ range.1 := by
    intro range member same
    obtain ⟨_, _, lookup⟩ := Runtime.localBlock_of_mem_blocksOfLocals member
    exact bodyMemory.validBlock_ne_nextBlock _ (invariant.blockValid lookup) same.symm
  refine ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, holds,
    fun _ valid => callMemory.freeList_agreesAt_of_blocks_ne
      (fun range member same => Memory.functionEntry_blocksOfLocalsFresh program runtime entry
        range member (same ▸ valid)) freeLocals,
    Memory.State.nextBlock_freeList freeLocals,
    callMemory.freeList_agreesAt_of_blocks_ne notFreed freeLocals, ?_⟩
  exact NatAbsClight.clight1_intToNat_heap_steps entry (fun _ => read.evaluation) rfl rfl
    isScalarFunction.evaluation isScalarFunction.findFunction
    (isScalar.call (.heap (memory := bodyMemory) (block := block) even)) rfl rfl
    bigFunction.evaluation bigFunction.findFunction externalCall returnCast freeLocals

/--
**The heap branch under the contract of `lean_big_int_to_nat`.** In every program with the slice
whose `ids.big` names the external of the contract of `Slow.bigIntToNat`
(`ExternalTarget`), at every runtime that includes the adapted `lean_is_scalar` and the contracts
of `family` at `ghost`, the call of the Clight1 `lean_int_to_nat` on the object
at `block`, valid in `memory`, when every memory that preserves the blocks of `memory` admits the
contracts, reads the object as the integer `i ≥ 0` and has its count writable
(`Contract.CountReady`): the entry reaches `bodyMemory`, which preserves the blocks of `memory`;
the external consumes the object and returns `i.toNat` (`Effect.consumed`: the release of the
object, then the tagged word or a fresh MPZ object, `Contract.NatArith.Returns`) in `callMemory`;
and the call from every caller frame runs back to the caller with the result in a final memory
that agrees with `callMemory` on every block valid in `memory` and at the frontier block of
`bodyMemory` (where a fresh MPZ object is), and has the frontier of `callMemory`.
-/
theorem intToNat_heap_callReturn (slice : Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (bigTarget : ExternalTarget program (toNatFunction NatComparison.objectPointer ids) ids.big
      (family.entry .bigIntToNat).external [NatComparison.objectPointer]
      NatComparison.objectPointer Clight.defaultCallingConvention)
    {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf family.entries runtime ghost)
    {block : Block} {i : Int} (nonnegative : 0 ≤ i) (memory : Memory.State)
    (valid : memory.validBlock block)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      family.Admits ghost later ∧
        ghost.intOf later (.pointer block Offset.zero) = some i ∧
        Contract.CountReady later (.pointer block Offset.zero)) :
    ∃ bodyMemory result callMemory finalMemory,
      memory.PreservesExistingBlocks bodyMemory ∧
      Contract.NatArith.Returns ghost bodyMemory (.consumed (.pointer block Offset.zero)) i.toNat
        result callMemory ∧
      (∀ other, memory.validBlock other → callMemory.AgreesAt finalMemory other) ∧
      finalMemory.nextBlock = callMemory.nextBlock ∧
      callMemory.AgreesAt finalMemory bodyMemory.nextBlock ∧
      ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (toNatFunction NatComparison.objectPointer ids))
            [.pointer block Offset.zero]
            (.call (some target) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set target result) finalMemory) :=
  intToNat_heap_callRun slice isScalar bigTarget (block := block) (offset := Offset.zero) rfl memory
    (fun later result callMemory => Contract.NatArith.Returns ghost later
      (.consumed (.pointer block Offset.zero)) i.toNat result callMemory)
    fun later preservation => by
      obtain ⟨admits, readX, ready⟩ := reads later preservation
      obtain ⟨result, callMemory, external, returns⟩ :=
        family.call_returns contracts admits (s := .bigIntToNat)
          (arguments := [.pointer block Offset.zero]) (k := i.toNat)
          ⟨_, i, rfl, id, readX, nonnegative, rfl⟩ ready
      obtain ⟨middle, releases, builds⟩ := returns
      have frontier := releases.nextBlock_eq
      have kept := builds.preservesExistingBlocks
      refine ⟨result, callMemory, external, ?_, fun other stale current => ?_, ?_,
        ⟨middle, releases, builds⟩⟩
      · rw [← frontier]
        exact kept.frontierMonotone
      · have current' : middle.validBlock other := by
          unfold Memory.State.validBlock at current ⊢
          rw [frontier]
          exact current
        exact (releases.agreesAt (other := other) fun same => stale (same ▸ valid)).trans
          (kept.agrees other current')
      · rcases builds with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl

end Concrete

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatAbs
