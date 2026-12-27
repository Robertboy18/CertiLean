/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.ClosureBlock
public import CertiLean.Runtime.Header.Basic

/-!
# The exclusive saturating case of `lean_apply_n`

`lean_apply_n(f, a_1, …, a_n)` (`1 ≤ n ≤ closureMaxArgs`) of the Lean 4.37 runtime
(`src/runtime/apply.cpp`, in `libleanrt.a`, generated for every `n` from one template) on a
closure `f` with `m_arity = k + n` and `m_num_fixed = k` (the saturating case) has two calling
conventions, separated by `LEAN_CLOSURE_MAX_ARGS = 16` (`lean.h:48`;
`RuntimeHeaderClight.closureMaxArgs` of `Runtime/Header/Basic.lean`, written `closureMaxArgs`
below, the number of fixed-arity `lean_apply_N` entry points of the header; the limit
`Lean.closureMaxArgs` of the code generator, above which a boxed function takes
`lean_object** _args`, `EmitC.lean:951`, is the same number, read from the runtime by an opaque
function):

* `k + n ≤ 16`: it calls `m_fun(m_objs[0], …, m_objs[k - 1], a_1, …, a_n)` and returns its
  result. If `f` is exclusive (`m_rc = 1`), it reads `m_fun` and the fixed arguments, frees the
  closure block with `lean_free_object(f)` and then makes the call, passing the ownership of the
  fixed arguments to the callee. If `f` is shared, it increments every fixed argument, reads them
  and `m_fun`, runs `lean_dec_ref(f)` and then makes the call.
* `k + n > 16`: it copies `a_1, …, a_n` and the fixed arguments into an array on its stack,
  incrementing each heap fixed argument if `f` is shared, frees the closure block (exclusive) or
  runs `lean_dec_ref(f)` (shared), and then calls `m_fun` with the address of that array. This
  module does not specify that case.

This is the order of Lean 4.37 in every `lean_apply_n`, `n ≤ 16`. Lean 4.35 released the closure
after the callee returned.

The callee is a function of the Clight program, and a CompCert external call cannot call back
into the program, so this behaviour is not an external-call rule of a runtime layer. This module
states the two memory-level halves of the exclusive direct case (`k + n ≤ closureMaxArgs`) and
derives both from `ClosureBlockRelation`, at every `n`:

* `closureArgumentLoads`: the loads of `m_objs[index]`, …, `m_objs[index + count - 1]`;
* `ClosureTagRead`: the header of a block has the closure tag, so the block is not one of another
  kind;
* `ApplyExclusiveCall`: the callee and its arguments in the exclusive saturating case of arity
  at most `closureMaxArgs`, for the nonempty applied arguments `applied` (`n = applied.length`,
  `1 ≤ n`, as `EmitC` emits `lean_apply_n` only on a nonempty argument list);
* `ApplyOneExclusiveRelease`: the free of the closure block after these loads and before the call,
  CompCert's `free` (`Memory.State.mallocFree`, `extcall_free_sem`): it reads the size word at byte
  `-8` and frees the block from byte `-8`;
* `ClosureBlockRelation.exists_closureArgumentLoads`: the loads of a related block return targets
  that represent the fixed arguments;
* `ClosureBlockRelation.exists_applyExclusiveCall`: a related block of arity
  `fixedArgs.length + applied.length ≤ closureMaxArgs` with the closure tag, count 1 and nonempty
  `applied` has this call, with callee `code function` and arguments that represent `fixedArgs`
  followed by `applied`;
* `ClosureBlockRelation.exists_applyOneExclusiveRelease`: the free succeeds in every memory that
  agrees on the block with a memory in which the block is related;
* `ApplyOneExclusiveRelease.agreesAt_of_ne`, `ApplyOneExclusiveRelease.nextBlock_eq`: every other
  block and the frontier are unchanged by the free.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- The loads of `m_objs[index]`, …, `m_objs[index + count - 1]` of the closure block `block`. -/
def closureArgumentLoads (memory : Memory.State) (block : Block) : Nat → Nat → Option (List Value)
  | _, 0 => some []
  | index, count + 1 =>
      (memory.load .int64 block (closureArgumentOffset index)).bind fun value =>
        (closureArgumentLoads memory block (index + 1) count).map (value :: ·)

/-- The header of the block `block` of `memory` has the tag of a closure: the 32-bit word at byte 4
carries `LeanClosure` in its bits 24 to 31, which is what `lean_is_closure` reads. -/
def ClosureTagRead (memory : Memory.State) (block : Block) : Prop :=
  ∃ carrier, memory.load .int32 block 4 = some (.int carrier) ∧
    Memory.extractBitfield .i32 .unsigned 24 8 carrier = UInt32.ofNat closureTag

/-- The closure tag of `block` is in every memory with the same header word at byte 4. -/
theorem ClosureTagRead.of_load_eq {memory later : Memory.State} {block : Block}
    (tagged : ClosureTagRead memory block)
    (same : later.load .int32 block 4 = memory.load .int32 block 4) :
    ClosureTagRead later block :=
  tagged.imp fun _ read => ⟨same.trans read.1, read.2⟩

/--
`ApplyExclusiveCall memory closure applied callee arguments fixedCount`: the exclusive saturating
case of `lean_apply_n(closure, applied…)` at `n = applied.length` with the direct calling
convention, up to the call of `m_fun`. `applied` is nonempty (`EmitC` emits `lean_apply_n` only
for `n ≥ 1`), and the arity `fixedCount + applied.length` is at most
`closureMaxArgs` (above it `lean_apply_n` passes an argument array instead, a case this relation
excludes); `closure` points to the start of a block with `m_rc = 1`, the closure tag
(`ClosureTagRead`: `lean_apply_n` takes a closure, and the free below is that of a closure block),
`m_arity = fixedCount + applied.length` and `m_num_fixed = fixedCount`; `callee` is `m_fun`; and
`arguments` are `m_objs[0..fixedCount)` followed by `applied`. In this case Lean 4.37's
`lean_apply_n` frees the closure block after these loads (`ApplyOneExclusiveRelease`), then calls
`callee` on `arguments` and returns what the callee returned. `lean_apply_1(closure, a)` is the case
`applied = [a]`.
-/
def ApplyExclusiveCall (memory : Memory.State) (closure : Value) (applied : List Value)
    (callee : Value) (arguments : List Value) (fixedCount : Nat) : Prop :=
  (0 < applied.length ∧
      fixedCount + applied.length ≤ CertiLean.EmitC.RuntimeHeaderClight.closureMaxArgs) ∧
    ∃ block fixed,
      closure = .pointer block Offset.zero ∧
        memory.load .int32 block 0 = some (.int 1) ∧
        ClosureTagRead memory block ∧
        memory.load .int16Unsigned block 16 =
          some (halfwordValue (fixedCount + applied.length)) ∧
        memory.load .int16Unsigned block 18 = some (halfwordValue fixedCount) ∧
        memory.load .int64 block 8 = some callee ∧
        closureArgumentLoads memory block 0 fixedCount = some fixed ∧
        arguments = fixed ++ applied

/--
`ApplyOneExclusiveRelease closure memory callMemory`: in the exclusive saturating case of
`lean_apply_n` (every `n`), after the loads of `ApplyExclusiveCall`, `lean_free_object(closure)`
frees the closure block of `memory` with CompCert's `free` (`Memory.State.mallocFree`,
`extcall_free_sem`), giving `callMemory`, in which the callee runs.
-/
def ApplyOneExclusiveRelease (closure : Value) (memory callMemory : Memory.State) : Prop :=
  ∃ block, closure = .pointer block Offset.zero ∧ memory.mallocFree block = some callMemory

namespace ClosureBlockRelation

variable {sourceNext : SourceAddress} {targetNext : Block}
  {embedding : BlockEmbedding sourceNext targetNext} {code : Name → Value}
  {header : CertiLean.Runtime.Header} {function : Name} {arity : Nat}
  {fixedArgs : List SourceValue} {memory : Memory.State} {block : Block}

/--
The loads of `m_objs[index]`, …, `m_objs[index + count - 1]` of a related closure block, within
its fixed arguments, return targets that represent `fixedArgs[index]`, …,
`fixedArgs[index + count - 1]`.
-/
theorem exists_closureArgumentLoads
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block) :
    ∀ (count index : Nat), index + count ≤ fixedArgs.length →
      ∃ targets, closureArgumentLoads memory block index count = some targets ∧
        targets.length = count ∧
        ∀ (position : Nat) sourceValue targetValue,
          fixedArgs[index + position]? = some sourceValue →
            targets[position]? = some targetValue →
              EmbeddedValueRelation embedding sourceValue targetValue := by
  intro count
  induction count with
  | zero =>
      intro index _
      exact ⟨[], rfl, rfl, by simp⟩
  | succ count ih =>
      intro index fits
      have indexFits : index < fixedArgs.length := by omega
      have field : fixedArgs[index]? = some (fixedArgs[index]'indexFits) :=
        List.getElem?_eq_getElem indexFits
      obtain ⟨target, represented, read⟩ := relation.fixedArgumentRead index _ field
      obtain ⟨targets, loads, length, related⟩ := ih (index + 1) (by omega)
      refine ⟨target :: targets, by simp [closureArgumentLoads, read, loads], by simp [length],
        ?_⟩
      intro position sourceValue targetValue sourceLookup targetLookup
      cases position with
      | zero =>
          simp only [Nat.add_zero] at sourceLookup
          simp only [List.getElem?_cons_zero, Option.some.injEq] at targetLookup
          rw [field, Option.some.injEq] at sourceLookup
          subst sourceLookup targetLookup
          exact represented
      | succ position =>
          simp only [List.getElem?_cons_succ] at targetLookup
          exact related position sourceValue targetValue
            (by rw [show index + 1 + position = index + (position + 1) by omega]
                exact sourceLookup)
            targetLookup

/-- The block of a related closure object whose header has the closure tag has this tag. -/
theorem closureTagRead
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.closure.encode) :
    ClosureTagRead memory block :=
  have ⟨_, read⟩ := relation.headerWordRead
  ⟨_, read, by
    rw [extractBitfield_setHeaderTagOther _ _ _ (by rw [tag]; decide), tag]
    rfl⟩

/--
`lean_apply_n(p, applied…)` at `n = applied.length ≥ 1` on the block `p` of a related closure with
the closure tag, of arity `fixedArgs.length + applied.length ≤ closureMaxArgs`, whose count is the
single-threaded count 1, reaches the exclusive saturating call with the direct calling convention:
the callee is
`code function` and the arguments are targets that represent `fixedArgs` followed by `applied`.
-/
theorem exists_applyExclusiveCall (applied : List Value)
    (relation :
      ClosureBlockRelation embedding code header function (fixedArgs.length + applied.length)
        fixedArgs memory block)
    (exclusive : header.references = .singleThreaded 1)
    (tag : header.tag = CertiLean.Runtime.SpecialTag.closure.encode)
    (nonempty : 0 < applied.length)
    (direct :
      fixedArgs.length + applied.length ≤ CertiLean.EmitC.RuntimeHeaderClight.closureMaxArgs) :
    ∃ targets,
      ApplyExclusiveCall memory (.pointer block Offset.zero) applied (code function)
          (targets ++ applied) fixedArgs.length ∧
        targets.length = fixedArgs.length ∧
        ∀ (index : Nat) sourceValue targetValue,
          fixedArgs[index]? = some sourceValue →
            targets[index]? = some targetValue →
              EmbeddedValueRelation embedding sourceValue targetValue := by
  obtain ⟨targets, loads, length, related⟩ :=
    relation.exists_closureArgumentLoads fixedArgs.length 0 (by omega)
  obtain ⟨rc, rcRead, encodes⟩ := relation.rcRead
  rw [exclusive] at encodes
  have rcOne : rc = 1 := Int32.toInt_inj.mp (by rw [encodes.2]; rfl)
  subst rcOne
  refine ⟨targets,
    ⟨⟨nonempty, direct⟩, block, targets, rfl, rcRead, relation.closureTagRead tag,
      relation.arityRead, relation.fixedCountRead, relation.functionRead, loads, rfl⟩, length, ?_⟩
  intro index sourceValue targetValue sourceLookup targetLookup
  exact related index sourceValue targetValue (by simpa using sourceLookup) targetLookup

/--
If the block of a counted closure is related in `memory` and a later memory `returnMemory` agrees
with `memory` on that block (the callee of `lean_apply_n` did not touch it), and the block has fewer
than `2 ^ 64` bytes (CompCert's `malloc` takes a 64-bit size), the free of the exclusive saturating
case succeeds in `returnMemory` and removes the permissions of the block on
`[-8, closureAllocationBytes fixedArgs.length)` (`Memory.State.mallocFree_eq_clearRange`).
-/
theorem exists_applyOneExclusiveRelease
    (relation : ClosureBlockRelation embedding code header function arity fixedArgs memory block)
    (counted : header.references ≠ .uncounted)
    (fits : closureAllocationBytes fixedArgs.length < 2 ^ 64)
    {returnMemory : Memory.State} (agreement : memory.AgreesAt returnMemory block) :
    ∃ exitMemory,
      ApplyOneExclusiveRelease (.pointer block Offset.zero) returnMemory exitMemory :=
  ⟨_, block, rfl,
    Memory.State.mallocFree_eq_clearRange
      ((agreement.load .int64 (-8)).symm.trans (relation.sizeWord counted))
      (by simp only [closureAllocationBytes, closureArgumentOffset, Int.ofNat_eq_natCast]; omega)
      fits
      ((agreement.rangePermission .current (-8) _ .freeable).symm.trans
        (relation.freeable counted))⟩

end ClosureBlockRelation

namespace ApplyOneExclusiveRelease

variable {returnMemory exitMemory : Memory.State} {block : Block}

/-- The free of the exclusive saturating case leaves every other block unchanged. -/
theorem agreesAt_of_ne
    (release : ApplyOneExclusiveRelease (.pointer block Offset.zero) returnMemory exitMemory)
    {other : Block} (different : other ≠ block) :
    returnMemory.AgreesAt exitMemory other := by
  obtain ⟨closureBlock, closure_eq, freed⟩ := release
  cases closure_eq
  exact Memory.State.mallocFree_agreesAt_of_ne different freed

/-- The free of the exclusive saturating case does not change the allocation frontier. -/
theorem nextBlock_eq
    {closure : Value}
    (release : ApplyOneExclusiveRelease closure returnMemory exitMemory) :
    exitMemory.nextBlock = returnMemory.nextBlock := by
  obtain ⟨closureBlock, -, freed⟩ := release
  exact Memory.State.nextBlock_mallocFree freed

end ApplyOneExclusiveRelease

end CertiLean.CompCert.V318.Concrete.Runtime
