/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.ObjectReads
public import CertiLean.Runtime.Header.IsSharedClight1
public import CertiLean.Runtime.Header.Release

/-!
# The functions of `lean.h` on reference counts that inline bodies call

A body that writes into an object first asks whether it is the only owner (`lean_is_exclusive`), and
it releases what it overwrites (`lean_dec`). The generated C defines both. This module has their
definitions at the names of the generated C (`countIdentifiers`, which `countIdentifiers_resolved`
checks), and what they do to the memory of the caller:

* `isExclusive_reads`: `lean_is_exclusive` returns whether the count `m_rc` is 1.
* `dec_reads`: `lean_dec` of a scalar object does nothing. The release of a heap object is not
  covered.
* `Retains.inc_updates`: `lean_inc` adds one to the count of a heap object, and does nothing on a
  scalar object. The model has it as a function of the runtime library with a contract
  (`RefCountRuntimeLayer`), and so do the bodies that call it.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header.NatArithRun (lp64InitializationIds)
open ObjectBody (object_same)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The names of the functions on reference counts in the generated C. -/
def countIdentifiers : DataRuntimeHeaderClight.Identifiers where
  release :=
    { projection := Program.GeneratedMainInlineHeader.identifiers.projection
      box := lp64InitializationIds
      isScalar := Program.GeneratedMainInlineHeader.identifiers.isScalar
      getRc := cName "lean_internal_get_rc"
      subRc := cName "lean_internal_sub_rc"
      subParameter := cName "sub"
      decRefCold := cName "lean_dec_ref_cold"
      decRef := cName "lean_dec_ref"
      dec := cName "lean_dec"
      release := cName "lean_ctor_release"
      objectsLocal := cName "objs"
      secondCallTemporary := Program.GeneratedMainInlineHeader.identifiers.secondCallTemporary }
  isSt := cName "lean_is_st"
  isExclusive := cName "lean_is_exclusive"

/-- They are the names that the frontend gives. -/
theorem countIdentifiers_resolved :
    DataRuntimeHeaderClight.identifiers LP64ClightContext.context
      Program.GeneratedMainInlineHeader.identifiers lp64InitializationIds = .ok countIdentifiers :=
  rfl

/-- The names of `lean_is_exclusive` and of the functions that it calls. -/
abbrev exclusiveNames : IsSharedHeaderClight.Identifiers :=
  DataRuntimeHeaderClight.exclusiveIdentifiers countIdentifiers

/-- `lean_is_exclusive`, `lean_is_st` and `lean_internal_get_rc`. -/
def isExclusive : List (Clight.Ident × Clight.GlobDef) :=
  DataRuntimeHeaderClight.exclusiveDefinitions exclusiveNames

/-- The body of `lean_dec`. -/
abbrev decBody : Clight.Function :=
  DataRuntimeHeaderClight.decFunction countIdentifiers.release

/-- `void lean_dec(lean_object * o) { if (!lean_is_scalar(o)) lean_dec_ref(o); }`. -/
def dec : Clight.Ident × Clight.GlobDef :=
  (countIdentifiers.release.dec, .function (.internal decBody))

/-- The field `m_rc` of `lean_object`. -/
def countField : Field where
  struct := exclusiveNames.objectComposite
  name := exclusiveNames.referenceCountField
  offset := 0

variable {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}

/-- **`lean_is_exclusive`** returns whether the count of the object is 1. -/
theorem isExclusive_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (defines : isExclusive ⊆ program.input.definitions)
    (offset : countField.At program.composites)
    {block : Block} (valid : memory.validBlock block) {count : UInt32}
    (load : memory.load .int32 block ((0 : Nat) : Int) = some (.int count)) :
    Reads program runtime memory (DataRuntimeHeaderClight.isExclusiveFunction exclusiveNames)
      [.pointer block Offset.zero] (Scalar.valueOfBool (count == 1)) := by
  have reads : Reads program runtime memory
      (DataRuntimeHeaderClight.exclusiveGetRcFunction exclusiveNames) [.pointer block Offset.zero]
      (.int count) :=
    .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
      .return (.field (.first object_same) offset (by decide +kernel) rfl valid load) fun _ => rfl
  have positive : Reads program runtime memory
      (DataRuntimeHeaderClight.isStFunction exclusiveNames) [.pointer block Offset.zero]
      (Scalar.valueOfBool (FixedWord.signedLess 0 count)) := by
    refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ => ?_
    rw [Clight1Execution.IsShared.isStFunction_body _ (by decide +kernel)]
    exact .sequence <| .call ⟨nodup, defines (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) reads <| .next <|
      .return (u := Scalar.valueOfBool (FixedWord.signedLess 0 count))
        (.binary (.temporary (ite_eq_left rfl)) (.int 0 _) fun _ => rfl)
        fun _ => by cases FixedWord.signedLess 0 count <;> rfl
  refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ => ?_
  rw [Clight1Execution.IsShared.isExclusiveFunction_body _ (by decide +kernel) (by decide +kernel)]
  refine .sequence <| .call ⟨nodup, defines (.tail _ (.head _)), by decide +kernel⟩
    (.cons (.first object_same) (fun _ => rfl) .nil) positive <| .next <|
    .ifThenElse (FixedWord.signedLess 0 count) (.temporary (ite_eq_left rfl))
      (fun _ => by cases FixedWord.signedLess 0 count <;> rfl) ?_
  cases sign : FixedWord.signedLess 0 count with
  | true =>
    exact .sequence <| .call ⟨nodup, defines (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) reads <| .next <|
      .return (u := Scalar.valueOfBool (count == 1))
        (.binary (.temporary (ite_eq_left rfl)) (.int 1 _) fun _ => rfl)
        fun _ => by cases count == 1 <;> rfl
  | false =>
    have other : (count == 1) = false := Bool.eq_false_iff.mpr fun same => by
      obtain rfl : count = 1 := by simpa using same
      exact absurd sign (by decide)
    rw [other]
    exact .return (.int 0 _) fun _ => rfl

/-! ## Increments -/

/-- What the bodies need of the block of an object: it exists, and its first byte may be compared
and read. -/
def Live (memory : Memory.State) (block : Block) : Prop :=
  memory.validBlock block ∧ memory.validPointer block 0 = true

/-- `lean_inc`, which the model takes from the runtime library. -/
def inc : Clight.Ident × Clight.GlobDef :=
  (cName "lean_inc", .function (.external
    (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc") [objectPointer] .void
      Clight.defaultCallingConvention))

/-- **`lean_inc` of the object `v` goes from `memory` to `after`**: the count of a heap object,
whose block is live, grows by one, and a scalar object changes nothing. -/
structure Retains (memory : Memory.State) (v : Value) (after : Memory.State) : Prop where
  /-- The effect on the count. -/
  increment : Contract.IncrementWord memory v after
  /-- The block of a heap object. -/
  live : ∀ block, v = .pointer block Offset.zero → Live memory block

namespace Retains

variable {v : Value} {after : Memory.State}

/-- The value is one of type `lean_object *`. -/
theorem casts (retains : Retains memory v after) (m : Memory.State) :
    (clightModel program runtime).cast v ObjectBody.object ObjectBody.object m = some v := by
  rcases retains.increment with ⟨w, rfl, -⟩ | ⟨block, rfl, -⟩ <;> rfl

/-- The value is defined. -/
theorem defined (retains : Retains memory v after) : v ≠ .undefined := by
  rcases retains.increment with ⟨w, rfl, -⟩ | ⟨block, rfl, -⟩ <;> exact nofun

/-- The value is true as a condition: a scalar object is not the word 0, and the first byte of the
block of a heap object may be compared. -/
theorem truth (retains : Retains memory v after) (later : Memory.State)
    (kept : memory.PreservesExistingBlocks later) :
    (clightModel program runtime).boolValue v ObjectBody.object later = some true := by
  rcases retains.increment with ⟨w, rfl, odd, -⟩ | ⟨block, rfl, -⟩
  · show some (!(FixedWord.equal w Word64.zero)) = some true
    have other : FixedWord.equal w Word64.zero = false := Bool.eq_false_iff.mpr fun same => by
      obtain rfl : w = 0 := UInt64.toBitVec_inj.mp (beq_iff_eq.mp same)
      exact absurd odd (by decide)
    rw [other]
    rfl
  · obtain ⟨valid, pointer⟩ := retains.live block rfl
    have readable : later.validPointer block 0 = true := by
      rw [← pointer]
      simp only [Memory.State.validPointer, Memory.State.hasPermission, Memory.State.permissionAt,
        (kept.agrees block valid).currentPermission]
    show (if (later.validPointer block 0 || later.validPointer block (0 - 1)) = true then some true
      else none) = some true
    rw [readable]
    rfl

/-- Both increment operations have the same heap effect. The unchecked one
requires a heap pointer. The checked one also accepts an immediate. -/
theorem updates (retains : Retains memory v after)
    (layer : RefCountRuntimeLayer.Includes runtime) (check : Bool)
    (pointer : check = false → ∃ b, v = .pointer b Offset.zero) :
    ExternalUpdates runtime memory
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
        (if check then "lean_inc" else "lean_inc_ref")) [v] after
      .undefined := by
  rcases retains.increment with ⟨w, rfl, odd, rfl⟩ | ⟨block, rfl, rc, count, writes⟩
  · cases check with
    | false => obtain ⟨_, eq⟩ := pointer rfl; cases eq
    | true => exact .of_keeps fun _ _ => ⟨_, layer.call (.taggedInc odd)⟩
  · let ext := RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
    have name : ext (if check then "lean_inc" else "lean_inc_ref") = ext "lean_inc" ∨
        ext (if check then "lean_inc" else "lean_inc_ref") = ext "lean_inc_ref" := by
      cases check <;> simp
    have valid := (retains.live block rfl).1
    have counted {later : Memory.State} (kept : memory.PreservesExistingBlocks later) :
        DecRef.CountAt later block Offset.zero rc :=
      ((kept.agrees block valid).load _ _).symm.trans count
    rcases writes with writes | ⟨same, rfl⟩
    · refine ⟨Memory.State.nextBlock_store writes, fun later kept => ?_⟩
      obtain ⟨final, stored, changed, others⟩ := kept.exists_store valid writes
      exact ⟨_, final, changed, others,
        layer.call (.heapInc name ⟨rc, counted kept, .inl stored⟩)⟩
    · exact .of_keeps fun _ kept =>
        ⟨_, layer.call (.heapInc name ⟨rc, counted kept, .inr ⟨same, rfl⟩⟩)⟩

/-- **`lean_inc`** adds one to the count of a heap object, and does nothing on a scalar object. -/
theorem inc_updates (retains : Retains memory v after)
    (layer : RefCountRuntimeLayer.Includes runtime) :
    ExternalUpdates runtime memory
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc") [v] after
      .undefined :=
  retains.updates layer true (by simp)

end Retains

/-- **`lean_dec`** of a scalar object does nothing. -/
theorem dec_reads (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (scalars : isScalar ∈ program.input.definitions)
    (layer : IsScalarRuntimeLayer.Includes runtime) {w : UInt64} (odd : w % 2 = 1) :
    Reads program runtime memory decBody [.long w] .undefined := by
  refine .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ => ?_
  rw [Clight1Execution.RefCount.decFunction_body _ (by decide +kernel)]
  exact .sequence <| .external ⟨nodup, scalars, by decide +kernel⟩
    (.cons (.first object_same) (fun _ => rfl) .nil)
    (fun _ _ => ⟨_, layer.call (.tagged odd)⟩) <| .next <|
    .ifThenElse false (.unary (.temporary (ite_eq_left rfl)) fun _ => rfl) (fun _ => rfl) <|
    .fallOff rfl

end CertiLean.Tactic.Header.Inline
