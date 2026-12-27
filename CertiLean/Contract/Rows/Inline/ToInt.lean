/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.Calls
public meta import CertiLean.Contract.Rows.Inline.IntArith
public meta import CertiLean.Contract.Rows.ToIntRoute

public import CertiLean.Contract.Rows.Inline.IntArith
public import CertiLean.Contract.Rows.Inline.Step
public import CertiLean.Contract.Rows.ToIntRoute

/-!
# The conversions of signed words to integers

The claims of `lean_int8_to_int`, `lean_int16_to_int`, `lean_int32_to_int`,
`lean_int64_to_int_sint` and `lean_isize_to_int` for every word. Each stores its argument in a
local of the signed type and calls `lean_int64_to_int`, which boxes an integer of the `int` range
and calls `lean_big_int64_to_int` on the others. The contract of that function
(`Contract.IntArith.family`) is a premise of the two wide conversions only. The C functions and
their runs are those of the calls in compiled code (`NumberExternal.toIntFunction`).

`ISize.toInt` has the premise `System.Platform.numBits = 64` of the 64-bit targets: the sign bit of
an `ISize` is bit 63 there.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ToInt

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison (objectPointer)
open CertiLean.EmitC
open CertiLean.EmitC.IntArithClight (Signed clight1IntToIntFunction clight1LongToIntFunction)
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (signedInt)
open CertiLean.Tactic.Header.IntArithRun (lp64Identifiers)
open CertiLean.Tactic.Header.NumberExternal (conversion narrow_callReturn toIntFunction)

/-- The C code. The code of a narrow conversion does not define `lean_big_int64_to_int`, which no
small integer reaches. -/
def code (kind : Source.ScalarKind) : Code where
  symbol := (conversion kind).symbol
  function := toIntFunction kind
  callees := match conversion kind with
    | .narrow _ => IntArith.int64ToInt.take 2
    | _ => IntArith.int64ToInt
  contracts := match conversion kind with
    | .narrow _ => []
    | _ => Contract.IntArith.family.entries

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {memory : Memory.State}

/-- A narrow conversion on every word. -/
theorem narrow_returned (signed : Signed)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (members : ∀ definition ∈ IntArith.int64ToInt.take 2, definition ∈ program.input.definitions)
    (x : signed.Carrier) :
    Returned program runtime
      (clight1IntToIntFunction signed objectPointer lp64Identifiers NumberExternal.argument)
      [signed.width.value (signed.unsigned x)] memory
      (ReturnsInt ghost memory (signed.toInt x)) :=
  (narrow_callReturn signed
    ⟨nodup, members _ (.head _), by cases signed <;> (show _ ∉ [_, _]; decide +kernel)⟩
    ⟨nodup, members _ (.tail _ (.head _)), by decide +kernel⟩ x memory).returned

/-- A wide conversion on every word. -/
theorem wide_returned (widen : Bool)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (members : ∀ definition ∈ IntArith.int64ToInt, definition ∈ program.input.definitions)
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (framed : ghost.Framed)
    (ready : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.Satisfiable ghost later)
    (x : Int64) :
    Returned program runtime
      (clight1LongToIntFunction widen objectPointer lp64Identifiers NumberExternal.argument)
      [.long x.toUInt64] memory (ReturnsInt ghost memory x.toInt) :=
  (IntArithBig.longToInt_callReturn (headerIds := Program.GeneratedMainInlineHeader.identifiers)
    NatArithRun.lp64InitializationIds (by decide +kernel)
    ⟨nodup, members _ (.head _), by cases widen <;> (show _ ∉ [_, _]; decide +kernel)⟩
    ⟨nodup, members _ (.tail _ (.head _)), by decide +kernel⟩ rfl
    ⟨nodup, members _ (.tail _ (.tail _ (.head _))), by decide +kernel⟩ contracts framed x memory
    fun later preserved =>
      Contract.IntArith.family.admits_of_satisfiable (ready later preserved)).returned

/-- The call of the conversion of a kind on every word. -/
theorem returned (kind : Source.ScalarKind)
    (setting : Setting (code kind) program runtime ids ghost memory) (w : kind.Word) :
    Returned program runtime (code kind).function [Header.scalarValue kind w] memory
      (ReturnsInt ghost memory (signedInt kind w)) := by
  have nodup := setting.within.nodup
  cases kind
  · exact narrow_returned .int8 nodup (fun _ => setting.within.callee) w.toInt8
  · exact narrow_returned .int16 nodup (fun _ => setting.within.callee) w.toInt16
  · exact narrow_returned .int32 nodup (fun _ => setting.within.callee) w.toInt32
  · exact wide_returned false nodup (fun _ => setting.within.callee) setting.contracts
      setting.framed setting.ready w.toInt64
  · exact wide_returned true nodup (fun _ => setting.within.callee) setting.contracts
      setting.framed setting.ready w.toInt64

/-- **The conversion of a signed word to an integer implements every function `f` that returns the
integer of its argument.** -/
theorem refines {α : Type} [Word α] (f : α → Int)
    (number : ∀ a, f a = signedInt (Word.kind α) (Word.word a)) :
    Refines (Step.unary f) MpzTied (code (Word.kind α)) :=
  refines_unary (by constructor <;> cases Word.kind α <;> decide +kernel)
    (by cases Word.kind α <;> rfl)
    (show _ = [wordType (Word.kind α)] by cases Word.kind α <;> rfl) fun setting a x passed => by
    subst passed
    show Returned _ _ _ _ _ (ReturnsInt _ _ (f a))
    rw [number]
    exact returned _ setting _

/-- On the 64-bit targets an `ISize` is the integer of its 64-bit word. -/
theorem isize_toInt (numBits : System.Platform.numBits = 64) (a : ISize) :
    a.toInt = signedInt .usize a.toUSize.toUInt64 := by
  show a.toUSize.toBitVec.toInt = a.toUSize.toUInt64.toBitVec.toInt
  have same : a.toUSize.toUInt64.toBitVec.toNat = a.toUSize.toBitVec.toNat :=
    USize.toNat_toUInt64 _
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, same]
  generalize a.toUSize.toBitVec.toNat = n
  rw [numBits]

inline_rows f in [Int8.toInt, Int16.toInt, Int32.toInt, Int64.toInt] := refines f fun _ => rfl

inline_rows f in [ISize.toInt] :=
  fun numBits : System.Platform.numBits = 64 => refines f (isize_toInt numBits)

end CertiLean.Tactic.Header.Inline.ToInt
