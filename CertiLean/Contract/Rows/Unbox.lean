/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Concrete
public import CertiLean.Simulation.Concrete.Main.Inline

/-!
# `lean_unbox` computes its argument shifted right by one

`lean_unbox` (`lean.h`: `static inline size_t lean_unbox(b_lean_obj_arg o)`, body
`return (size_t)(o) >> 1;`)
has the Clight1 form `GeneratedMain.Clight1Header.unboxFunction ids`. `computes_unbox` states
that, run by the concrete model `Concrete.clightModel program runtime` on a word `.long w`, it
returns `.long (w >>> 1)`, for every word `w`, every identifiers `ids` (the generated-main
header's are `Laws.GeneratedMain.Clight1Execution.ids`) and every runtime interface. At the tagged
word `taggedWord payload` of a payload below `2 ^ 63` (the scalar object of `payload`,
`Concrete.Runtime.ValueRelation.tagged`) the result is `UInt64.ofNat payload`, the word of
`Represented.ObjectTag.unboxTagged`; so on the result `taggedWord n.toNat` of
`Bool.computes_box` at a word `n` below `2 ^ 63` it returns `n`.

The proof runs the body as `Represented.ObjectTag.unboxTagged` does at a tagged word and the
generated-main identifiers (`ObjectTag.unboxWithCleanup`), with the shift of an arbitrary word and
the by-value readback of an object-pointer parameter at every identifiers, and reads the execution
as the steps of one value return (`UnboxExecution.toUnaryReturn`), as `Bool.computes_box` does for
`lean_box`.

`lean_unbox` has no header row: the generated C calls it for the instruction `unbox` at the types
without a dedicated helper (`EmitC.Correspondence.SupportedType.unboxOperation`), not for a Lean
function. The contract route keeps `lean_unbox` an external whose contract `Contract.unboxEntry`
names the same result `w >>> 1` (with an unchanged memory); `computes_unbox` is about the inline
body of the header and does not discharge that contract.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Unbox

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws.GeneratedMain
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_unbox` returns its argument shifted right by one.** The Clight1 body of `lean_unbox`
(`lean.h`: `return (size_t)(o) >> 1;`, `Clight1Header.unboxFunction ids`), run by the concrete
model on the word `w`, returns `w >>> 1`, for every `w`, every identifiers `ids` and every runtime
interface. At `taggedWord payload` with `payload < 2 ^ 63` this is `UInt64.ofNat payload`. It is
not a header row: no Lean function has the C function `lean_unbox`. -/
theorem computes_unbox (ids : InlineHeaderClight.Identifiers) (w : UInt64) :
    Computes program runtime (Clight1Header.unboxFunction ids) [.long w] (.long (w >>> 1)) := by
  intro initialMemory
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    Clight1Execution.Entry.unary_nonempty program runtime (Clight1Header.unboxFunction ids) _ _
      (.long w) initialMemory rfl rfl (.pointer _ _)
  have shift :
      (clightModel program runtime).binary .shiftRight (.long w)
          LeanObjectTagClight.uint64Type
          ((clightModel program runtime).intValue (UInt32.ofNat 1))
          LeanObjectTagClight.signedIntType bodyMemory =
        some (.long (w >>> 1)) := by
    simp [clightModel, Scalar.binary, Scalar.shift,
      FixedWord.shiftRight, FixedWord.unsigned, FixedWidth.unsigned, FixedWidth.shiftRight?,
      FixedWidth.unsignedShiftRight,
      LeanObjectTagClight.uint64Type, LeanObjectTagClight.signedIntType,
      classifyShift, typeConversion, removeAttributes, changeAttributes]
    apply UInt64.toNat.inj
    simp only [Word64.ofBits, UInt64.toNat_ofBitVec, BitVec.toNat_ushiftRight,
      UInt64.toNat_toBitVec, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rfl
  obtain ⟨finalMemory, ⟨execution⟩, preservation⟩ :=
    Clight1Execution.ObjectTag.unboxWithCleanup program runtime locals temps entry
      (Clight1Execution.Parameters.singleton entry rfl
        ((Laws.byValueAssignment program runtime).byValueReadback (.pointer _ _) fun _ => rfl))
      rfl shift rfl
  refine ⟨finalMemory, preservation, fun continuation => ?_⟩
  let unary := execution.toUnaryReturn
  exact ⟨_, ClightSemantics.Steps.internal_function _ _ _ _ _ _ _ _ _ unary.entry (by
    rw [Clight1Execution.ObjectTag.unboxFunction_body]
    exact .cons (.returnSome unary.evaluation unary.returnCast unary.freeLocals) (.refl _))⟩

end CertiLean.Tactic.Header.Unbox
