/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Run

/-!
# Tests for `f.certified.total` on an `Option UInt32` argument

`certilean` states `f.certified.total`, Lean source → C correctness, for a function of one
`Option UInt32` argument with a scalar result that the object-tag route certifies with
`f.certified.returns` (`Tactic.Certify.objectTotalTheorem?`): over
`IsScalarRuntimeLayer.extend base` for every base runtime interface `base` without a transition
of `lean_is_scalar`, every execution of a call of its Clight function on the C representation of
`o` (`lean_box(0)` for `none`, a fresh constructor block with the field `lean_box(n)` for
`some n`) ends, and returns the Clight value of the scalar of `f o`.

* `present` (`1` or `0`, the shape of `EndToEnd.IsSome.isSome'`) and `hasWord` (a `Bool`) only
  examine the tag of the object (fragment `objectTag`) and get `f.certified.total`.
* `wordOr0` (the shape of `EndToEnd.GetOr0.getOr0`) reads the field (fragment `objectField`),
  through `lean_ctor_get` and `lean_unbox_uint32`, whose C functions and helpers
  (`Tactic.Certify.objectFieldHelperNames`) close it, and gets `f.certified.total`.
* `sizeOr` has a `USize` result, `4294967295` for `none`: the kernel does not identify the
  `Runtime.Scalar.usize 4294967295` of the `none` conjunct of `f.certified.returns` with
  `Runtime.Scalar.usize (sizeOr none).toUInt64` as it stands, and does after `simp` with
  `Tactic.Certify.readbackLemmas` (`USize.toUInt64_ofNat`); it gets `f.certified.total`.
-/

namespace CertiLeanTest.Certify.TotalOption

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether an optional word is present, as `1` or `0`. -/
def present : Option UInt32 → UInt32
  | some _ => 1
  | none => 0

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean present

/-- Lean source → C correctness for `present`, over `IsScalarRuntimeLayer.extend base` for every `base`
without a transition of `lean_is_scalar`: every execution of a call of its Clight function on the
C representation of `o` ends, and it returns the word `present o`. -/
example (base : Interface)
    (excluded : ∀ {arguments : List Value} {memory : Memory.State} {trace : base.Trace}
      {result : Value} {finalMemory : Memory.State},
      ¬ base.externalCall EmitC.AdaptedHeader.isScalar arguments memory trace result finalMemory) :
    TotalCorrect
      (clightSystem present.certified.program (IsScalarRuntimeLayer.extend base)
        present.certified.function)
      ((objectInputs present.certified.program (IsScalarRuntimeLayer.extend base)).atCalls
        fun _ _ h => h)
      (clightOutputs present.certified.program (IsScalarRuntimeLayer.extend base)
        (fun b : UInt32 => scalarValue (.uint32 b)) uint32Value_injective)
      present :=
  present.certified.total base excluded

/-- The two tag cases include a quantified field in the second conjunct. -/
example (x : UInt32) :
    ObjectReturns present.certified.program present.certified.function none (.uint32 0) ∧
    ObjectReturns present.certified.program present.certified.function (some x) (.uint32 1) := by
  constructor <;> certified_run

#check @present.certified.total

/-- The premise of `present.certified.total` holds at the empty base interface, which has no
transition for any external function. -/
example := present.certified.total Interface.empty fun h => h

/--
info: 'CertiLeanTest.Certify.TotalOption.present.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms present.certified.total

/-- Whether an optional word is present, as a `Bool`. -/
def hasWord : Option UInt32 → Bool
  | some _ => true
  | none => false

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hasWord

#check @hasWord.certified.total

/-- The word of an optional word, or `0`. -/
def wordOr0 (o : @& Option UInt32) : UInt32 :=
  match o with
  | some x => x
  | none => 0

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wordOr0

/-- The premise of `wordOr0.certified.total` holds at the empty base interface. -/
example := wordOr0.certified.total Interface.empty fun h => h

/--
info: 'CertiLeanTest.Certify.TotalOption.wordOr0.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wordOr0.certified.total

/-- The size `1` for a present word, `4294967295` without one. -/
def sizeOr (o : @& Option UInt32) : USize :=
  match o with
  | some _ => 1
  | none => 4294967295

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeOr

#check @sizeOr.certified.total

end CertiLeanTest.Certify.TotalOption
