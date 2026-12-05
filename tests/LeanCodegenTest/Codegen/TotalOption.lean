/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for `f.codegen.total` on an `Option UInt32` argument

`certify_codegen` states `f.codegen.total`, level (3) at Clight, for a function of one
`Option UInt32` argument with a scalar result that the object-tag route certifies with
`f.codegen.returns` (`Tactic.Codegen.objectTotalTheorem?`): over
`IsScalarRuntimeLayer.extend base` for every base runtime interface `base` without a transition
of `lean_is_scalar`, every execution of a call of its Clight function on the C representation of
`o` (`lean_box(0)` for `none`, a fresh constructor block with the field `lean_box(n)` for
`some n`) ends, and returns the Clight value of the scalar of `f o`.

* `present` (`1` or `0`, the shape of `EndToEnd.Examples.isSome'`) and `hasWord` (a `Bool`) only
  examine the tag of the object (fragment `objectTag`) and get `f.codegen.total`.
* `wordOr0` (the shape of `EndToEnd.Examples.getOr0`) reads the field (fragment `objectField`),
  through `lean_ctor_get` and `lean_unbox_uint32`, whose C functions and helpers
  (`Tactic.Codegen.objectFieldHelperNames`) close it, and gets `f.codegen.total`.
* `sizeOr` has a `USize` result, `4294967295` for `none`: the kernel does not identify the
  `Runtime.Scalar.usize 4294967295` of the `none` conjunct of `f.codegen.returns` with
  `Runtime.Scalar.usize (sizeOr none).toUInt64` as it stands, and does after `simp` with
  `Tactic.Codegen.readbackLemmas` (`USize.toUInt64_ofNat`); it gets `f.codegen.total`.
-/

namespace LeanCodegenTest.Codegen.TotalOption

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd
open LeanCodegen.CompCert.V318.Concrete LeanCodegen.CompCert.V318.Concrete.Runtime

/-- Whether an optional word is present, as `1` or `0`. -/
def present : Option UInt32 → UInt32
  | some _ => 1
  | none => 0

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen present

/-- Level 3 at Clight for `present`, over `IsScalarRuntimeLayer.extend base` for every `base`
without a transition of `lean_is_scalar`: every execution of a call of its Clight function on the
C representation of `o` ends, and it returns the word `present o`. -/
example (base : Interface)
    (excluded : ∀ {arguments : List Value} {memory : Memory.State} {trace : base.Trace}
      {result : Value} {finalMemory : Memory.State},
      ¬ base.externalCall EmitC.AdaptedHeader.isScalar arguments memory trace result finalMemory) :
    TotalCorrect
      (clightSystem present.codegen.program (IsScalarRuntimeLayer.extend base)
        present.codegen.function)
      ((objectInputs present.codegen.program (IsScalarRuntimeLayer.extend base)).atCalls
        fun _ _ h => h)
      (clightOutputs present.codegen.program (IsScalarRuntimeLayer.extend base)
        (fun b : UInt32 => scalarValue (.uint32 b)) uint32Value_injective)
      present :=
  present.codegen.total base excluded

#check @present.codegen.total

/-- The premise of `present.codegen.total` holds at the empty base interface, which has no
transition for any external function. -/
example := present.codegen.total Interface.empty fun h => h

/--
info: 'LeanCodegenTest.Codegen.TotalOption.present.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms present.codegen.total

/-- Whether an optional word is present, as a `Bool`. -/
def hasWord : Option UInt32 → Bool
  | some _ => true
  | none => false

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen hasWord

#check @hasWord.codegen.total

/-- The word of an optional word, or `0`. -/
def wordOr0 (o : @& Option UInt32) : UInt32 :=
  match o with
  | some x => x
  | none => 0

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen wordOr0

/-- The premise of `wordOr0.codegen.total` holds at the empty base interface. -/
example := wordOr0.codegen.total Interface.empty fun h => h

/--
info: 'LeanCodegenTest.Codegen.TotalOption.wordOr0.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wordOr0.codegen.total

/-- The size `1` for a present word, `4294967295` without one. -/
def sizeOr (o : @& Option UInt32) : USize :=
  match o with
  | some _ => 1
  | none => 4294967295

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen sizeOr

#check @sizeOr.codegen.total

end LeanCodegenTest.Codegen.TotalOption
