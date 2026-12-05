/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# The once route at a filtered input

`myInf` is a closed term of a structure of this module whose initializer calls `UInt64.ofBitVec`
(the shape of `Float.Model.inf` of `Init.Data.Float.Model.Float`). Its unit declares
`lean_uint64_of_nat_mk`, so its lowered unit under `Config.lp64` defines the internal `lean_dec`
(`ToClight.ofBitVecUnitDefinitions`) and `certify_codegen` gives it the filtered input
`Closing.Input.ofDefinedChecks`, whose program certificate is stated at `Closing.Input.header`, the
LP64 header without the declarations the unit defines. The once route certifies the closed term
with two body theorems, that of the dispatcher's profile and the cold claim's
(`BodyProfile.onceCold`); both profiles are stated at the header of the input
(`Module.profileAtInput`).

With the cold claim's profile stated at the LP64 header instead, `BodyModule.validate_sound` would
meet the profile and the certificate at two headers, the elaborator's `isDefEq` would unfold
`Closing.Input.header` and `HeaderBoundary.withoutDefined` to the maximum recursion depth, and
`certify_codegen myInf` would fail with `maximum recursion depth has been reached`.
-/

namespace LeanCodegenTest.Header.FilteredOnce

set_option compiler.postponeCompile false in
/-- `Float.Model` again, a structure of this module. -/
structure MyModel where
  /-- The bit pattern. -/
  toBits : UInt64
  /-- A proof field (erased). -/
  valid : True

set_option compiler.postponeCompile false in
/-- `Float.Model.pack` again: a call of `UInt64.ofBitVec` (`lean_uint64_of_nat_mk`). -/
def MyModel.pack (f : Float.Model.UnpackedFloat) : MyModel where
  toBits := UInt64.ofBitVec (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64 f)
  valid := trivial

set_option compiler.postponeCompile false in
/-- `Float.Model.inf` again: a closed term, a once cell of the lowered program. -/
def myInf : MyModel := MyModel.pack (.infinity .positive)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen myInf

/-- The input of `myInf` is the filtered input. -/
example : myInf.codegen.input.filtered = true := rfl

/-- `myInf` is certified: `certify_codegen` states its claim. -/
example := @myInf.codegen.refines

/-- The once route states the cold claim, whose profile is stated at the header of the input. -/
example := @myInf.codegen.refines_cold

end LeanCodegenTest.Header.FilteredOnce
