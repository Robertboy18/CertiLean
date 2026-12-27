/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Run
import Std.Time.Date.Unit.Day

/-!
# Tests for `certilean`

`certilean identity` adds the two theorems and audits their axioms, and
`certilean tagOf` adds them for a `cases` block on a byte, `returns` with a
conjunct for each arm, sharing the initialization sections of `identity`;
`certilean addOne` and `certilean bump` (also in an arm of a `cases` block) take
the call route through the header row of `lean_uint32_add`, whose body the C file takes from
`lean.h`, and add `computes`, `total` and `returns`, whose result is the Lean definition
applied (for `identity`, certify states it as `identity.certified.returnsValue`, from `total` by
`EndToEnd.Returns.of_forall_totalCorrect`, and the result of `identity.certified.returns` is that
one); each
rejected declaration fails with a message that starts with `certilean:`,
names the phase, and gives the reason: a body no fragment covers (also in an
arm of a `cases` block), an `@[extern]` function, an `@[implemented_by]`
function and a parameter neither
of a scalar row nor an object. A rejection
adds nothing. `certilean loop`, on a `partial` function, an opaque constant, adds
`refines` and `returns` and no `total`. `certilean constOf` and
`certilean withProof` take the validator route (erased type and proof parameters, an
object parameter) and add `refines`, stated as `CallRefines`. `certilean natIdentity` takes
the counted route (an increment of a borrowed parameter) and adds `refines`, stated as
`EntryCountedRefines`; `CertiLeanTest.Certify.Counted` tests that route.
-/

namespace CertiLean.Tactic.CertifyTests

/-- The identity on `UInt32`. -/
def identity (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean identity

/-- The call of `identity`'s Clight function on `x` returns `x`. -/
example (x : UInt32) :
    CertiLean.EndToEnd.Returns identity.certified.program identity.certified.function
      [.uint32 x] (.uint32 x) :=
  identity.certified.returns x

open CertiLean.EndToEnd in
/-- The call of `identity`'s Clight function on `x` returns the scalar of the Lean definition
applied, `identity x`: `identity.certified.returnsValue` (`Returns.of_forall_totalCorrect` on
`identity.certified.total`), with no `Returns` as a premise. -/
example (x : UInt32) :
    Returns identity.certified.program identity.certified.function [.uint32 x]
      (.uint32 (identity x)) :=
  identity.certified.returnsValue x

open CertiLean.EndToEnd in
/-- The earlier statement of `identity.certified.returnsValue`, whatever scalar the call returns it
returns `identity x`, is its corollary. -/
example (x : UInt32) (result : CertiLean.Runtime.Scalar)
    (_ : Returns identity.certified.program identity.certified.function [.uint32 x] result) :
    Returns identity.certified.program identity.certified.function [.uint32 x]
      (.uint32 (identity x)) :=
  identity.certified.returnsValue x

open CertiLean.EndToEnd in
/-- The statement of `f.certified.returnsAtCalls` at a scalar total at every runtime interface, which
certify no longer states there (`f.certified.returnsValue` states it), at
`identity`: at every runtime interface, from every memory and call continuation, the call returns
the scalar of `identity x`. It is `identity.certified.returnsValue` at each runtime interface
(`returns_iff_forall_returnsAt`) at the call continuations (`ReturnsAt.atCalls`). -/
example : ∀ (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface) (x : UInt32),
    ReturnsAtCalls identity.certified.program runtime identity.certified.function [.uint32 x]
      (.uint32 (identity x)) :=
  fun runtime x =>
    (returns_iff_forall_returnsAt.1 (identity.certified.returnsValue x) runtime).atCalls

/-! The suffix of a certificate of a private function, both names under its private prefix, is
the suffix of the certificate (the private prefix of `f.certified` was once kept, so no suffix of
a private function's certificate matched). -/

#guard CertiLean.Tactic.Certify.certificateSuffix
    (Lean.mkPrivateNameCore `PrivForge `secret ++ `certified)
    (Lean.mkPrivateNameCore `PrivForge `secret.certified.sections) == `sections

#guard CertiLean.Tactic.Certify.certificateSuffix (`secret ++ `certified)
    (Lean.mkPrivateNameCore `PrivForge `secret.certified.total) == `total

#guard CertiLean.Tactic.Certify.certificateSuffix (`f ++ `certified) `f.certified.sections_eq ==
    `sections_eq

/-- The successor on `UInt32`, a call of `lean_uint32_add`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOne

/-- The binary logarithm on `UInt32`, a call of `lean_uint32_log2`, whose body (a loop) the C
file takes from `lean.h`: the call route takes it by the header row
`UInt32.computes_log2`. -/
def log2Of (x : UInt32) : UInt32 := x.log2

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean log2Of

/-- The hash mix of `x` with itself: the call of `lean_uint64_mix_hash` steps by its contract
(`Contract.MixHash`), so the claim is the refinement of the number table. -/
def mixOf (x : UInt64) : UInt64 := mixHash x x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mixOf

/-- An external C function. -/
@[extern "lean_certify_test_external"]
opaque external : UInt32 → UInt32

/-- A call of `external`, which no fragment covers: its C function `lean_certify_test_external` has
no header row, no contract and no body in the C file. -/
def externalOf (x : UInt32) : UInt32 := external x

/--
error: certilean: S (selection): no fragment accepts the body of CertiLean.Tactic.CertifyTests.externalOf:
  return: the body starts with let _x.3 := CertiLean.Tactic.CertifyTests.external x.2, not a return
  straightLine: let _x.3 := CertiLean.Tactic.CertifyTests.external x.2 is not an erased value, a small natural literal or a scalar literal
  casesLine: let _x.3 := CertiLean.Tactic.CertifyTests.external x.2 is not an erased value, a small natural literal or a scalar literal
  calls: the body of CertiLean.Tactic.CertifyTests.externalOf has a call of lean_certify_test_external, which the C file declares as an external function: its calls in `clightModel program runtime` step through the external calls of the runtime interface, so that its result is not determined for every runtime interface; lean_certify_test_external has no header row
-/
#guard_msgs (drop warning, all) in
certilean externalOf

/-- A rejection adds no declaration. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains
        `CertiLean.Tactic.CertifyTests.externalOf.certified.evaluation then
      Lean.throwError "externalOf.certified.evaluation was added"
  trivial

/-- A `cases` block on the byte of a `Bool` whose arms return literals. -/
def tagOf (b : Bool) : UInt8 := if b then 7 else 9

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tagOf

open CertiLean.EndToEnd in
/-- A fixed call can select a conjunct of the generated certificate. -/
example : Returns tagOf.certified.program tagOf.certified.function [.uint8 1] (.uint8 7) := by
  certified_run

open CertiLean.EndToEnd in
/-- The certificate at every runtime can be used at any call continuation. -/
example (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface) (x : UInt32) :
    ReturnsAtCalls identity.certified.program runtime identity.certified.function
      [.uint32 x] (.uint32 x) := by
  certified_run

open CertiLean.EndToEnd in
/-- Swapping the output values cannot close the goal. -/
example : True := by
  fail_if_success
    have : Returns tagOf.certified.program tagOf.certified.function [.uint8 1] (.uint8 9) := by
      certified_run
      done
  trivial

/-- The call of `tagOf`'s Clight function on the byte `0` of `false` returns `9`, and on the
byte `1` of `true` returns `7`: a conjunct of `tagOf.certified.returns` for each arm. -/
example :
    CertiLean.EndToEnd.Returns tagOf.certified.program tagOf.certified.function
        [.uint8 0] (.uint8 9) ∧
      CertiLean.EndToEnd.Returns tagOf.certified.program tagOf.certified.function
        [.uint8 1] (.uint8 7) :=
  tagOf.certified.returns

/-- `tagOf` has the initialization sections of `identity`: `tagOf.certified.sections_eq` states
them as `identity.certified.sections`, and `tagOf.certified.sections` is not added. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    let some equation := env.find? `CertiLean.Tactic.CertifyTests.tagOf.certified.sections_eq
      | Lean.throwError "tagOf.certified.sections_eq was not added"
    unless equation.type.getUsedConstants.contains
        `CertiLean.Tactic.CertifyTests.identity.certified.sections do
      Lean.throwError "tagOf.certified.sections_eq does not state identity.certified.sections"
    if env.contains `CertiLean.Tactic.CertifyTests.tagOf.certified.sections then
      Lean.throwError "tagOf.certified.sections was added"
  trivial

/-- A `cases` block on a byte with an arm that calls `lean_uint32_add`. -/
def bump (b : Bool) (x : UInt32) : UInt32 := if b then x + 1 else x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bump

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd in
/-- Lean source → C correctness for `bump`, by the call route: for every runtime interface, every execution
of its Clight function on the byte of `b` and on `x` ends, at the Clight value of `bump b x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem bump.certified.program runtime bump.certified.function)
      (clightCallInputs bump.certified.program runtime fun a : Bool × UInt32 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint32 a.2])
      (clightOutputs bump.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => bump a.1 a.2) :=
  bump.certified.total runtime

open CertiLean.EndToEnd in
/-- `EndToEnd.Returns` for `bump`, by the call route: from every memory and continuation of every
runtime interface, the call on the byte of `b` and on `x` returns the scalar of `bump b x`, the
Lean definition applied. -/
example (b : Bool) (x : UInt32) :
    Returns bump.certified.program bump.certified.function [.uint8 b.toUInt8, .uint32 x]
      (.uint32 (bump b x)) :=
  bump.certified.returns b x

/-- A `cases` block on a byte with an arm that calls `lean_uint32_log2` (the header row
`UInt32.computes_log2`). -/
def log2When (b : Bool) (x : UInt32) : UInt32 := if b then x.log2 else x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean log2When

/-- A `cases` block on a byte with an arm that no fragment covers. -/
def externalWhen (b : Bool) (x : UInt32) : UInt32 := if b then external x else x

/--
error: certilean: S (selection): no fragment accepts the body of CertiLean.Tactic.CertifyTests.externalWhen:
  return: the body starts with cases on b.2 : UInt8, not a return
  straightLine: cases on b.2 : UInt8 is not a let or a return
  casesLine: let _x.4 := CertiLean.Tactic.CertifyTests.external x.3 is not an erased value, a small natural literal or a scalar literal
  calls: the body of CertiLean.Tactic.CertifyTests.externalWhen has a call of lean_certify_test_external, which the C file declares as an external function: its calls in `clightModel program runtime` step through the external calls of the runtime interface, so that its result is not determined for every runtime interface; lean_certify_test_external has no header row
-/
#guard_msgs (drop warning, all) in
certilean externalWhen

/--
error: certilean: R (record): extern: implemented by the C function lean_certify_test_external; no header row of CertiLean.Tactic.CertifyTests.external and lean_certify_test_external (`@[header_row CertiLean.Tactic.CertifyTests.external "lean_certify_test_external"]`, `Tactic.Header.headerTheorem?`)
-/
#guard_msgs (drop warning, all) in
certilean external

/-- The reference implementation of `fast`. -/
def slow (x : UInt32) : UInt32 := x

/-- A function whose compiled code is `slow`'s. -/
@[implemented_by slow]
def fast (x : UInt32) : UInt32 := x

/--
error: certilean: R (record): implemented_by CertiLean.Tactic.CertifyTests.slow: Lean's compiler emits no code for CertiLean.Tactic.CertifyTests.fast and runs the code of CertiLean.Tactic.CertifyTests.slow at each of its calls
-/
#guard_msgs (drop warning, all) in
certilean fast

/-- A `partial` function, an opaque constant; its LCNF body is `return x`, since the compiler
drops the unused self call. -/
partial def loop (x : UInt32) : UInt32 := (fun _ => x) (loop x)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean loop

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `CertiLean.Tactic.CertifyTests.loop.certified.total

/-- The identity on `Nat`: its parameter is borrowed and its body increments it before returning
it, which the validator route does not take. The line route takes it, the body validator leaves the
increment as a hole, and the counted route certifies it (`refines`, stated as
`EndToEnd.EntryCountedRefines` at headroom 0, although the body increments by 1). -/
def natIdentity (n : Nat) : Nat := n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natIdentity
#assert_axioms natIdentity.certified.refines natIdentity.certified.total

/-- `refines` of `natIdentity` assumes `CountsReady 0` at the entry: no room for its increment. -/
example :
    EndToEnd.EntryCountedRefines natIdentity.certified.program natIdentity.certified.function
      natIdentity.certified.declaration natIdentity.certified.code 0 :=
  natIdentity.certified.refines

-- Casting retains the word. The bound and the equality proof are erased,
-- but the theorem must still identify the result at the new bound.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.cast
#assert_axioms Fin.cast.certified.refines Fin.cast.certified.total

example {n m : Nat} (eq : n = m) (x : Fin n) :
    EmitC.Keep.Computes Fin.cast.certified.input
      ((EmitC.Keep.inspect Fin.cast.certified.function 3 true).get (by decide +kernel))
      x.val (fun y : Fin m => y.val) (Fin.cast eq x) :=
  Fin.cast.certified.total eq x

-- The C code sees only byte offsets. The theorem must recover equality of
-- positions in the original slice, at every index, through both projections.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Slice.instDecidableEqPos
#assert_axioms String.Slice.instDecidableEqPos.certified.refines
  String.Slice.instDecidableEqPos.certified.total

example {s : String.Slice} (a b : s.Pos) :
    EmitC.BinaryTest.Computes String.Slice.instDecidableEqPos.certified.input
      ((EmitC.BinaryTest.inspect String.Slice.instDecidableEqPos.certified.function).get
        (by decide +kernel))
      Tactic.Header.Inline.Numbers.nat a.offset.byteIdx b.offset.byteIdx (decide (a = b)) :=
  String.Slice.instDecidableEqPos.certified.total a b

-- Signed order uses the integer fast path and its distinct call graph.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Day.instDecidableLtOrdinal
#assert_axioms Std.Time.Day.instDecidableLtOrdinal.certified.refines
  Std.Time.Day.instDecidableLtOrdinal.certified.total

example (x y : Std.Time.Day.Ordinal) :
    EmitC.BinaryTest.Computes Std.Time.Day.instDecidableLtOrdinal.certified.input
      ((EmitC.BinaryTest.inspect Std.Time.Day.instDecidableLtOrdinal.certified.function).get
        (by decide +kernel))
      Tactic.Header.Inline.Numbers.int x.val y.val (decide (x < y)) :=
  @Std.Time.Day.instDecidableLtOrdinal.certified.total x y

/-- A byte constant with an erased type parameter and an object parameter of that type. -/
def constOf {α : Type} (_ : α) : UInt8 := 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean constOf

/-- The validator route states `CallRefines` of the declaration, from the body validator's
certificate `constOf.certified.body_ready`. -/
example :
    CertiLean.EndToEnd.CallRefines constOf.certified.program constOf.certified.function
      constOf.certified.declaration constOf.certified.code :=
  CertiLean.EndToEnd.Closing.Input.CalleeReady.callRefines constOf.certified.ready
    constOf.certified.body_ready

/-- The validator route adds no `params` and no `returns`. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    if env.contains `CertiLean.Tactic.CertifyTests.constOf.certified.params ||
        env.contains `CertiLean.Tactic.CertifyTests.constOf.certified.returns then
      Lean.throwError "constOf.certified.params or constOf.certified.returns was added"
  trivial

/-- A byte parameter returned, with an erased proof parameter. -/
def withProof (n : UInt8) (_ : n = 3) : UInt8 := n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withProof

/-- The identity on `Float`, whose parameter and result are words of the row `double`. -/
def floatIdentity (x : Float) : Float := x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean floatIdentity
-- The generated C returns every bit pattern unchanged, including NaN payloads.
example := (floatIdentity.certified.refines :
  EndToEnd.Refines floatIdentity.certified.program floatIdentity.certified.function
    floatIdentity.certified.params floatIdentity.certified.code EndToEnd.Fragment.return.Contract)

example (x : UInt64) :
    EndToEnd.Returns floatIdentity.certified.program floatIdentity.certified.function
      [.floatBits x] (.floatBits x) :=
  floatIdentity.certified.returns x

/-- The parameter types of compiled code are the scalar rows and the objects, since the emitter drops
the parameters of the erased and the void type. The selection refuses every other type by name. -/
def natParameter : Lean.Compiler.LCNF.Param .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := .const ``Nat []
  borrow := false

/--
info: some
  "parameter x : Nat is neither of a Runtime.Scalar row (UInt8, UInt16, UInt32, UInt64, USize, Float or Float32) nor an object"
-/
#guard_msgs in
#eval Certify.calleeParameterRejection [natParameter]

end CertiLean.Tactic.CertifyTests
