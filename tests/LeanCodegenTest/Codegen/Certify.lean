/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for `certify_codegen`

`certify_codegen identity` adds the two theorems and audits their axioms, and
`certify_codegen tagOf` adds them for a `cases` block on a byte, `returns` with a
conjunct for each arm, sharing the initialization sections of `identity`;
`certify_codegen addOne` and `certify_codegen bump` (also in an arm of a `cases` block) take
the call route through the header row of `lean_uint32_add`, whose body the C file takes from
`lean.h`, and add `computes`, `total` and `returns`, whose result is the Lean definition
applied (for `identity`, certify states it as `identity.codegen.returnsValue`, from `total` by
`EndToEnd.Returns.of_forall_totalCorrect`, and the result of `identity.codegen.returns` is that
one); each
rejected declaration fails with a message that starts with `certify_codegen:`,
names the phase, and gives the reason: a body no fragment covers (also in an
arm of a `cases` block), an `@[extern]` function, an `@[implemented_by]`
function and a parameter neither
of a scalar row nor an object. A rejection
adds nothing. `certify_codegen loop`, on a `partial` function, an opaque constant, adds
`refines` and `returns` and no `total`. `certify_codegen constOf` and
`certify_codegen withProof` take the validator route (erased type and proof parameters, an
object parameter) and add `refines`, stated as `CallRefines`. `certify_codegen natIdentity` takes
the counted route (an increment of a borrowed parameter) and adds `refines`, stated as
`EntryCountedRefines`; `LeanCodegenTest.Codegen.Counted` tests that route.
-/

namespace LeanCodegen.Tactic.CertifyTests

/-- The identity on `UInt32`. -/
def identity (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen identity

/-- The call of `identity`'s Clight function on `x` returns `x`. -/
example (x : UInt32) :
    LeanCodegen.EndToEnd.Returns identity.codegen.program identity.codegen.function
      [.uint32 x] (.uint32 x) :=
  identity.codegen.returns x

open LeanCodegen.EndToEnd in
/-- The call of `identity`'s Clight function on `x` returns the scalar of the Lean definition
applied, `identity x`: `identity.codegen.returnsValue` (`Returns.of_forall_totalCorrect` on
`identity.codegen.total`), with no `Returns` as a premise. -/
example (x : UInt32) :
    Returns identity.codegen.program identity.codegen.function [.uint32 x]
      (.uint32 (identity x)) :=
  identity.codegen.returnsValue x

open LeanCodegen.EndToEnd in
/-- The earlier statement of `identity.codegen.returnsValue`, whatever scalar the call returns it
returns `identity x`, is its corollary. -/
example (x : UInt32) (result : LeanCodegen.Runtime.Scalar)
    (_ : Returns identity.codegen.program identity.codegen.function [.uint32 x] result) :
    Returns identity.codegen.program identity.codegen.function [.uint32 x]
      (.uint32 (identity x)) :=
  identity.codegen.returnsValue x

open LeanCodegen.EndToEnd in
/-- The statement of `f.codegen.returnsAtCalls` at a scalar total at every runtime interface, which
certify no longer states there (`f.codegen.returnsValue` states it), at
`identity`: at every runtime interface, from every memory and call continuation, the call returns
the scalar of `identity x`. It is `identity.codegen.returnsValue` at each runtime interface
(`returns_iff_forall_returnsAt`) at the call continuations (`ReturnsAt.atCalls`). -/
example : ∀ (runtime : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface) (x : UInt32),
    ReturnsAtCalls identity.codegen.program runtime identity.codegen.function [.uint32 x]
      (.uint32 (identity x)) :=
  fun runtime x =>
    (returns_iff_forall_returnsAt.1 (identity.codegen.returnsValue x) runtime).atCalls

/-! The suffix of a certificate of a private function, both names under its private prefix, is
the suffix of the certificate (the private prefix of `f.codegen` was once kept, so no suffix of
a private function's certificate matched). -/

#guard LeanCodegen.Tactic.Codegen.certificateSuffix
    (Lean.mkPrivateNameCore `PrivForge `secret ++ `codegen)
    (Lean.mkPrivateNameCore `PrivForge `secret.codegen.sections) == `sections

#guard LeanCodegen.Tactic.Codegen.certificateSuffix (`secret ++ `codegen)
    (Lean.mkPrivateNameCore `PrivForge `secret.codegen.total) == `total

#guard LeanCodegen.Tactic.Codegen.certificateSuffix (`f ++ `codegen) `f.codegen.sections_eq ==
    `sections_eq

/-- The successor on `UInt32`, a call of `lean_uint32_add`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addOne

/-- The binary logarithm on `UInt32`, a call of `lean_uint32_log2`, whose body (a loop) the C
file takes from `lean.h`: the call route takes it by the header row
`UInt32.computes_log2`. -/
def log2Of (x : UInt32) : UInt32 := x.log2

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen log2Of

/-- The hash mix of `x` with itself, which no fragment covers: its extern `lean_uint64_mix_hash`
has no header row and no body in the C file. -/
def mixOf (x : UInt64) : UInt64 := mixHash x x

/--
error: certify_codegen: S (selection): no fragment accepts the body of LeanCodegen.Tactic.CertifyTests.mixOf:
  return: the body starts with let _x.2 := mixHash x.1 x.1, not a return
  straightLine: let _x.2 := mixHash x.1 x.1 is not an erased value, a small natural literal or a scalar literal
  casesLine: let _x.2 := mixHash x.1 x.1 is not an erased value, a small natural literal or a scalar literal
  calls: the body of LeanCodegen.Tactic.CertifyTests.mixOf has a call of lean_uint64_mix_hash, which the C file declares as an external function: its calls in `clightModel program runtime` step through the external calls of the runtime interface, so that its result is not determined for every runtime interface; lean_uint64_mix_hash has no header row
-/
#guard_msgs (drop warning, all) in
certify_codegen mixOf

/-- A rejection adds no declaration. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains `LeanCodegen.Tactic.CertifyTests.mixOf.codegen.evaluation then
      Lean.throwError "mixOf.codegen.evaluation was added"
  trivial

/-- A `cases` block on the byte of a `Bool` whose arms return literals. -/
def tagOf (b : Bool) : UInt8 := if b then 7 else 9

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen tagOf

/-- The call of `tagOf`'s Clight function on the byte `0` of `false` returns `9`, and on the
byte `1` of `true` returns `7`: a conjunct of `tagOf.codegen.returns` for each arm. -/
example :
    LeanCodegen.EndToEnd.Returns tagOf.codegen.program tagOf.codegen.function
        [.uint8 0] (.uint8 9) ∧
      LeanCodegen.EndToEnd.Returns tagOf.codegen.program tagOf.codegen.function
        [.uint8 1] (.uint8 7) :=
  tagOf.codegen.returns

/-- `tagOf` has the initialization sections of `identity`: `tagOf.codegen.sections_eq` states
them as `identity.codegen.sections`, and `tagOf.codegen.sections` is not added. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    let some equation := env.find? `LeanCodegen.Tactic.CertifyTests.tagOf.codegen.sections_eq
      | Lean.throwError "tagOf.codegen.sections_eq was not added"
    unless equation.type.getUsedConstants.contains
        `LeanCodegen.Tactic.CertifyTests.identity.codegen.sections do
      Lean.throwError "tagOf.codegen.sections_eq does not state identity.codegen.sections"
    if env.contains `LeanCodegen.Tactic.CertifyTests.tagOf.codegen.sections then
      Lean.throwError "tagOf.codegen.sections was added"
  trivial

/-- A `cases` block on a byte with an arm that calls `lean_uint32_add`. -/
def bump (b : Bool) (x : UInt32) : UInt32 := if b then x + 1 else x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen bump

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd in
/-- Level 3 at Clight for `bump`, by the call route: for every runtime interface, every execution
of its Clight function on the byte of `b` and on `x` ends, at the Clight value of `bump b x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem bump.codegen.program runtime bump.codegen.function)
      (clightCallInputs bump.codegen.program runtime fun a : Bool × UInt32 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint32 a.2])
      (clightOutputs bump.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => bump a.1 a.2) :=
  bump.codegen.total runtime

open LeanCodegen.EndToEnd in
/-- `EndToEnd.Returns` for `bump`, by the call route: from every memory and continuation of every
runtime interface, the call on the byte of `b` and on `x` returns the scalar of `bump b x`, the
Lean definition applied. -/
example (b : Bool) (x : UInt32) :
    Returns bump.codegen.program bump.codegen.function [.uint8 b.toUInt8, .uint32 x]
      (.uint32 (bump b x)) :=
  bump.codegen.returns b x

/-- A `cases` block on a byte with an arm that calls `lean_uint32_log2` (the header row
`UInt32.computes_log2`). -/
def log2When (b : Bool) (x : UInt32) : UInt32 := if b then x.log2 else x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen log2When

/-- A `cases` block on a byte with an arm that no fragment covers. -/
def mixWhen (b : Bool) (x : UInt64) : UInt64 := if b then mixHash x x else x

/--
error: certify_codegen: S (selection): no fragment accepts the body of LeanCodegen.Tactic.CertifyTests.mixWhen:
  return: the body starts with cases on b.1 : UInt8, not a return
  straightLine: cases on b.1 : UInt8 is not a let or a return
  casesLine: let _x.3 := mixHash x.2 x.2 is not an erased value, a small natural literal or a scalar literal
  calls: the body of LeanCodegen.Tactic.CertifyTests.mixWhen has a call of lean_uint64_mix_hash, which the C file declares as an external function: its calls in `clightModel program runtime` step through the external calls of the runtime interface, so that its result is not determined for every runtime interface; lean_uint64_mix_hash has no header row
-/
#guard_msgs (drop warning, all) in
certify_codegen mixWhen

/-- An external C function. -/
@[extern "lean_certify_test_external"]
opaque external : UInt32 → UInt32

/--
error: certify_codegen: R (record): extern: implemented by the C function lean_certify_test_external; no header row of LeanCodegen.Tactic.CertifyTests.external and lean_certify_test_external (`@[header_row LeanCodegen.Tactic.CertifyTests.external "lean_certify_test_external"]`, `Tactic.Header.headerTheorem?`)
-/
#guard_msgs (drop warning, all) in
certify_codegen external

/-- The reference implementation of `fast`. -/
def slow (x : UInt32) : UInt32 := x

/-- A function whose compiled code is `slow`'s. -/
@[implemented_by slow]
def fast (x : UInt32) : UInt32 := x

/--
error: certify_codegen: R (record): implemented_by LeanCodegen.Tactic.CertifyTests.slow, and no bridge lemma (replacement = definition) is proved
-/
#guard_msgs (drop warning, all) in
certify_codegen fast

/-- A `partial` function, an opaque constant; its LCNF body is `return x`, since the compiler
drops the unused self call. -/
partial def loop (x : UInt32) : UInt32 := (fun _ => x) (loop x)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen loop

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `LeanCodegen.Tactic.CertifyTests.loop.codegen.total

/-- The identity on `Nat`: its parameter is borrowed and its body increments it before returning
it, which the validator route does not take. The line route takes it, the body validator leaves the
increment as a hole, and the counted route certifies it (`refines`, stated as
`EndToEnd.EntryCountedRefines` at headroom 0, although the body increments by 1). -/
def natIdentity (n : Nat) : Nat := n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen natIdentity

/-- `refines` of `natIdentity` assumes `CountsReady 0` at the entry: no room for its increment. -/
example :
    EndToEnd.EntryCountedRefines natIdentity.codegen.program natIdentity.codegen.function
      natIdentity.codegen.declaration natIdentity.codegen.code 0 :=
  natIdentity.codegen.refines

/-- A byte constant with an erased type parameter and an object parameter of that type. -/
def constOf {α : Type} (_ : α) : UInt8 := 7

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen constOf

/-- The validator route states `CallRefines` of the declaration, from the body validator's
certificate `constOf.codegen.body_ready`. -/
example :
    LeanCodegen.EndToEnd.CallRefines constOf.codegen.program constOf.codegen.function
      constOf.codegen.declaration constOf.codegen.code :=
  LeanCodegen.EndToEnd.Closing.Input.CalleeReady.callRefines constOf.codegen.ready
    constOf.codegen.body_ready

/-- The validator route adds no `params` and no `returns`. -/
example : True := by
  run_tac do
    let env ← Lean.getEnv
    if env.contains `LeanCodegen.Tactic.CertifyTests.constOf.codegen.params ||
        env.contains `LeanCodegen.Tactic.CertifyTests.constOf.codegen.returns then
      Lean.throwError "constOf.codegen.params or constOf.codegen.returns was added"
  trivial

/-- A byte parameter returned, with an erased proof parameter. -/
def withProof (n : UInt8) (_ : n = 3) : UInt8 := n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen withProof

/-- The identity on `Float`, whose parameter is neither a scalar row nor an object. -/
def floatIdentity (x : Float) : Float := x

/--
error: certify_codegen: S (selection): parameter x.1 : Float is neither of a Runtime.Scalar row (UInt8, UInt16, UInt32, UInt64 or USize) nor an object
-/
#guard_msgs (drop warning, all) in
certify_codegen floatIdentity

end LeanCodegen.Tactic.CertifyTests
