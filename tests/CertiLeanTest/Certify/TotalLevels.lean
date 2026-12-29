/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `f.certified.total` at universe levels and implicit parameters

`certilean` states `f.certified.total`, Lean source → C correctness (`Source.Claim.TotalCorrect` over
`Source.Claim.clightSystem`, `Tactic.Certify.totalTheorem?`), for a universe polymorphic `f` and
for an `f` with an implicit parameter, when their parameters and results are scalar types:

* `pickLifted.{u} : Bool → UInt8 → UInt8 → UInt8`, whose body passes the byte through
  `ULift.{u}`: `pickLifted.certified.total` is a theorem with the level parameter `u`, about
  `pickLifted.{u}` (`Tactic.Certify.parameterSignature?` applies `f` at its own level parameters,
  and `Tactic.Certify.addTheorem` declares the theorem at the level parameters of its statement);
  the example below states it at every level `u`;
* `addImplicit : {n : UInt8} → UInt8 → UInt8` and `pickImplicit : {b : Bool} → UInt8 → UInt8 →
  UInt8`: the implicit parameter is the first component of the input tuple, encoded like an
  explicit parameter (`b` by its byte `b.toUInt8`, on whose constructors the kernel checks the
  readback equation of `pickImplicit`); their `total` theorems, at the statements below;
* erased parameters (types, type formers and proofs, instances of a `Prop`-valued class included,
  `Tactic.Certify.erasedParameter`): the compiler passes `lean_box(0)` for them, and the call route
  (`Tactic.Certify.callsTotal` on `Tactic.Certify.withErasedParameters`) states
  `f.certified.total` for every value of the erased parameters, quantified outside, with the input
  tuple of the parameters that are not erased and the Clight argument
  `Value.long (taggedWord 0)` at each erased one: `bumpTyped.{u} : {_α : Type u} → UInt8 → UInt8`
  (a type parameter at a universe level), `addNonempty : {α : Type} → [Nonempty α] → UInt8 →
  UInt8 → UInt8` (an instance-implicit proof) and `subProof : {p : Prop} → p → UInt8 → UInt8 →
  UInt8` (a proof argument), whose bodies call their `_redArg` auxiliaries without the erased
  parameters (`Tactic.Certify.Calls.RootSignature.reducedArity?`);
* `subBelow : (x y : UInt8) → y ≤ x → UInt8`, whose proof parameter's type depends on the
  parameters `x` and `y`, has no `total`, and the reason of the callee route names the proof
  parameter;
* `toPair : {p : Prop} → p → UInt8 → UInt8 × UInt8` has no `total`, and the reason of the callee
  route is the first one after the erased parameters (`Tactic.Certify.erasedScalarSignature?`): its
  result type.
-/

namespace CertiLeanTest.Certify.TotalLevels

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

universe u

/-- The first of two bytes if `b` holds, the second otherwise, through `ULift.{u}`: a universe
polymorphic function with scalar parameters and result. -/
def pickLifted (b : Bool) (x y : UInt8) : UInt8 := (ULift.up.{u} (if b then x else y)).down

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickLifted

/-- Lean source → C correctness for `pickLifted.{u}`, at every universe level `u`: in every runtime
interface, every execution of a call of its Clight function on the bytes of `b`, `x` and `y` with
a call continuation ends, and it returns the byte of `pickLifted.{u} b x y`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem pickLifted.certified.program runtime pickLifted.certified.function)
      (clightCallInputs pickLifted.certified.program runtime fun a : Bool × UInt8 × UInt8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2.1, .uint8 a.2.2])
      (clightOutputs pickLifted.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => pickLifted.{u} a.1 a.2.1 a.2.2) :=
  pickLifted.certified.total.{u} runtime

/-- The sum of `x` and the implicit byte `n`. -/
def addImplicit {n : UInt8} (x : UInt8) : UInt8 := x + n

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addImplicit

/-- Lean source → C correctness for `addImplicit`: every execution of a call of its Clight function on the
bytes of the implicit `n` and of `x` ends, and it returns the byte of `@addImplicit n x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addImplicit.certified.program runtime addImplicit.certified.function)
      (clightCallInputs addImplicit.certified.program runtime fun a : UInt8 × UInt8 =>
        List.map scalarValue [.uint8 a.1, .uint8 a.2])
      (clightOutputs addImplicit.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => @addImplicit a.1 a.2) :=
  addImplicit.certified.total runtime

/-- The first of two bytes if the implicit `b` holds, the second otherwise. -/
def pickImplicit {b : Bool} (x y : UInt8) : UInt8 := if b then x else y

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickImplicit

/-- Lean source → C correctness for `pickImplicit`: every execution of a call of its Clight function on the
bytes of the implicit `b` and of `x` and `y` ends, and it returns the byte of
`@pickImplicit b x y`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem pickImplicit.certified.program runtime pickImplicit.certified.function)
      (clightCallInputs pickImplicit.certified.program runtime fun a : Bool × UInt8 × UInt8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2.1, .uint8 a.2.2])
      (clightOutputs pickImplicit.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => @pickImplicit a.1 a.2.1 a.2.2) :=
  pickImplicit.certified.total runtime

/-- The byte after `x`, under a type parameter `_α : Type u` that the compiler erases. -/
def bumpTyped {_α : Type u} (x : UInt8) : UInt8 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bumpTyped

/--
info: @bumpTyped.certified.total : ∀ {_α : Type u_1} (runtime : CompCert.V318.Concrete.Runtime.Interface),
  TotalCorrect (clightSystem bumpTyped.certified.program runtime bumpTyped.certified.function)
    (clightCallInputs bumpTyped.certified.program runtime fun a =>
      [CompCert.V318.Concrete.Value.long (CompCert.V318.Concrete.Runtime.taggedWord 0),
        scalarValue (Runtime.Scalar.uint8 a)])
    (clightOutputs bumpTyped.certified.program runtime (fun b => scalarValue (Runtime.Scalar.uint8 b))
      uint8Value_injective)
    fun a => bumpTyped a
-/
#guard_msgs in
#check @bumpTyped.certified.total

/-- The sum of `x`, `y` and `3`, under an instance-implicit proof of `Nonempty α`. -/
def addNonempty {α : Type} [Nonempty α] (x y : UInt8) : UInt8 := x + y + 3

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addNonempty

/--
info: @addNonempty.certified.total : ∀ {α : Type} [inst : Nonempty α] (runtime : CompCert.V318.Concrete.Runtime.Interface),
  TotalCorrect (clightSystem addNonempty.certified.program runtime addNonempty.certified.function)
    (clightCallInputs addNonempty.certified.program runtime fun a =>
      [CompCert.V318.Concrete.Value.long (CompCert.V318.Concrete.Runtime.taggedWord 0),
        CompCert.V318.Concrete.Value.long (CompCert.V318.Concrete.Runtime.taggedWord 0),
        scalarValue (Runtime.Scalar.uint8 a.fst), scalarValue (Runtime.Scalar.uint8 a.snd)])
    (clightOutputs addNonempty.certified.program runtime (fun b => scalarValue (Runtime.Scalar.uint8 b))
      uint8Value_injective)
    fun a => addNonempty a.fst a.snd
-/
#guard_msgs in
#check @addNonempty.certified.total

/-- The difference of two bytes, under a proof of a proposition `p`. -/
def subProof {p : Prop} (_h : p) (x y : UInt8) : UInt8 := x - y

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subProof

/--
info: @subProof.certified.total : ∀ {p : Prop} (_h : p) (runtime : CompCert.V318.Concrete.Runtime.Interface),
  TotalCorrect (clightSystem subProof.certified.program runtime subProof.certified.function)
    (clightCallInputs subProof.certified.program runtime fun a =>
      [CompCert.V318.Concrete.Value.long (CompCert.V318.Concrete.Runtime.taggedWord 0),
        CompCert.V318.Concrete.Value.long (CompCert.V318.Concrete.Runtime.taggedWord 0),
        scalarValue (Runtime.Scalar.uint8 a.fst), scalarValue (Runtime.Scalar.uint8 a.snd)])
    (clightOutputs subProof.certified.program runtime (fun b => scalarValue (Runtime.Scalar.uint8 b))
      uint8Value_injective)
    fun a => subProof _h a.fst a.snd
-/
#guard_msgs in
#check @subProof.certified.total

/-- The final argument of `shiftTyped` is hidden behind this function type. -/
abbrev ByteMap := UInt8 → UInt8

/-- A type parameter, a visible byte and the byte that enters through `ByteMap`. -/
def shiftTyped {_α : Type} (x : UInt8) : ByteMap := fun y => x + y

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shiftTyped

/-- The erased type still occupies exactly one C slot. The two inputs range over all
byte pairs, including the argument hidden behind the result alias. -/
example (α : Type) (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem shiftTyped.certified.program runtime shiftTyped.certified.function)
      (clightCallInputs shiftTyped.certified.program runtime fun a : UInt8 × UInt8 =>
        [CompCert.V318.Concrete.Value.long (CompCert.V318.Concrete.Runtime.taggedWord 0),
         scalarValue (.uint8 a.1), scalarValue (.uint8 a.2)])
      (clightOutputs shiftTyped.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => @shiftTyped α a.1 a.2) :=
  @shiftTyped.certified.total α runtime

/-- A named scalar type, as in `Lean.Level.Data`. -/
def Word := UInt32

/-- Both the input and output keep their source type. -/
def addWord (x : Word) : Word := UInt32.add x 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addWord

/-- At every runtime, compiled addition computes the Lean result on every word. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addWord.certified.program runtime addWord.certified.function)
      (clightCallInputs addWord.certified.program runtime fun x : Word =>
        [scalarValue (.uint32 x)])
      (clightOutputs addWord.certified.program runtime (fun y => scalarValue (.uint32 y))
        uint32Value_injective)
      addWord :=
  addWord.certified.total runtime

/-- The difference of two bytes, under a proof that the second is at most the first: the type of
the proof depends on `x` and `y`, so the erased parameter is not quantified outside the input. -/
def subBelow (x y : UInt8) (_h : y ≤ x) : UInt8 := x - y

-- `subBelow` is certified by compiler IR → C refinement without a `total`, and the reason of its callee route names
-- the proof parameter.
/--
info: the callee route: the type of the erased parameter _h depends on a parameter that is not erased
-/
#guard_msgs (drop warning, all) in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM
    (Tactic.Certify.certifyDeclaration ``subBelow).run
  Lean.setEnv saved
  match result with
  | .ok certified => Lean.logInfo m!"{certified.totalReason?.getD "a total"}"
  | .error rejection => Lean.logInfo m!"{rejection.phase}: {rejection.reason}"

/-- Two copies of a byte, under a proof of a proposition `p`: the result is not a scalar. -/
def toPair {p : Prop} (_h : p) (x : UInt8) : UInt8 × UInt8 := (x, x)

-- `toPair` has no `total`, and the reason of its callee route is the first one after the erased
-- parameters `p` and `_h`: the result type.
/--
info: the callee route: the result type UInt8 × UInt8 is not Bool, an unsigned integer type or an enumeration
-/
#guard_msgs (drop warning, all) in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM
    (Tactic.Certify.certifyDeclaration ``toPair).run
  Lean.setEnv saved
  match result with
  | .ok certified => Lean.logInfo m!"{certified.totalReason?.getD "a total"}"
  | .error rejection => Lean.logInfo m!"{rejection.phase}: {rejection.reason}"

end CertiLeanTest.Certify.TotalLevels
