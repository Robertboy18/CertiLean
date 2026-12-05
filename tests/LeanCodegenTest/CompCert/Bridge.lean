/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenCertify.Bridge
import LeanCodegenTest.Codegen.Forged

/-!
# Tests of the checks of `lake exe certify --bridge`

`LeanCodegenCertify.Bridge.disagreement?` on closures of one constant named like an imported one
(a conflicting certificate is refused by name): the definition
`LeanCodegen.Tactic.Axioms.defaultAllowed` with another value, and the theorem `Nat.add_zero` with
another proof and with another statement, are refused, each with its name, its module and what
differs; the imported constants themselves, and a constant that the environment lacks, pass.
`axiomViolation?` names the axiom `LeanCodegen.Tactic.ForgedTests.bogus` of the forged return
theorem `assumed.codegen.returns` of `LeanCodegenTest.Codegen.Forged` and passes
`source.codegen.returns`, which certify generated. The steps of `add` (the run at every
argument from the total): `totalArguments` reads the argument type, the encoding of the arguments
and the function off the total `source.codegen.total` and refuses a total at one runtime interface;
`wordOf` gives the word of a `UInt32` and a `Bool` result at an `int` return type, the low 32
bits of a `UInt64` result at a `long` one and of the tagged word of a `Nat` result at a pointer
one, and refuses a `UInt64` result at an `int` return type and a `Float` result;
`scalarOfRelation` gives the scalar `.uint64 (taggedWord n)` of `MemRep.nat.holds Memory.empty`
and `.uint32 b` of `v = .int b` with a proof of the premise `value` of its type, and refuses a
relation that pins no Clight value; `pointOf` gives the Lean value of a request's arguments on
`shade`, refuses a byte that is no constructor of the enumeration and arguments of another type
than the total's. `run`: a run that fails at the environment step, or whose write fails after it
wrote part of the temporary file, leaves no bridge module of an earlier run and no temporary file;
`tagOf` gives two names that differ only in punctuation two tags. The checks are `#guard_msgs`
tests, evaluated when this module is elaborated; the end-to-end regressions (a stale `.olean`, a forged
certificate, rejected requests) are `audit/bridge/certify/tests/run.sh`.
-/

namespace LeanCodegenTest.CertifyBridge

open Lean Elab LeanCodegenCertify.Bridge

/-- The closure that holds the one constant `info`. -/
def single (info : ConstantInfo) : Std.HashMap Name ConstantInfo :=
  ({} : Std.HashMap Name ConstantInfo).insert info.name info

/-- The constant `name` of the environment. -/
def constant (name : Name) : CoreM ConstantInfo := do
  let some info := (← getEnv).find? name | throwError "{name} is not a constant"
  return info

/-- info: none -/
#guard_msgs in
#eval show CoreM _ from do
  return disagreement? (← getEnv) (single (← constant ``LeanCodegen.Tactic.Axioms.defaultAllowed))

/-- info: none -/
#guard_msgs in
#eval show CoreM _ from do
  return disagreement? (← getEnv) (single (← constant ``Nat.add_zero))

/-- info: none -/
#guard_msgs in
#eval show CoreM _ from do
  let .defnInfo definition ← constant ``LeanCodegen.Tactic.Axioms.defaultAllowed
    | throwError "not a definition"
  return disagreement? (← getEnv)
    (single (.defnInfo { definition with name := `LeanCodegenTest.CertifyBridge.absent }))

/--
info: some
  "1 of the 1 constants of the certifying environment that the certificates depend on are not the constants of the bridge environment under their names, the first LeanCodegen.Tactic.Axioms.defaultAllowed (imported from LeanCodegen.Tactic.Axioms): the kinds or the values differ"
-/
#guard_msgs in
#eval show CoreM _ from do
  let .defnInfo definition ← constant ``LeanCodegen.Tactic.Axioms.defaultAllowed
    | throwError "not a definition"
  return disagreement? (← getEnv)
    (single (.defnInfo { definition with value := mkApp (mkConst ``List.nil [0]) (mkConst ``Name) }))

/--
info: some
  "1 of the 1 constants of the certifying environment that the certificates depend on are not the constants of the bridge environment under their names, the first Nat.add_zero (imported from Init.Core): the proofs differ"
-/
#guard_msgs in
#eval show CoreM _ from do
  let .thmInfo theorem_ ← constant ``Nat.add_zero | throwError "not a theorem"
  return disagreement? (← getEnv)
    (single (.thmInfo { theorem_ with value := mkConst ``Nat.zero_add }))

/-- info: none -/
#guard_msgs in
#eval show CoreM _ from do
  let .thmInfo theorem_ ← constant ``Nat.add_zero | throwError "not a theorem"
  return disagreement? (← getEnv)
    (single (.thmInfo { theorem_ with value := mkConst ``Nat.zero_add })) (proofs := false)

/--
info: some
  "1 of the 1 constants of the certifying environment that the certificates depend on are not the constants of the bridge environment under their names, the first Nat.add_zero (imported from Init.Core): the types differ"
-/
#guard_msgs in
#eval show CoreM _ from do
  let .thmInfo theorem_ ← constant ``Nat.add_zero | throwError "not a theorem"
  let .thmInfo other ← constant ``Nat.zero_add | throwError "not a theorem"
  return disagreement? (← getEnv) (single (.thmInfo { theorem_ with type := other.type }))

/-- info: none -/
#guard_msgs in
#eval axiomViolation? #[``LeanCodegen.Tactic.ForgedTests.source.codegen.returns]

/--
info: some
  "bridge declarations depend on axioms outside [propext, Classical.choice, Quot.sound]: LeanCodegen.Tactic.ForgedTests.assumed.codegen.returns: LeanCodegen.Tactic.ForgedTests.bogus"
-/
#guard_msgs in
#eval axiomViolation? #[``LeanCodegen.Tactic.ForgedTests.source.codegen.returns,
  ``LeanCodegen.Tactic.ForgedTests.assumed.codegen.returns]

/-- An enumeration of two constructors, for the tests of `pointOf`. -/
inductive Shade where
  | light
  | dark

/-- A function of an enumeration and a word, for the tests of `pointOf`. -/
def shade (s : Shade) (x : UInt32) : UInt32 :=
  match s with
  | .light => x + 1
  | .dark => 7

/-- `pointOf` for the call of `shade` on the byte `byte` and the word 5, at the argument type
`argument`: the point, or why it is refused (an argument that is no value of the parameter, or
arguments of another type than the total's). -/
def pointAt (byte : Nat) (argument : Expr) : MetaM String := do
  let request : Request := { function := ``shade, arguments := [(.uint8, byte), (.uint32, 5)] }
  try
    return s!"point {← Meta.ppExpr (← pointOf request argument)}"
  catch error =>
    let message ← error.toMessageData.toString
    let has (part : String) := (message.splitOn part).length > 1
    if has "is the byte 2, and LeanCodegenTest.CertifyBridge.Shade has 2 constructors" then
      return "refused: the byte 2 is no constructor of Shade"
    if has "and LeanCodegenTest.CertifyBridge.shade.codegen.total takes a UInt32 × UInt32" then
      return "refused: the arguments are no UInt32 × UInt32"
    return s!"unexpected: {message}"

/-- The type `Shade × UInt32` of the arguments of `shade`, and `UInt32 × UInt32`. -/
def shadeArgument (first : Expr := mkConst ``Shade) : MetaM Expr :=
  Meta.mkAppM ``Prod #[first, mkConst ``UInt32]

/-- info: "point (Shade.light, 5)" -/
#guard_msgs in
#eval do pointAt 0 (← shadeArgument)

/-- info: "point (Shade.dark, 5)" -/
#guard_msgs in
#eval do pointAt 1 (← shadeArgument)

/-- info: "refused: the byte 2 is no constructor of Shade" -/
#guard_msgs in
#eval do pointAt 2 (← shadeArgument)

/-- info: "refused: the arguments are no UInt32 × UInt32" -/
#guard_msgs in
#eval do pointAt 0 (← shadeArgument (mkConst ``UInt32))

/-- The Clight type `.int size signedness noAttr`, `.long signedness noAttr` (`size` none) or
`.float .f64 noAttr` (`float`). -/
def clightType (size : Option Name) (signedness : Name) (float : Bool := false) : Expr :=
  let attr := mkConst ``LeanCodegen.CompCert.V318.Clight.noAttr
  if float then
    mkApp2 (mkConst ``LeanCodegen.CompCert.V318.Clight.CType.float)
      (mkConst ``LeanCodegen.CompCert.V318.Clight.FloatSize.f64) attr
  else match size with
    | some size => mkApp3 (mkConst ``LeanCodegen.CompCert.V318.Clight.CType.int) (mkConst size)
        (mkConst signedness) attr
    | none => mkApp2 (mkConst ``LeanCodegen.CompCert.V318.Clight.CType.long) (mkConst signedness)
        attr

/-- `wordOf` at the result type `result`, the encoding `fun b => Scalar.<row> (convert b)` and
the C return type `returnType`: the word, or the reason it is refused. -/
def wordAt (result : Name) (row : Name) (returnType : Expr) (convert : Expr → MetaM Expr := pure) :
    MetaM String := do
  let res ← Meta.withLocalDeclD `b (mkConst result) fun b => do
    Meta.mkLambdaFVars #[b] (mkApp (mkConst row) (← convert b))
  try
    return s!"word {← Meta.ppExpr (← wordOf (mkConst result) res returnType)}"
  catch error =>
    let message ← error.toMessageData.toString
    if (message.splitOn "neither a 32-bit integer at an int type nor a 64-bit integer").length > 1
    then
      return "refused: neither a 32-bit integer at an int type nor a 64-bit one at a long type"
    return s!"unexpected: {message}"

open LeanCodegen.CompCert.V318.Clight in
/-- info: "word fun b => b" -/
#guard_msgs in
#eval wordAt ``UInt32 ``LeanCodegen.Runtime.Scalar.uint32
  (clightType (some ``IntSize.i32) ``Signedness.unsigned)

open LeanCodegen.CompCert.V318.Clight in
/-- info: "word fun b => b.toUInt8.toUInt32" -/
#guard_msgs in
#eval wordAt ``Bool ``LeanCodegen.Runtime.Scalar.uint8
  (clightType (some ``IntSize.i8) ``Signedness.unsigned) fun b => Meta.mkAppM ``Bool.toUInt8 #[b]

open LeanCodegen.CompCert.V318.Clight in
/-- info: "word fun b => LeanCodegen.CompCert.V318.Concrete.Word64.toInt IntSize.i32 Signedness.signed b" -/
#guard_msgs in
#eval wordAt ``UInt64 ``LeanCodegen.Runtime.Scalar.uint64 (clightType none ``Signedness.unsigned)

open LeanCodegen.CompCert.V318.Clight in
/-- info: "refused: neither a 32-bit integer at an int type nor a 64-bit one at a long type" -/
#guard_msgs in
#eval wordAt ``UInt64 ``LeanCodegen.Runtime.Scalar.uint64
  (clightType (some ``IntSize.i32) ``Signedness.unsigned)

open LeanCodegen.CompCert.V318.Clight in
/-- info: "refused: neither a 32-bit integer at an int type nor a 64-bit one at a long type" -/
#guard_msgs in
#eval wordAt ``Float ``LeanCodegen.Runtime.Scalar.floatBits
  (clightType none ``Signedness.signed (float := true)) fun b => Meta.mkAppM ``Float.toBits #[b]

open LeanCodegen.CompCert.V318.Clight in
/--
info: "word fun b =>\n  LeanCodegen.CompCert.V318.Concrete.Word64.toInt IntSize.i32 Signedness.signed\n    (LeanCodegen.CompCert.V318.Concrete.Runtime.taggedWord b)"
-/
#guard_msgs in
#eval wordAt ``Nat ``LeanCodegen.Runtime.Scalar.uint64
  (mkApp2 (mkConst ``CType.pointer) (mkConst ``CType.void) (mkConst ``noAttr)) fun b =>
    Meta.mkAppM ``LeanCodegen.CompCert.V318.Concrete.Runtime.taggedWord #[b]

/-- `scalarOfRelation` at the result type `result` and the relation `Rep`: the scalar `res` and
whether the proof of `value` has the type `∀ b v, Rep b v → v = scalarValue (res b)` (`isDefEq`,
then `Meta.check`), or the reason it is refused. -/
def relationAt (result Rep : Expr) : MetaM String := do
  try
    let (res, value) ← scalarOfRelation result Rep
    Meta.check value
    let expected ← Meta.withLocalDeclD `b result fun b =>
      Meta.withLocalDeclD `v (mkConst ``LeanCodegen.CompCert.V318.Concrete.Value) fun v => do
        let equation ← Meta.mkEq v
          (mkApp (mkConst ``LeanCodegen.EndToEnd.scalarValue) (res.beta #[b]))
        Meta.withLocalDeclD `h (mkApp2 Rep b v) fun h => Meta.mkForallFVars #[b, v, h] equation
    let checked ← Meta.isDefEq (← Meta.inferType value) expected
    return s!"res {← Meta.ppExpr res}, value {if checked then "checked" else "not checked"}"
  catch error =>
    let message ← error.toMessageData.toString
    if (message.splitOn "not to one Clight value of a scalar").length > 1 then
      return "refused: not one Clight value of a scalar"
    return s!"unexpected: {message}"

/--
info: "res fun b => LeanCodegen.Runtime.Scalar.uint64 (LeanCodegen.CompCert.V318.Concrete.Runtime.taggedWord b), value checked"
-/
#guard_msgs in
#eval do
  relationAt (mkConst ``Nat) (← Meta.mkAppM ``LeanCodegen.Source.Claim.MemRep.holds
    #[mkConst ``LeanCodegen.Source.Claim.MemRep.nat,
      mkConst ``LeanCodegen.CompCert.V318.Concrete.Memory.empty])

/-- info: "res fun b => LeanCodegen.Runtime.Scalar.uint32 b, value checked" -/
#guard_msgs in
#eval do
  relationAt (mkConst ``UInt32) (← Meta.withLocalDeclD `b (mkConst ``UInt32) fun b =>
    Meta.withLocalDeclD `v (mkConst ``LeanCodegen.CompCert.V318.Concrete.Value) fun v => do
      Meta.mkLambdaFVars #[b, v] (← Meta.mkEq v
        (mkApp (mkConst ``LeanCodegen.CompCert.V318.Concrete.Value.int) b)))

/-- info: "refused: not one Clight value of a scalar" -/
#guard_msgs in
#eval do
  relationAt (mkConst ``Nat) (← Meta.withLocalDeclD `b (mkConst ``Nat) fun b =>
    Meta.withLocalDeclD `v (mkConst ``LeanCodegen.CompCert.V318.Concrete.Value) fun v => do
      Meta.mkLambdaFVars #[b, v] (mkConst ``True))

/-- `totalArguments` at the type of the total `source.codegen.total` that `certify_codegen`
generated (`LeanCodegenTest.Codegen.Forged`), and under its binder `runtime` (a total at one
runtime interface): the argument type, the encoding of the arguments and the function, or the
reason it is refused. -/
def totalAt (atOne : Bool) : MetaM String := do
  let total ← getConstInfo ``LeanCodegen.Tactic.ForgedTests.source.codegen.total
  let show_ (type : Expr) : MetaM String := do
    try
      let parts ← totalArguments ``LeanCodegen.Tactic.ForgedTests.source type
      return s!"A := {← Meta.ppExpr parts[0]!}, enc := {← Meta.ppExpr parts[4]!}, \
        f := {← Meta.ppExpr parts[7]!}"
    catch error =>
      let message ← error.toMessageData.toString
      if (message.splitOn "is not a total at every runtime interface").length > 1 then
        return "refused: not a total at every runtime interface"
      return s!"unexpected: {message}"
  if atOne then Meta.forallTelescope total.type fun _ body => show_ body else show_ total.type

/--
info: "A := UInt32, enc := fun a => [LeanCodegen.Runtime.Scalar.uint32 a], f := fun a => LeanCodegen.Tactic.ForgedTests.source a"
-/
#guard_msgs in
#eval totalAt false

/-- info: "refused: not a total at every runtime interface" -/
#guard_msgs in
#eval totalAt true

/-- The directory of the output tests below (relative to the directory Lean runs in). -/
def outputDirectory : System.FilePath := "build/bridge/certify/tests/unit"

/-- A writer that stands for `writeModule`: it writes the text `module`. -/
def writeText (_ : Environment) (file : System.FilePath) : IO Unit :=
  IO.FS.writeFile file "module"

/-- A writer that fails after it wrote part of its file (an injected write failure). -/
def writePart (_ : Environment) (file : System.FilePath) : IO Unit := do
  IO.FS.writeFile file "part"
  throw (IO.userError "injected write failure")

/-- `Bridge.run` with no request for the module `BridgeUnit`, the environments `bridgeEnv` and
`writeEnv` and the writer `write`, after `invalidate` as certify's `main` calls it (`run` itself
removes no module): its exit code, whether the bridge module is at `outputPath`
afterwards, and whether this run's temporary file is at `partPath`; what `run` prints is
dropped. -/
def runOutput (bridgeEnv writeEnv : Except String Environment)
    (write : Environment → System.FilePath → IO Unit) : IO (UInt32 × Bool × Bool) := do
  let context : LeanCodegenCertify.Context := { fileName := "", fileMap := default, options := {} }
  invalidate outputDirectory `BridgeUnit
  let (_, code) ← IO.FS.withIsolatedStreams
    (run context bridgeEnv writeEnv (fun _ => {}) (fun _ => none) `BridgeUnit #[] outputDirectory
      write)
  return (code, ← (outputPath outputDirectory `BridgeUnit).pathExists,
    ← (partPath outputDirectory `BridgeUnit).pathExists)

/-! The output of an earlier run is removed before any step can fail
(`invalidate`, which certify's `main` calls before `run`), and `run` writes
through a temporary file of its own. A run that writes the module (exit 0, the module there),
then a run that fails at the environment step, then one that writes again, then one whose write
fails after it wrote part of the temporary file: each failed run exits 1 and leaves neither the
module nor the temporary file. -/

/-- info: [(0, true, false), (1, false, false), (0, true, false), (1, false, false)] -/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  if ← outputDirectory.pathExists then IO.FS.removeDirAll outputDirectory
  let outcomes := [← runOutput (.ok env) (.ok env) writeText,
    ← runOutput (.error "no environment") (.ok env) writeText,
    ← runOutput (.ok env) (.ok env) writeText,
    ← runOutput (.ok env) (.ok env) writePart]
  IO.FS.removeDirAll outputDirectory
  return outcomes

/-! Two module names that differ only in punctuation have two tags, so two output files. -/

/-- info: ("A_2e_B_5f_C", "A_5f_B_2e_C") -/
#guard_msgs in
#eval (tagOf `A.B_C, tagOf `A_B.C)

/-! The axioms of the two theorems that `certify --bridge` applies (`Bridge.add`, by `mkConst`, so
the gate counts them as used at elaboration time only): audit/Axioms.lean imports no module of
`lake build certify`, so they are checked here. The `named` form prints the declarations
the names resolved to. -/

#assert_axioms named LeanCodegenCertify.entry_runs_of_total LeanCodegenCertify.entry_runs_of_value_total

end LeanCodegenTest.CertifyBridge
