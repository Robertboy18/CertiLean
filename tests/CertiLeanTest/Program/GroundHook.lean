/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the ground route as a verdict

`certilean` on a simple ground declaration runs the ground route first
(`Tactic.Certify.groundVerdict?`): `certilean pair` certifies `pair` with
`pair.certified.groundRefines` (`ToClight.GroundRefines`, fragment `groundConstant`): in the initial
memory of the program reconstructed from the recording, the global of `pair` points to a static
object graph that represents the value that every run of the body of `pair` in the closed source
semantics of the recording returns; it adds no `pair.certified.ground`, whose memory fact
`pair.certified.groundRefines` proves itself. On an array constant, whose body builds the array with
`Array.mkEmpty` and `Array.push`, `ToClight.groundOf?` reads the array (`ToClight.groundPushes?`),
so `certilean numbers` certifies `numbers` with `numbers.certified.groundRefines` as well. On
a closure-valued instance, the route reads the closure and also adds
`instAddPoint.certified.groundFunctions`: the globals of the end-to-end claims of every input of the
recording give the function of the closure its arity (`ToClight.FunctionsAgree`), the premise of
`instAddPoint.certified.groundRefines` for a value with closures; the verdict certifies it with
`instAddPoint.certified.groundClaim` (`Closing.GroundClaim`): that refinement at every `globals`,
and the agreement at those globals.
On a `Name` literal, whose body calls `Lean.Name.mkStr2`, `ToClight.groundOf?` reads the name
(`ToClight.nameCall?`), so `certilean label` certifies `label` with
`label.certified.groundRefines` over the source model's calls that build a `Name`
(`ToClight.NameCall`); so are `unicode`, whose string has non-ASCII characters, and
`numbered`, a name with a number component, and the `Lean.ParserDescr` of the syntax
`groundKeyword`, whose names, strings and numbers the reader reads, and of `groundIfLet`, a copy
of the `if let` term syntax of `Init.Notation` with other tokens, whose description has 79
constructor applications, strings and name components, within the default heartbeat limit of
the command. On a byte array constant, whose body pushes boxed `UInt8` literals on an empty array
and calls `ByteArray.mk` on it, `ToClight.groundOf?` reads the byte array, the source model's step
of `ByteArray.mk` (`Source.Model.ByteArrayMkStep`) allocates it, and the C reader reads the static
byte array object, so `certilean bytes` certifies `bytes` with `bytes.certified.groundRefines`.
On an array of `UInt64`, whose body pushes reads of constants (the compiler moves each box of a
`UInt64` literal, which allocates, into a constant of its own), `ToClight.groundPushes?` reads each
pushed constant as its ground value in the table of the program's constants, so
`certilean words` certifies `words` as well; without that table the reader reads no value
from the body of the array. On a structure constant with an empty byte array field (as
`ByteSlice.empty`), the compiler moves the empty array into a constant and the `ByteArray.mk` of a
read of it into another; `ToClight.groundRead?` reads that `ByteArray.mk` as a fresh byte array
(the source model's read of a constant allocates its value), so the table of the program's
constants has the byte array and `certilean emptySpan` certifies `emptySpan`.
On a closure whose function calls `UInt16.ofBitVec` (`instModn16`, the shape of
`instHModUInt16Nat`), the lowered definitions define a declaration of the header (`lean_dec`), so
the route assembles the program against the header without the declarations that the lowered
definitions define (`Evaluation.DefinedChecks`, `Evaluation.Valid.definedCertificate`), and
`certilean instModn16` certifies `instModn16`.
-/

namespace CertiLeanTest.Program.GroundHook

open CertiLean.EmitC.ToClight (GroundRefines groundOf? groundTable)

/-- A pair constant, a simple ground declaration: the C file has no function for it. -/
def pair : Nat × Nat := (1, 2)

/-- An array constant, a simple ground declaration whose body calls `Array.mkEmpty` and
`Array.push`. -/
def numbers : Array Nat := #[1, 2]

/-- A point with two natural-number coordinates. -/
structure Point where
  x : Nat
  y : Nat

/-- A closure-valued instance, a simple ground declaration whose global points to a static
closure. -/
instance instAddPoint : Add Point := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩

/-- A `Name` literal, a simple ground declaration whose body calls `Lean.Name.mkStr2`. -/
def label : Lean.Name := `ground.label

/-- A `Name` literal with a string of non-ASCII characters (the hash reads its UTF-8 bytes). -/
def unicode : Lean.Name := `ground.«ünï€»

/-- A `Name` with a number component. -/
def numbered : Lean.Name := .num `ground 7

/-- A syntax declaration: its `Lean.ParserDescr` is a simple ground declaration, a constructor
graph of names, strings and boxed numbers. -/
syntax (name := groundKeyword) "ground_keyword" : term

/-- A larger syntax declaration, the `if let` term syntax of `Init.Notation` with other tokens. -/
syntax (name := groundIfLet)
  ppRealGroup(ppRealFill(ppIndent("gif " "glet " term " := " term " gthen") ppSpace term)
    ppDedent(ppSpace) ppRealFill("gelse " term)) : term

/-- A byte array constant, a simple ground declaration whose body calls `Array.mkEmpty`,
`Array.push` and `ByteArray.mk`. -/
def bytes : ByteArray := ⟨#[1, 2, 255]⟩

/-- An array of `UInt64`, whose elements are boxes that allocate. -/
def words : Array UInt64 := #[1, 2]

/-- A byte array with a start position (as `ByteSlice`). -/
structure ByteSpan where
  data : ByteArray
  start : Nat

/-- A span of the empty byte array (as `ByteSlice.empty`). -/
def emptySpan : ByteSpan := ⟨ByteArray.mk #[], 0⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pair

/-! The verdict adds `pair.certified.groundRefines` and no `pair.certified.ground`. -/

run_meta do
  let env ← Lean.getEnv
  unless env.contains ``pair.certified.groundRefines &&
      !env.contains `CertiLeanTest.Program.GroundHook.pair.certified.ground do
    throwError "certilean pair: pair.certified.groundRefines is missing or \
      pair.certified.ground exists"

/-- The statement of `pair.certified.groundRefines`, the certificate of `certilean pair`. -/
example (globals : CertiLean.GlobalInfo) :
    GroundRefines pair.certified.groundCertificate.program
      "lp_certiLean_CertiLeanTest_Program_GroundHook_pair" globals
      pair.certified.record.localDeclarations.toList ``pair :=
  pair.certified.groundRefines globals

-- The decoder reads both fields of this exact global in the program's initial memory.
open CertiLean.EndToEnd.Cached in
example : StaticResult pair.certified.groundCertificate.program
    "lp_certiLean_CertiLeanTest_Program_GroundHook_pair" (onTag 0 false
      (withField (withField (build (@Prod.mk Nat Nat)) 0 nat) 1 nat)
      (noTag (Nat × Nat)) []) pair :=
  pair.certified.groundDecoded

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean numbers

/-- The statement of `numbers.certified.groundRefines`, the certificate of
`certilean numbers`. -/
example (globals : CertiLean.GlobalInfo) :
    GroundRefines numbers.certified.groundCertificate.program
      "lp_certiLean_CertiLeanTest_Program_GroundHook_numbers" globals
      numbers.certified.record.localDeclarations.toList ``numbers :=
  numbers.certified.groundRefines globals

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instAddPoint

/-! The verdict on the closure adds `instAddPoint.certified.groundRefines`,
`instAddPoint.certified.groundFunctions` and `instAddPoint.certified.groundClaim`, the claim that it
reports. -/
run_meta do
  let env ← Lean.getEnv
  if env.contains `CertiLeanTest.Program.GroundHook.instAddPoint.certified.groundDecoded then
    throwError "a closure layout alone does not establish its behavior"
  unless env.contains ``instAddPoint.certified.groundRefines &&
      env.contains ``instAddPoint.certified.groundFunctions do
    throwError "certilean instAddPoint: instAddPoint.certified.groundRefines or \
      instAddPoint.certified.groundFunctions is missing"
  unless (env.find? ``instAddPoint.certified.groundClaim).any
      (·.type.isAppOf ``CertiLean.EndToEnd.Closing.GroundClaim) do
    throwError "certilean instAddPoint: instAddPoint.certified.groundClaim is missing or is \
      not a Closing.GroundClaim"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean label

run_meta do
  unless (← Lean.getEnv).contains ``label.certified.groundRefines do
    throwError "certilean label: label.certified.groundRefines is missing"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean unicode

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean numbered

run_meta do
  let env ← Lean.getEnv
  unless env.contains ``unicode.certified.groundRefines &&
      env.contains ``numbered.certified.groundRefines do
    throwError "certilean unicode, numbered: a groundRefines is missing"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean groundKeyword

run_meta do
  unless (← Lean.getEnv).contains ``groundKeyword.certified.groundRefines do
    throwError "certilean groundKeyword: groundKeyword.certified.groundRefines is missing"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean groundIfLet

run_meta do
  unless (← Lean.getEnv).contains ``groundIfLet.certified.groundRefines do
    throwError "certilean groundIfLet: groundIfLet.certified.groundRefines is missing"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean bytes

run_meta do
  unless (← Lean.getEnv).contains ``bytes.certified.groundRefines do
    throwError "certilean bytes: bytes.certified.groundRefines is missing"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean words

run_meta do
  unless (← Lean.getEnv).contains ``words.certified.groundRefines do
    throwError "certilean words: words.certified.groundRefines is missing"

/-- The table of the constants of the recording (`ToClight.groundTable`) gives the closed term of
`words`, the array, its ground value. -/
example : ((groundTable words.certified.record.localDeclarations.toList).lookup
    `CertiLeanTest.Program.GroundHook.words._closed_0).isSome := by
  decide +kernel

/-- Without the ground values of the constants (`refs := fun _ => none`), `ToClight.groundOf?` reads
no value from the body of the closed term of `words`, which pushes reads of the constants that box
`1` and `2`: a constant read between the pushes is read only through the ground values of the
constants before it. -/
example : (words.certified.record.localDeclarations.toList.find?
    (·.name == `CertiLeanTest.Program.GroundHook.words._closed_0)).any (fun declaration =>
      match declaration.value with
      | .code body => (groundOf? (fun _ => none) (fun _ => none) [] body).isNone
      | .extern _ => false) := by
  decide +kernel

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean emptySpan

run_meta do
  unless (← Lean.getEnv).contains ``emptySpan.certified.groundRefines do
    throwError "certilean emptySpan: emptySpan.certified.groundRefines is missing"

/-- The table of the constants of the recording of `emptySpan` gives the closed term
`emptySpan._closed_1`, the `ByteArray.mk` of a read of the closed term `emptySpan._closed_0` (the
empty array), its ground value. -/
example : ((groundTable emptySpan.certified.record.localDeclarations.toList).lookup
    `CertiLeanTest.Program.GroundHook.emptySpan._closed_1).isSome := by
  decide +kernel

/-- A copy of `UInt16.modn`. -/
protected def modn16 (a : UInt16) (n : Nat) : UInt16 := ⟨Fin.modn a.toFin n⟩

/-- Its closure, as `instHModUInt16Nat`: the function of the closure calls `UInt16.ofBitVec`, whose
C function calls the external `lean_dec` of the header. -/
@[instance_reducible] def instModn16 : HMod UInt16 Nat UInt16 := ⟨GroundHook.modn16⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean instModn16

run_meta do
  unless (← Lean.getEnv).contains ``instModn16.certified.groundRefines do
    throwError "certilean instModn16: instModn16.certified.groundRefines is missing"

end CertiLeanTest.Program.GroundHook
