/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Init.Data.Float.Model.Unpacked.Sign
import CertiLean.Tactic.Certify.Certify
import Std.Data.DTreeMap

/-!
# Tests for the recordings and certificates of imported declarations

Refusals of `recordImported`, `certifyImported` and `certilean` at a declaration of the
current module and at a theorem without compiled code; `certilean_record` at a declaration of an
imported module (`recordImported`, with the refusals of a theorem, an unknown name and a name of
another module) and of the current module; the source lookup `source?` in a fresh Lake
package; the comparison of compiled code `codeDifference?`; and `recordImportedFrom` on the source
of `Lean.Data.Name`, unchanged and with one edit that each comparison with the build refuses;
and the closed terms and simple ground values of a recording (`compilationOnly`).
-/

namespace CertiLean.Tactic.ImportedTests

open Lean Elab Command
open CertiLean.Tactic.Certify CertiLean.Tactic.Certify.Imported

/-! ## Refusals -/

/-- A declaration of this module, for the refusals below. -/
def localValue : UInt32 := 7

/-- error: record_imported: CertiLean.Tactic.ImportedTests.localValue is a declaration of this
module, not of an imported one (use certilean_record) -/
#guard_msgs in
#eval show CoreM Unit from discard (recordImported #[``localValue])

/-- The phase and reason of the rejection of `certifyImported f`, or `certified`, for the tests
below. -/
private def importedVerdict (f : Name) : TermElabM String := do
  match ← (certifyImported f).run with
  | .error rejection => return s!"{rejection.phase}: {rejection.reason}"
  | .ok _ => return "certified"

/-- info: "R (record): CertiLean.Tactic.ImportedTests.localValue is a declaration of this module,
not of an imported one (use certilean)" -/
#guard_msgs in
#eval importedVerdict ``localValue

/-- error: certilean: R (record): record_imported: Nat.add_comm has no compiled code in
Init.Data.Nat.Basic -/
#guard_msgs in
certilean Nat.add_comm

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.Model.UnpackedFloat.Sign.ctorIdx

example : Float.Model.UnpackedFloat.Sign.ctorIdx.certified.record.declarationNames[0]? =
    some ``Float.Model.UnpackedFloat.Sign.ctorIdx._impl := rfl

/-! ## `certilean_record` at imported and local declarations -/

/-- error: record_imported: Nat.add_comm has no compiled code in Init.Data.Nat.Basic -/
#guard_msgs in
certilean_record Nat.add_comm

/-- error: Unknown constant `CertiLean.Tactic.ImportedTests.missing` -/
#guard_msgs in
certilean_record CertiLean.Tactic.ImportedTests.missing

/-- error: record_imported: CertiLean.Tactic.ImportedTests.localValue is not a declaration of
Lean.Data.Name -/
#guard_msgs in
certilean_record Lean.Name.hashEx localValue

certilean_record Lean.Name.hashEx

/-- info: (`Lean.Data.Name, #[`Lean.Name.hashEx]) -/
#guard_msgs in
#eval (Lean.Name.hashEx.certified.record.moduleName, Lean.Name.hashEx.certified.record.declarationNames)

certilean_record localValue

/-- info: (`CertiLeanTest.Certify.Imported, #[`CertiLean.Tactic.ImportedTests.localValue]) -/
#guard_msgs in
#eval (localValue.certified.record.moduleName, localValue.certified.record.declarationNames)

/-! ## The source lookup in a Lake package

`source?` on the module `Probe.M` with the search path set to the build directory
`<root>/.lake/build/lib/lean` of a fresh directory `<root>` that holds `Probe/M.olean` there. -/

/-- The answer of `source? `Probe.M` when the search path is the build directory of a fresh
package root that holds `Probe/M.olean` and the empty files `files` (paths relative to the root):
the file found, `none`, or the error, with the root written `<root>`; for the tests below. -/
private def lookupAmong (files : List String) : IO String := do
  let root ← IO.FS.createTempDir
  let saved ← searchPathRef.get
  try
    for f in ".lake/build/lib/lean/Probe/M.olean" :: files do
      if let some parent := (root / f).parent then IO.FS.createDirAll parent
      IO.FS.writeFile (root / f) ""
    searchPathRef.set [root / ".lake" / "build" / "lib" / "lean"]
    let answer := match ← (source? `Probe.M).toBaseIO with
      | .ok (some path) => path.toString
      | .ok none => "none"
      | .error e => toString e
    return answer.replace root.toString "<root>"
  finally
    searchPathRef.set saved
    IO.FS.removeDirAll root

/-- info: "<root>/Probe/M.lean" -/
#guard_msgs in
#eval lookupAmong ["Probe/M.lean", "src/Probe/N.lean", "a/b/Probe/M.lean"]

/-- info: "<root>/tests/Probe/M.lean" -/
#guard_msgs in
#eval lookupAmong ["tests/Probe/M.lean", ".hidden/Probe/M.lean", ".lake/Probe/M.lean"]

/-- info: "none" -/
#guard_msgs in
#eval lookupAmong ["a/b/Probe/M.lean", "tests/M.lean"]

/-- info: "record_imported: several source files of Probe.M in the package at <root>: Probe/M.lean,
src/Probe/M.lean, tests/Probe/M.lean" -/
#guard_msgs in
#eval lookupAmong ["tests/Probe/M.lean", "Probe/M.lean", "src/Probe/M.lean"]

/-! ## The comparison of compiled code -/

/-- The IR definition `f (x_p : obj) : obj := body`, for the tests below. -/
private def definition (f : Name) (p : Nat) (body : IR.FnBody) : IR.Decl :=
  (IR.mkDummyExternDecl f #[{ x := ⟨p⟩, borrow := false, ty := .object }] .object).updateBody! body

/-- The IR body `let x_v : obj := e; ret x_v`, for the tests below. -/
private def returning (v : Nat) (e : IR.Expr) : IR.FnBody :=
  .vdecl ⟨v⟩ .object e (.ret (.var ⟨v⟩))

/-- The lookup that finds each of the IR declarations `ds` under its name, for the tests below. -/
private def lookup (ds : List IR.Decl) (n : Name) : Option IR.Decl :=
  ds.find? (·.name == n)

/-- info: some `f -/
#guard_msgs in
#eval codeDifference? #[`f] (lookup [definition `f 1 (returning 2 (.lit (.num 1)))])
  (lookup [definition `f 1 (returning 2 (.lit (.num 2)))])

/-- info: some `f -/
#guard_msgs in
#eval codeDifference? #[`f] (lookup [definition `f 1 (returning 2 (.fap `g #[.var ⟨1⟩]))])
  (lookup [definition `f 1 (returning 2 (.fap `h #[.var ⟨1⟩]))])

/-- info: some `f._boxed -/
#guard_msgs in
#eval codeDifference? #[`f]
  (lookup [definition `f 1 (returning 2 (.lit (.num 1))),
    definition `f._boxed 1 (returning 2 (.fap `f #[.var ⟨1⟩]))])
  (lookup [definition `f 1 (returning 2 (.lit (.num 1)))])

/-- info: none -/
#guard_msgs in
#eval codeDifference? #[`f] (lookup [definition `f 1 (returning 2 (.fap `g #[.var ⟨1⟩]))])
  (lookup [definition `f 5 (returning 7 (.fap `g #[.var ⟨5⟩]))])

/-! ## The whole check on edited sources

The source of `Lean.Data.Name`, whose `Lean.Name.hashEx : Name → UInt64` is exported as
`lean_name_hash_exported`, with one edit. -/

/-- The names of the recording `recordImportedFrom` computes at `Lean.Name.hashEx` from the
source of `Lean.Data.Name` with its one occurrence of `old` replaced by `new`, for the tests
below. -/
private def hashExWith (old new : String) : CoreM (Array Name) := do
  let some file ← source? `Lean.Data.Name | throwError "no source of Lean.Data.Name"
  let input ← IO.FS.readFile file
  unless (input.splitOn old).length == 2 do throwError "{old} does not occur once"
  return (← recordImportedFrom #[``Lean.Name.hashEx] "Lean/Data/Name.lean"
    (input.replace old new)).declarationNames

/-- info: #[`Lean.Name.hashEx] -/
#guard_msgs in
#eval hashExWith "lean_name_hash_exported" "lean_name_hash_exported"

/-- error: record_imported: the emitter's environment answers of Lean/Data/Name.lean differ from
those of Lean.Data.Name at exportName? Lean.Name.hashEx -/
#guard_msgs in
#eval hashExWith "lean_name_hash_exported" "lean_name_hash_renamed"

/-- error: record_imported: Lean.Name.hashEx of Lean/Data/Name.lean is not the Lean.Name.hashEx of
Lean.Data.Name -/
#guard_msgs in
#eval hashExWith "UInt64 :=\n  Name.hash\n" "UInt64 :=\n  fun n => n.hash + 1\n"

/-! ## Closed terms and simple ground values

The compiled code of `Std.DTreeMap.Internal.Impl.maxKey!` reads its panic message from a closed
term. No build file stores which declarations are closed terms or simple ground values, so the
recording takes these answers at the declarations whose kernel declaration and compiled code it
compares with the build, and an answer at any other name is a difference. -/

-- The recording of `Std.DTreeMap.Internal.Impl.maxKey!` succeeds; its closed-term answers are
-- all at compared declarations, and with no compared declaration `compilationOnly` lists them.
#guard_msgs in
#eval show CoreM Unit from do
  let r ← recordImported #[``Std.DTreeMap.Internal.Impl.maxKey!]
  let compared := r.declarationNames ++ r.localDeclarations.map (·.name)
  unless (compilationOnly compared r.environment).1.isEmpty do
    throwError "an answer outside the compared declarations"
  let outside := (compilationOnly #[] r.environment).1
  unless outside.any (·.startsWith "isClosedTermName ") do
    throwError "no closed term recorded: {outside}"

end CertiLean.Tactic.ImportedTests
