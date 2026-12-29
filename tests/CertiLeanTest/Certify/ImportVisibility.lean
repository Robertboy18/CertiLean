/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all CertiLean.Tactic.Certify.Certify

/-! # A module client with only the public signature of an imported definition -/

namespace CertiLeanTest.Certify.ImportVisibility

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.IR.Decl.isExtern

example := @Lean.IR.Decl.isExtern.certified.refines

open Lean CertiLean.Tactic.Certify.Imported

/-- Keep the signature of the declaration and replace its body only in memory. -/
private meta def changed (replacement : String) : CoreM Unit := do
  let some path ← source? `Lean.Compiler.IR.Basic | throwError "missing source"
  let text ← IO.FS.readFile path
  let old := "def isExtern : Decl → Bool\n  | .extern .. => true"
  unless (text.splitOn old).length == 2 do throwError "unexpected Lean source"
  let value := "def isExtern : Decl → Bool\n  | .extern .. => " ++ replacement
  discard <| recordImportedFrom #[``Lean.IR.Decl.isExtern] "Basic.lean" (text.replace old value)

/-- error: record_imported: Lean.IR.Decl.isExtern of Basic.lean is not the Lean.IR.Decl.isExtern of
Lean.Compiler.IR.Basic -/
#guard_msgs in
#eval changed "false"

-- Even a beta-redex that the compiler can erase changes the kernel value.
/-- error: record_imported: Lean.IR.Decl.isExtern of Basic.lean is not the Lean.IR.Decl.isExtern of
Lean.Compiler.IR.Basic -/
#guard_msgs in
#eval changed "(fun x => x) true"

end CertiLeanTest.Certify.ImportVisibility
