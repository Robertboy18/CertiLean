/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Certify

/-!
# An ambiguous identifier named like an imported private declaration

`CertiLean.resolveConst` takes the private declaration of an imported module only when ordinary
resolution has no candidate. One test: the private declaration
`Lean.Elab.Command.findSuffixWithPrefix` of one imported module (`Lean.Elab.BuiltinCommand`) and
two public declarations of this module that `open A B` makes candidates of the same identifier.
`certilean_imported` reports the ambiguity of ordinary resolution and certifies nothing.
-/

namespace CertiLean.Ambiguous

/-- A public declaration whose name, after `open A`, is that of an imported private one. -/
def A.Lean.Elab.Command.findSuffixWithPrefix : Nat := 0

/-- A public declaration whose name, after `open B`, is that of an imported private one. -/
def B.Lean.Elab.Command.findSuffixWithPrefix : Nat := 1

open A B

/--
error: ambiguous identifier ``Lean.Elab.Command.findSuffixWithPrefix`, possible interpretations: [CertiLean.Ambiguous.A.Lean.Elab.Command.findSuffixWithPrefix, CertiLean.Ambiguous.B.Lean.Elab.Command.findSuffixWithPrefix]
-/
#guard_msgs in
certilean_imported Lean.Elab.Command.findSuffixWithPrefix

end CertiLean.Ambiguous
