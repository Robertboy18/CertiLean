/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Certify

/-!
# Ambiguous names of imported private declarations

`CertiLean.Tactic.resolveConst` tries a private declaration only when ordinary resolution
has no candidate. The first test finds the private name `Lean.Elab.Command.typelessBinder?`
in two modules. This file uses plain imports so that both candidates reach the resolver.
An explicit `import all` would make one of them visible to ordinary resolution.

In the second test, `open A B` makes two public declarations candidates for
`Lean.Elab.Command.findSuffixWithPrefix`. The same name is private to
`Lean.Elab.BuiltinCommand`. Here `certilean` reports the ambiguity of ordinary resolution.
-/

namespace CertiLean.Certify

/-- error: Lean.Elab.Command.typelessBinder? is a private declaration of more than one imported
module: Lean.Elab.MutualInductive, Lean.Elab.BuiltinCommand -/
#guard_msgs in
certilean Lean.Elab.Command.typelessBinder?

end CertiLean.Certify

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
certilean Lean.Elab.Command.findSuffixWithPrefix

end CertiLean.Ambiguous
