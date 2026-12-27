/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import FloatLib.Floats.Formats.IEEE754.Native.Width

/-!
# Shared proofs for Lean's two floating-point formats

FloatLib's `native_width_pair` specializes a single command. `binary_namespace` lets
that command be a group of declarations that refer to one another by their local names.
The two copies live in separate namespaces and are checked independently by Lean.
-/

public meta section

namespace CertiLean.IEEE

open Lean

/-- Group a block of commands under the name chosen by `native_width_pair`. -/
scoped macro "binary_namespace " ns:ident " {" cmds:command* "}" : command => do
  let start ← `(namespace $ns:ident)
  let stop ← `(end $ns:ident)
  return ⟨mkNullNode (#[start.raw] ++ cmds.map TSyntax.raw ++ #[stop.raw])⟩

end CertiLean.IEEE
