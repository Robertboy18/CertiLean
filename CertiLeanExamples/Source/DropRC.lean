/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Compiler.LCNF.Passes
public import Lean.Compiler.LCNF.Passes

/-!
# Compiling without reference counting

The top half certifies impure LCNF compiled with the four reference-counting passes
(`resetReuse`, `explicitRc`, `expandResetReuse`, `coalesceRc`) off. The pass
installer `dropRC` makes each of them skippable: a module that sets
`certiLean.source.dropRC true` is compiled with Lean's stock passes in stock order minus those
four, and every other module is compiled exactly as before. Corpus modules also set
`compiler.extract_closed false`.
-/

public meta section

open Lean Lean.Compiler.LCNF

register_option certiLean.source.dropRC : Bool := {
  defValue := false
  descr := "skip Lean's reference-counting passes (resetReuse, explicitRc, expandResetReuse, \
    coalesceRc) when compiling this module's declarations"
}

namespace CertiLean.Source.DropRC

/-- The reference-counting passes of Lean 4.37. -/
def rcPasses : List Name := [`resetReuse, `explicitRc, `expandResetReuse, `coalesceRc]

/-- The pass `p`, skipped when `certiLean.source.dropRC` is set. -/
def skippable (p : Pass) : Pass :=
  { p with
    run := fun decls => do
      if certiLean.source.dropRC.get (← getOptions) then
        if h : p.phase = p.phaseOut then return h ▸ decls else p.run decls
      else p.run decls }

/-- Makes the reference-counting passes skippable. -/
@[cpass] def dropRC : PassInstaller where
  phase := .impure
  install passes := return passes.map fun p => if rcPasses.contains p.name then skippable p else p

end CertiLean.Source.DropRC
