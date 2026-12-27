/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Elab.SyntheticMVars

/-!
# The constant that an identifier names, private declarations of imported modules included

`resolveConst id` is the constant that `certilean` certifies and that `computes_witness`
states its theorems about: the global constant that `id` resolves to or, only when ordinary
resolution has no candidate, the private declaration of the one imported module that declares the
name of `id` `private` (`privateConst? n`). The private declaration `f` of a module `M` is the
constant `mkPrivateNameCore M f`, which no identifier written in another module resolves to.
-/

@[expose] public section

namespace CertiLean.Tactic

open Lean Elab

/-- The private declaration `mkPrivateNameCore m n` of the one imported module `m` that declares
`n` `private`; `none` when no imported module does, and an error that names the modules when more
than one does. -/
def privateConst? (n : Name) : CoreM (Option Name) := do
  let env ← getEnv
  let found := env.header.moduleNames.filterMap fun m =>
    if env.contains (mkPrivateNameCore m n) then some m else none
  match found with
  | #[] => return none
  | #[m] => return some (mkPrivateNameCore m n)
  | ms => throwError "{n} is a private declaration of more than one imported module: \
      {", ".intercalate (ms.toList.map toString)}"

/-- The constant that the identifier `id` names: the global constant that it resolves to
(`realizeGlobalConstNoOverloadWithInfo`, with its errors, the ambiguity of several candidates
among them); only when ordinary resolution has no candidate (no preresolved declaration and no
global declaration without field projections, `realizeGlobalName`), the private declaration
`privateConst? n` of `n`, the name of `id` as written. Fails with the error of ordinary resolution
when no imported module declares `n` `private`, and names the modules when more than one does. -/
def resolveConst (id : Syntax) : CoreM Name := do
  let n := id.getId
  let preresolved := match id with
    | .ident _ _ _ pre => pre.any fun | .decl _ [] => true | _ => false
    | _ => false
  unless preresolved || (← realizeGlobalName n).any (·.2.isEmpty) do
    if let some c ← withRef id (privateConst? n) then
      addConstInfo id c
      return c
  realizeGlobalConstNoOverloadWithInfo id

end CertiLean.Tactic
