/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# `forge_certificate`, a test command

`forge_certificate f from h` adds the declarations `certify_codegen f` adds,
except that `f.codegen.refines` and `f.codegen.returns` keep their generated
statements and are proved from `h : False`. `Codegen.Forged` uses it to
check that `lake exe certify` rejects a certificate whose statement is right
but whose proof depends on an axiom outside the allowed ones. The command is
in a module of its own so that its syntax declarations are not functions of
the module it tests.
-/

namespace LeanCodegen.Tactic.ForgeTests

open Lean Elab Command

/--
`forge_certificate f from h` adds what `certify_codegen f` adds, with
`f.codegen.refines` and `f.codegen.returns` proved from `h : False`.
-/
syntax (name := forgeCertificate) "forge_certificate " ident " from " ident : command

@[command_elab forgeCertificate] def elabForgeCertificate : CommandElab := fun stx => do
  match stx with
  | `(forge_certificate $id from $absurd) =>
      let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let falsity ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo absurd
      let saved ← getEnv
      let certified ← match ← liftTermElabM (Codegen.certifyDeclaration f).run with
        | .ok certified => pure certified
        | .error rejection =>
            throwError "forge_certificate: {rejection.phase}: {rejection.reason}"
      let generated ← getEnv
      setEnv saved
      let forged := #[certified.refines] ++ certified.returns?.toArray
      let added := generated.constants.map₂.foldl (init := #[]) fun acc name _ =>
        if saved.contains name then acc else acc.push name
      -- Add the new constants, each after the new constants it uses.
      let mut done : NameSet := {}
      for root in added do
        let mut stack := #[(root, false)]
        while h : stack.size > 0 do
          let (name, expanded) := stack[stack.size - 1]
          stack := stack.pop
          if done.contains name then continue
          let some info := generated.find? name | continue
          if expanded then
            done := done.insert name
            let declaration ← if forged.contains name then
                let value := mkApp2 (mkConst ``False.elim [Level.zero]) info.type (mkConst falsity)
                pure <| Declaration.thmDecl { name := name, levelParams := [], type := info.type, value }
              else match info with
                | .defnInfo value => pure (.defnDecl value)
                | .thmInfo value => pure (.thmDecl value)
                | .opaqueInfo value => pure (.opaqueDecl value)
                | _ => throwError "forge_certificate: {name} is neither a definition nor a theorem"
            liftCoreM <| addDecl declaration
          else
            stack := stack.push (name, true)
            let value? := if forged.contains name then none else info.value? (allowOpaque := true)
            let used := info.type.getUsedConstants ++ (value?.map Expr.getUsedConstants).getD #[]
            for dependency in used do
              if !done.contains dependency && !saved.contains dependency then
                stack := stack.push (dependency, false)
  | _ => throwUnsupportedSyntax

end LeanCodegen.Tactic.ForgeTests
