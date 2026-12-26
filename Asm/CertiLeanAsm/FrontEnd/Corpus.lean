/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Witness

/-!
# The computation from CompCert C at every witness of `computes_witness`

`front_end_computes n` adds, in the namespace `n` of a `computes_witness` (`CertiLeanAsm.Entry`),
the declarations of `front_end_checks n` (`CertiLeanAsm.FrontEnd.Witness`), among them `simplified`,
`lowered` and `compiledC`, and the theorem `computesC : type_of% @computes`, the witness's
`computes` with CompCert's C compiler (`transf_c_program`) as the compile premise. Its proof is the
proof of `computes` with the constant `compiled`, the compilation of `q` by `transf_clight_program`,
abstracted and the abstraction applied to `FrontEnd.compiles_of compiledC simplified lowered`
(`CertiLeanAsm.FrontEnd.Split`), a proof of the same statement (each occurrence of `compiled`
replaced by it); the kernel checks the result (`addDecl`). So `computesC` states what `computes`
states at every result row of `computes_witness`. Its proof is a transport through the checked
equality of compiler outputs: `compiles_of` turns `compiledC`, the compilation of `source` by
`transf_c_program`, into one of `q`, as `FrontEnd.computesAt` does, and `compiledC` is itself
derived from `compiled` (`FrontEnd.compiles_eq simplified lowered`, the equality of the two
compilers' outputs that `lowered` checks, applied to `compiled`), so the proof still depends on
`compiled`. The command is general (every namespace of a `computes_witness`); each instance covers
the one program of its witness. The command stops with an error, before `front_end_checks`, when `n`
has no theorem `computes` or no theorem `compiled`, or when `compiled` does not occur in the proof
of `computes`; after it, when `front_end_checks` did not add `compiledC`, `simplified` and
`lowered`, when `compiles_of compiledC simplified lowered` does not have the type of `compiled` (at
reducible transparency), or when the kernel rejects the result.
-/

namespace CertiLean.FrontEnd

open Lean Elab Command Meta

/-- The theorem `name` of the namespace `ns` of `front_end_computes`, or an error that names
`what` is missing. -/
private def theoremIn (ns : Name) (name : Name) (what : String) : CommandElabM TheoremVal := do
  match (← getEnv).find? (ns ++ name) with
  | some (.thmInfo t) => return t
  | _ => throwError "front_end_computes: no theorem {ns ++ name}: {what}"

/-- `front_end_computes n` adds in the namespace `n` of a `computes_witness` the declarations of
`front_end_checks n` and `computesC`, the theorem `computes` with the compile premise `compiled`
replaced by `compiles_of compiledC simplified lowered` (the module docstring). -/
elab "front_end_computes " n:ident : command => do
  let ns := (← getCurrNamespace) ++ n.getId
  let witness := "the namespace is not one of a `computes_witness`"
  let computes ← theoremIn ns `computes witness
  let compiled ← theoremIn ns `compiled witness
  unless (computes.value.find? (·.isConstOf compiled.name)).isSome do
    throwError "front_end_computes: {compiled.name} does not occur in the proof of \
      {computes.name}"
  elabCommand (← `(front_end_checks $n))
  let checks := "`front_end_checks` did not add it"
  let [compiledC, simplified, lowered] ← [`compiledC, `simplified, `lowered].mapM
      (theoremIn ns · checks) | unreachable!
  let premise ← liftTermElabM do
    let premise ← mkAppM ``compiles_of
      #[mkConst compiledC.name, mkConst simplified.name, mkConst lowered.name]
    unless ← withReducible <| isDefEq (← inferType premise) compiled.type do
      throwError "front_end_computes: {indentExpr premise}\ndoes not have the type of \
        {compiled.name}{indentExpr compiled.type}"
    instantiateMVars premise
  let value := computes.value.replace fun e => if e.isConstOf compiled.name then premise else none
  let name := ns ++ `computesC
  liftCoreM <| addDecl <| .thmDecl
    { name, levelParams := computes.levelParams, type := computes.type, value }
  addDocStringCore name s!"`{computes.name}` from the compilation of `source` by CompCert's C \
    compiler (one example): the proof of `computes` with `compiled` replaced by \
    `CertiLean.FrontEnd.compiles_of compiledC simplified lowered` (`front_end_computes`)."

end CertiLean.FrontEnd

/-- error: front_end_computes: no theorem CertiLean.FrontEnd.computes: the namespace is not one of
a `computes_witness` -/
#guard_msgs in
front_end_computes CertiLean.FrontEnd
