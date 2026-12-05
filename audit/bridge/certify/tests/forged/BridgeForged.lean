/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Certify

/-!
# A module whose `.olean` has a forged return theorem

`value` returns 0. The command below adds the declarations that `certify_codegen value` adds,
except that `value.codegen.returns` states the result 7 and is added under `debug.skipKernelTC`
with the proof `True.intro`, which the kernel never checks, so the module's audit finds no axiom; the constants
that use the return theorem (`total`) are left out. `audit/bridge/certify/tests/run.sh` builds the `.olean` of this file and runs
`certify --bridge BridgeForged.value uint32:3` on it with that `.olean` on the search path: the
bridge must refuse the request or state the result 0, never the result 7.
-/

namespace BridgeForged

/-- The constant 0. -/
def value (_ : UInt32) : UInt32 := 0

open Lean Elab Command in
run_cmd do
  let saved ← getEnv
  let certified ← match ← liftTermElabM
      (LeanCodegen.Tactic.Codegen.certifyDeclaration ``value).run with
    | .ok certified => pure certified
    | .error rejection => throwError "{rejection.phase}: {rejection.reason}"
  let some returns := certified.returns? | throwError "certify states no return theorem"
  let generated ← getEnv
  setEnv saved
  let seven := mkApp (mkConst ``LeanCodegen.Runtime.Scalar.uint32) (toExpr (7 : UInt32))
  let restate (type : Expr) : Expr := type.replace fun e =>
    if e.isAppOfArity ``LeanCodegen.EndToEnd.Returns 4 then some (mkApp e.appFn! seven) else none
  let added := generated.constants.map₂.foldl (init := #[]) fun acc name _ =>
    if saved.contains name then acc else acc.push name
  -- The generated constants other than the return theorem that use it, directly or not.
  let mut users : NameSet := {}
  let mut changed := true
  while changed do
    changed := false
    for name in added do
      if users.contains name || name == returns then continue
      let some info := generated.find? name | continue
      let used := info.type.getUsedConstants ++
        ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
      if used.any fun c => c == returns || users.contains c then
        users := users.insert name
        changed := true
  -- Add the others, each after the generated constants it uses.
  let mut done : NameSet := {}
  for root in added do
    if users.contains root then continue
    let mut stack := #[(root, false)]
    while h : stack.size > 0 do
      let (name, expanded) := stack[stack.size - 1]
      stack := stack.pop
      if done.contains name then continue
      let some info := generated.find? name | continue
      if expanded then
        done := done.insert name
        if name == returns then
          let declaration := Declaration.thmDecl
            { name, levelParams := [], type := restate info.type, value := mkConst ``True.intro }
          liftCoreM <| withOptions (debug.skipKernelTC.set · true) <| addDecl declaration
        else
          let declaration ← match info with
            | .defnInfo value => pure (.defnDecl value)
            | .thmInfo value => pure (.thmDecl value)
            | .opaqueInfo value => pure (.opaqueDecl value)
            | _ => throwError "{name} is neither a definition nor a theorem"
          liftCoreM <| addDecl declaration
      else
        stack := stack.push (name, true)
        let value? := if name == returns then none else info.value? (allowOpaque := true)
        let used := info.type.getUsedConstants ++ (value?.map Expr.getUsedConstants).getD #[]
        for dependency in used do
          if !done.contains dependency && !saved.contains dependency then
            stack := stack.push (dependency, false)

end BridgeForged
