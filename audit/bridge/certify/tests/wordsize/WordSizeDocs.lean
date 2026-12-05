/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeCertify.BridgeWordSize

/-!
# The generated docstrings of the literals at the point

`audit/bridge/certify/tests/run.sh` (check `wordsize-docs`) elaborates this file with the bridge
module that its check `wordsize` wrote (`BridgeCertify.BridgeWordSize`, from `certify --bridge` on
`BridgeWordSize.ret` and `BridgeWordSize.arg`) on the search path. For each of the six literals
`pointArguments`, `pointResult` and `pointWord` of the two requests it prints one line: the name,
whether Lean's kernel proves the value at the point equal to the literal by its reduction alone
(`Lean.Kernel.isDefEq` of `b.arguments b.point`, `b.result b.point` or `b.word b.point` with the
literal, in the module's environment), and the literal's docstring. run.sh checks that the
docstring says "the kernel reduces" exactly where the kernel's reduction proves the equation and
"is equal to by a theorem" where it does not, and that both kinds occur.
-/

open Lean in
run_cmd do
  let env ← getEnv
  for f in [`BridgeWordSize.ret, `BridgeWordSize.arg] do
    let b := f ++ `codegen ++ `bridge
    let point := mkConst (b ++ `point)
    for (literal, value) in [(`pointArguments, `arguments), (`pointResult, `result),
        (`pointWord, `word)] do
      let reduces := match Kernel.isDefEq env {} (mkApp (mkConst (b ++ value)) point)
          (mkConst (b ++ literal)) with
        | .ok result => toString result
        | .error _ => "error"
      let doc := (← findDocString? env (b ++ literal)).getD "no docstring"
      logInfo m!"{b ++ literal}: kernel reduction {reduces}: {doc}"
