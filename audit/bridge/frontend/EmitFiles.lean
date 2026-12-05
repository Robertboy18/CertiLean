/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ToneOf.Source
import LeanCodegen.EndToEnd.ExitSevenRocq
import LeanCodegen.EndToEnd.EmptyByte.Certificate
import LeanCodegen.EndToEnd.CallChain.Certificate
import LeanCodegen.EndToEnd.WrapOf.Certificate

/-!
# The C files of the front-end check

Run from the repository root:

```bash
lake env lean audit/bridge/frontend/EmitFiles.lean
```

The command below writes `build/frontend/c/<Name>.c` for five recorded examples: the complete C
file of the transparent emitter on the module's recording (`output`), which the module's
`check_bridge` checks against what Lean 4.35's compiler and C emitter compute for the recorded
declarations, and which the kernel-checked certificates of `LeanCodegen.EndToEnd.<Name>` are
about. `ToneOf.output` is a definition the compiled code computes. The other four `output`s are
`evaluation.output recording` in noncomputable sections, where the kernel checked
`evaluation_eq : evaluate <config> recording = .ok evaluation`; the script computes
`evaluate <config> recording` with the compiled code and takes `output recording` of the result
(for `ExitSeven`, `cFile?`, which `ExitSeven.cFile?_eq` proves equal to `some output`). The trust
in this step is that compiled code computes what the definitions say.

* `ToneOf`: `tone` and `toneOf` (both certified by `certify`), the program of
  `audit/bridge/compose/ToneEntry.v`;
* `ExitSeven`: the `main` of `LeanCodegen.EndToEnd.ExitSeven.Source`;
* `EmptyByte`: `emptyByte` (certified), the program of `audit/bridge/compose/EmptyByteCompose.v`;
* `CallChain`: `leaf`, `mid` and `top` (certified);
* `WrapOf`: `wrap` and `wrapOf` (certified).

`audit/bridge/frontend/diff-asm.sh` compiles each file with the stock ccomp and with ccomp-cert.
-/

open Lean Elab Command
open LeanCodegen.EndToEnd

/-- The C file of the transparent emitter on `recording` under `config`, or the error. -/
def cFileOf (config : Config) (recording : Recording) : Except String String :=
  match evaluate config recording with
  | .ok evaluation => .ok (evaluation.output recording)
  | .error _ => .error "the evaluation fails"

run_cmd do
  let files : List (String × Except String String) :=
    [("ToneOf", .ok ToneOf.output),
     ("ExitSeven", match ExitSeven.cFile? with
        | some file => .ok file
        | none => .error "the evaluation fails"),
     ("EmptyByte", cFileOf Config.lp64 EmptyByte.recording),
     ("CallChain", cFileOf Config.lp64 CallChain.recording),
     ("WrapOf", cFileOf Config.lp64 WrapOf.recording)]
  IO.FS.createDirAll "build/frontend/c"
  for (name, file) in files do
    match file with
    | .error message => throwError "{name}: {message}"
    | .ok text =>
      if text.isEmpty then throwError "the C file of {name} is empty"
      IO.FS.writeFile s!"build/frontend/c/{name}.c" text
      logInfo m!"wrote build/frontend/c/{name}.c: {text.utf8ByteSize} bytes"
