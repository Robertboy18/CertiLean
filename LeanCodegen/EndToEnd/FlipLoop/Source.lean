/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.RecordingOf
import LeanCodegen.Tactic.Kernel

/-!
# A one-declaration module with a self tail call: `flipLoop`

`flipLoop b x` calls itself once on `false` when `b` is `true`, and returns `x` when `b` is
`false`. Lean 4.35 compiles it to one impure declaration whose `true` arm ends in a self tail
call:

```
def flipLoop b x : UInt8 :=
  cases b : UInt8
  | Bool.false =>
    return x
  | Bool.true =>
    let _x.1 := 0;
    let _x.2 := flipLoop _x.1 x;
    return _x.2
```

The emitter turns that call into the parameter assignment `b = _x_1` and `goto _start`: the
second argument is the parameter `x` itself, so it assigns nothing for it, and no assignment
overwrites a parameter that a later argument reads, so it takes the direct path of
`Direct.emitTailCall`.

`recording` is `recording_of% flipLoop`, what the compiler and the emitter's preparation
compute for `emitCForDecls` on `flipLoop`. It is not a constant `flipLoop.codegen.record`:
certify checks a constant so named as a certificate of `flipLoop`, and rejects `flipLoop` in
phase V when it generates no certificate of it. `check_bridge recording`
at the end of the file runs the real compiler, preparation and emitter in this module's
environment and fails the build unless they compute the recorded declarations, environment
answers, closure-arity limit and C text. The kernel-checked certificates in
`EndToEnd.FlipLoop.Certificate` are stated over `recording`.
-/

namespace LeanCodegen.EndToEnd.FlipLoop

open Lean

/-- The definition whose generated C has a self tail call: on `true` it calls itself on
`false`, on `false` it returns `x`. -/
def flipLoop (b : Bool) (x : UInt8) : UInt8 :=
  match b with
  | true => flipLoop false x
  | false => x
termination_by b.toNat
decreasing_by decide

/--
The run of `emitCForDecls Source #[flipLoop]` as a `Recording`, built by
`recording_of% flipLoop`.
-/
def recording : Recording := recording_of% flipLoop

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := recording.declarationNames

check_bridge recording

end LeanCodegen.EndToEnd.FlipLoop
