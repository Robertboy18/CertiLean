/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Record
import LeanCodegen.Tactic.Kernel

/-!
# A two-declaration module whose callee allocates: `wrap` and `wrapOf := wrap x`

`wrap : UInt32 → Option UInt32` (`@[noinline]`) is `fun x => some x`, and
`wrapOf x := wrap x` calls it. Lean 4.35 compiles them to two impure
declarations, emitted as two C functions:

```
def wrap x : obj :=
  let _x.2 := box x;
  let _x.3 := ctor_1[Option.some] _x.2;
  return _x.3

def wrapOf x : obj :=
  let _x.5 := wrap x;
  return _x.5
```

The C function of `wrap` boxes its argument with `lean_box_uint32`, allocates the
constructor with `lean_alloc_ctor(1, 1, 0)` and stores the field with
`lean_ctor_set`; the one of `wrapOf` calls it and returns the object it
allocated. Unlike `ToneOf`, the callee allocates a heap object and writes it,
and the caller receives it.

`record_codegen wrapOf` records what the compiler and the emitter's preparation
compute for `emitCForDecls` on both declarations (`wrapOf.codegen.record`), and
`recording` names it. `check_bridge recording` at the end of the file runs the
real compiler, preparation and emitter in this module's environment and fails
the build unless they compute the recorded declarations, environment answers,
closure-arity limit and C text. The kernel-checked certificates in
`EndToEnd.WrapOf.Certificate` are stated over `recording`.
-/

namespace LeanCodegen.EndToEnd.WrapOf

open Lean

/-- The constructor helper: `wrap x` allocates `some x`. -/
@[noinline]
def wrap (x : UInt32) : Option UInt32 := some x

/-- The caller: `wrapOf x` returns the object that `wrap x` allocates. -/
def wrapOf (x : UInt32) : Option UInt32 := wrap x

record_codegen wrapOf

/--
The run of `emitCForDecls Source #[wrapOf, wrap]` as a `Recording`, built by
`record_codegen wrapOf`.
-/
def recording : Recording := wrapOf.codegen.record

/-- The declaration names passed to `emitCForDecls`. -/
def declarationNames : Array Name := recording.declarationNames

check_bridge recording

end LeanCodegen.EndToEnd.WrapOf
