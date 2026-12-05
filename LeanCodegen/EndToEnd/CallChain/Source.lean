/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Record
import LeanCodegen.Tactic.Kernel

/-!
# A three-declaration module whose callee calls: `leaf`, `mid := leaf x` and `top := mid x`

`leaf : UInt8 → Option UInt8` (`@[noinline]`) is `fun x => some x`, `mid x := leaf x`
(`@[noinline]`) calls it, and `top x := mid x` calls `mid`. Lean 4.35 compiles them to three
impure declarations, emitted as three C functions; the one of `mid` is both a callee (of `top`)
and a caller (of `leaf`), and the object that `leaf` allocates is returned through both calls.

`record_codegen top` records what the compiler and the emitter's preparation compute for
`emitCForDecls` on the three declarations (`top.codegen.record`), and `recording` names it.
`check_bridge recording` at the end of the file runs the real compiler, preparation and emitter in
this module's environment and fails the build unless they compute the recorded declarations,
environment answers, closure-arity limit and C text. The kernel-checked certificates in
`EndToEnd.CallChain.Certificate` are stated over `recording`.
-/

namespace LeanCodegen.EndToEnd.CallChain

open Lean

/-- The constructor helper: `leaf x` allocates `some x`. -/
@[noinline]
def leaf (x : UInt8) : Option UInt8 := some x

/-- The middle of the chain: `mid x` returns the object that `leaf x` allocates. -/
@[noinline]
def mid (x : UInt8) : Option UInt8 := leaf x

/-- The root of the chain: `top x` returns the object that `mid x` returns. -/
def top (x : UInt8) : Option UInt8 := mid x

record_codegen top

/--
The run of `emitCForDecls Source` on `top`, `mid` and `leaf` as a `Recording`, built by
`record_codegen top`.
-/
def recording : Recording := top.codegen.record

check_bridge recording

end LeanCodegen.EndToEnd.CallChain
