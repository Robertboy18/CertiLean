/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Record
public import CertiLean.Base.Kernel

/-!
# A three-declaration module whose callee calls: `leaf`, `mid := leaf x` and `top := mid x`

`leaf : UInt8 → Option UInt8` (`@[noinline]`) is `fun x => some x`, `mid x := leaf x`
(`@[noinline]`) calls it, and `top x := mid x` calls `mid`. Lean 4.37 compiles them to three
impure declarations, emitted as three C functions; the one of `mid` is both a callee (of `top`)
and a caller (of `leaf`), and the object that `leaf` allocates is returned through both calls.

`certilean_record top` records what the compiler and the emitter's preparation compute for
`emitCForDecls` on the three declarations (`top.certified.record`), and `recording` names it.
`check_bridge recording` at the end of the file runs the real compiler, preparation and emitter in
this module's environment and fails the build unless they compute the recorded declarations,
environment answers, closure-arity limit and C text. The kernel-checked certificates in
`CertiLeanExamples.CallChain.Certificate` are stated over `recording`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CallChain

open Lean

/-- The constructor helper: `leaf x` allocates `some x`. -/
@[noinline]
def leaf (x : UInt8) : Option UInt8 := some x

/-- The middle of the chain: `mid x` returns the object that `leaf x` allocates. -/
@[noinline]
def mid (x : UInt8) : Option UInt8 := leaf x

/-- The root of the chain: `top x` returns the object that `mid x` returns. -/
def top (x : UInt8) : Option UInt8 := mid x

certilean_record top

/--
The run of `emitCForDecls Source` on `top`, `mid` and `leaf` as a `Recording`, built by
`certilean_record top`.
-/
def recording : Recording := top.certified.record

check_bridge recording

end CertiLean.EndToEnd.CallChain
