/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Record
import LeanCodegen.Tactic.Kernel

/-!
# `roundTrip`: a Lean function whose Lean 4.35 output has a final `dec` after a call

`mkPair x := (x, x)` and `field p := p.1` are `@[noinline]`, and
`roundTrip x := field (mkPair x)` calls both. Lean 4.35 compiles `roundTrip` to

```
def roundTrip x.8 : UInt32 :=
  let _x.9 := mkPair x.8;
  let _x.10 := field _x.9;
  dec _x.9;
  return _x.10
```

`field` borrows its parameter, so `roundTrip` owns the pair that `mkPair` returns and drops it
with a final `lean_dec_ref` after the call of `field`.

`record_codegen roundTrip` records what the compiler and the emitter's preparation compute for
`emitCForDecls` on the three declarations, and `check_bridge recording` fails the build unless
the real compiler, preparation and emitter compute the recorded declarations, environment answers
and C text. `finalDecAfterCall` checks the shape above on the recorded body of `roundTrip`, and
the C text has one `lean_dec_ref(v___x_9_);`.
`LeanCodegenTest.Heap.CountedRelease.releaseReturnBody_counted` is the counted simulation of its
tail `dec _x.9; return _x.10` (level (1)); the counted calls of `mkPair` and `field` that would
bring the whole body to level (3) are not yet closed.
-/

namespace LeanCodegenTest.Heap.RoundTrip

open Lean Lean.Compiler.LCNF
open LeanCodegen.EndToEnd

/-- The pair of two copies of `x`. -/
@[noinline]
def mkPair (x : UInt32) : UInt32 × UInt32 := (x, x)

/-- The first component of `p`. -/
@[noinline]
def field (p : UInt32 × UInt32) : UInt32 := p.1

/-- The first component of the pair that `mkPair x` returns. -/
def roundTrip (x : UInt32) : UInt32 := field (mkPair x)

record_codegen roundTrip

/--
The run of `emitCForDecls` on `roundTrip`, `mkPair` and `field` as a `Recording`, built by
`record_codegen roundTrip`.
-/
def recording : Recording := roundTrip.codegen.record

check_bridge recording

/--
`code` is `let p := mkPair _; let y := field p; dec p 1 false false none; return y`: a call, a
call that borrows its result, a final `lean_dec_ref` of that result and the return.
-/
def finalDecAfterCall : Code .impure → Bool
  | .let pairDeclaration (.let fieldDeclaration (.dec objectId 1 false false none
      (.return resultId))) =>
    match pairDeclaration.value, fieldDeclaration.value with
    | .fap pairName _, .fap fieldName #[.fvar argument] =>
      pairName == ``mkPair && fieldName == ``field && argument == pairDeclaration.fvarId &&
        objectId == pairDeclaration.fvarId && resultId == fieldDeclaration.fvarId
    | _, _ => false
  | _ => false

#guard recording.localDeclarations.any fun declaration =>
  declaration.name == ``roundTrip &&
    match declaration.value with
    | .code code => finalDecAfterCall code
    | .extern _ => false

-- The C text of `roundTrip` drops the pair once, with `lean_dec_ref(v___x_9_)`.
#guard match recording.output with
  | .ok text => (text.splitOn "lean_dec_ref(v___x_9_);").length == 2
  | .error _ => false

end LeanCodegenTest.Heap.RoundTrip
