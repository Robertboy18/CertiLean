/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.RecordingOf
public import CertiLean.Base.Kernel

/-!
# A two-declaration module whose callee projects and unboxes: `field` and `fieldOf := field p`

`field : UInt32 × UInt32 → UInt32` (`@[noinline]`) is `fun p => p.1`, and `fieldOf p := field p`
calls it. Lean 4.37 compiles them to two impure declarations on a borrowed `tobj` parameter:

```
def field @&p : UInt32 :=
  let fst.2 := oproj[0] p.1;
  let _x.3 := unbox fst.2;
  return _x.3

def fieldOf @&p : UInt32 :=
  let _x.5 := field p.4;
  return _x.5
```

The C function of `field` reads the field with `lean_ctor_get(v_p_1_, 0)` and unboxes it with
`lean_unbox_uint32`; the one of `fieldOf` calls it and returns the `uint32_t` it returns.

`recording` is `recording_of% fieldOf`, what the compiler and the emitter's preparation compute
for `emitCForDecls` on both declarations. It is not a constant `fieldOf.certified.record`: certify
checks a constant so named as a certificate of `fieldOf`, and rejects `fieldOf` in phase V when
it generates no certificate of it.
`check_bridge recording` at the end of the file runs the real compiler, preparation and emitter in
this module's environment and fails the build unless they compute the recorded declarations,
environment answers, closure-arity limit and C text. The kernel-checked certificates in
`CertiLeanExamples.FieldOf.Certificate` are stated over `recording`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.FieldOf

open Lean

/-- The projection helper: `field p` is the first component of `p`. -/
@[noinline]
def field (p : UInt32 × UInt32) : UInt32 := p.1

/-- The caller: `fieldOf p` returns what `field p` returns. -/
def fieldOf (p : UInt32 × UInt32) : UInt32 := field p

/--
The run of `emitCForDecls Source #[fieldOf, field]` as a `Recording`, built by
`recording_of% fieldOf`.
-/
def recording : Recording := recording_of% fieldOf

check_bridge recording

end CertiLean.EndToEnd.FieldOf
