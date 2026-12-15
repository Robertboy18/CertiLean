/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.RecordingOf
import CertiLean.Tactic.Kernel

/-!
# A two-declaration module whose caller owns the argument of its call

`field : UInt32 × UInt32 → UInt32` (`@[noinline]`) is `fun p => p.1`, and
`fieldOfOwned p := field p` calls it. `fieldOfOwned` is exported under the C name
`field_of_owned`, so Lean 4.35's code generator keeps its parameter owned, while the parameter of
`field` stays borrowed. So the body of `fieldOfOwned` calls `field` and then releases its
argument with an unchecked decrement:

```
def field @&p : UInt32 :=
  let fst.2 := oproj[0] p.1;
  let _x.3 := unbox fst.2;
  return _x.3

def fieldOfOwned p : UInt32 :=
  let _x.5 := field p.4;
  dec[ref] p.4;
  return _x.5
```

`recording` is `recording_of% fieldOfOwned`, what the compiler and the emitter's preparation
compute for `emitCForDecls` on both declarations. `check_bridge recording` at the end of the file
runs the real compiler, preparation and emitter in this module's environment and fails the build
unless they compute the recorded declarations, environment answers, closure-arity limit and C
text.
-/

namespace CertiLeanTest.Heap.OwnedCall

open Lean

/-- The projection helper: `field p` is the first component of `p`. -/
@[noinline]
def field (p : UInt32 × UInt32) : UInt32 := p.1

/-- The caller, exported: `fieldOfOwned p` returns what `field p` returns. -/
@[export field_of_owned]
def fieldOfOwned (p : UInt32 × UInt32) : UInt32 := field p

/--
The run of `emitCForDecls Source #[fieldOfOwned, field]` as a `Recording`, built by
`recording_of% fieldOfOwned`.
-/
def recording : CertiLean.EndToEnd.Recording := recording_of% fieldOfOwned

check_bridge recording

end CertiLeanTest.Heap.OwnedCall
