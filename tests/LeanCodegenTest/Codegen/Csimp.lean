/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean

/-!
# `@[csimp]` axioms, one with a homonym of a constant certify uses

A `@[csimp]` axiom that replaces a homonym of a constant of the certifying environment, and a
variant without the homonym. This module imports only `Lean`, and `lake exe certify --strict`
exits with 1 on it:

* This module defines `LeanCodegen.CompCert.V318.Concrete.Binary32.positiveZero` as `1`, a name
  that the environment where certify proves the certificates has for `0`, and the axiom
  `replaceZero`, registered with `@[csimp]`, makes the compiler replace it by `replacement`, `0`.
  The C code of `victim` therefore returns `0`, and its definition returns `1`. A copy of
  `victim` in the certifying environment would name the `0` of that environment, and
  `victim.codegen.total` would be proved about it: `victim` is not certified.
* `one` is `1`, and the axiom `replaceOne`, registered with `@[csimp]`, makes the compiler replace
  it by `replacement` too: the C code of `victim'` returns `0`, and its definition returns `1`.
  The refinement of its recording holds, and the kernel does not prove `victim'.codegen.total`.
* The report lists `replaceZero` and `replaceOne` among the trusted axioms: Lean's compiler
  applies a `@[csimp]` theorem whatever its proof, and an axiom can be one.
-/

-- This name of the certifying environment is free in a module importing only `Lean`.
/-- The number `1`, under the name of the `0` of `Binary32` in the certifying environment. -/
def LeanCodegen.CompCert.V318.Concrete.Binary32.positiveZero : UInt32 := 1

/-- The number `0`, inlined by the compiler before anything else. -/
@[macro_inline] def replacement : UInt32 := 0

/-- The false equation `1 = 0`, which the compiler applies to the code that uses
`LeanCodegen.CompCert.V318.Concrete.Binary32.positiveZero`. -/
@[csimp] axiom replaceZero :
    LeanCodegen.CompCert.V318.Concrete.Binary32.positiveZero = replacement

/-- The number `1`; its C code returns `0`. -/
def victim (_ : UInt32) : UInt32 :=
  LeanCodegen.CompCert.V318.Concrete.Binary32.positiveZero

/-- The number `1`. -/
def one : UInt32 := 1

/-- The false equation `1 = 0`, which the compiler applies to the code that uses `one`. -/
@[csimp] axiom replaceOne : one = replacement

/-- The number `1`; its C code returns `0`. -/
def victim' (_ : UInt32) : UInt32 := one
