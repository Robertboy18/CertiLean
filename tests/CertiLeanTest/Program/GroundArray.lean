/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Ground

/-!
# The ground route on array constants

An array constant is a simple ground declaration whose global points to a static array object
(`lean_array_object`) with `m_rc = 0`, `m_other = 0`, the array tag, `m_size` and `m_capacity` the
number of elements, and the elements as boxed scalars or addresses of other statics. The reader
`ToClight.pointerGroundValue?` reads it as `GroundValue.array`, and `certify_ground` adds
`x.certified.ground` (`GroundRepresents.array`: the memory of the program holds that array object)
and, with the library's `GroundLayout (Array α)` instance, `x.certified.groundLayout`. The proofs
behind them (`Certificate.groundValue?_represents`, `Certificate.groundArrayObject_readback`) hold
for every array object the reader reads; the constants here are examples: numbers, strings and
pairs as elements.

The body of an array constant builds the array with `Array.mkEmpty` and one `Array.push` per
element. `ToClight.groundOf?` reads such a body (`ToClight.groundPushes?`): every run of it in the
closed source semantics over the modeled externs and the `Array` calls returns an array object
whose elements are the ground values of the pushed locals (`ToClight.groundAlloc?_returns`, for
every program), so the route adds `x.certified.groundSource` and `x.certified.groundRefines` as well;
the tests check their statements.
-/

namespace CertiLeanTest.Program.GroundArray

open CertiLean.CompCert.V318.Concrete.Global (GroundRepresents initialMemory ofProgram)
open CertiLean.EmitC.ToClight (GroundRefines GroundSource GroundValue layout)

/-- An array of numbers: its elements are boxed scalars. -/
def primes : Array Nat := #[2, 3, 5, 7]

/-- An array of strings: its elements are addresses of string objects. -/
def words : Array String := #["one", "two"]

/-- An array of pairs: its elements are addresses of constructor objects. -/
def points : Array (Nat × Nat) := #[(1, 2), (3, 4)]

certify_ground primes words points

/-- The statement of `primes.certified.ground`. -/
example : ∃ memory,
    initialMemory primes.certified.groundCertificate.program = some memory ∧
      ∃ block word,
        (ofProgram primes.certified.groundCertificate.program).findSymbol
            (CertiLean.EmitC.LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_GroundArray_primes") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
        GroundRepresents memory (ofProgram primes.certified.groundCertificate.program)
          word (layout primes) :=
  primes.certified.ground

/-- The value read for `primes` is the layout of `primes`, checked by the kernel. -/
example : layout primes = .array [.boxed 2, .boxed 3, .boxed 5, .boxed 7] :=
  primes.certified.groundLayout

example : layout words = .array [.string "one", .string "two"] := words.certified.groundLayout

example : layout points =
    .array [.constructor 0 [.boxed 1, .boxed 2] [], .constructor 0 [.boxed 3, .boxed 4] []] :=
  points.certified.groundLayout

/-- The statement of `primes.certified.groundSource`: every run of the body of `primes` in the closed
source semantics of the recording returns the array read from the C. -/
example (globals : CertiLean.GlobalInfo) :
    GroundSource globals primes.certified.record.localDeclarations.toList ``primes
      (.array [.boxed 2, .boxed 3, .boxed 5, .boxed 7]) :=
  primes.certified.groundSource globals

example (globals : CertiLean.GlobalInfo) :
    GroundSource globals primes.certified.record.localDeclarations.toList ``words
      (.array [.string "one", .string "two"]) :=
  words.certified.groundSource globals

example (globals : CertiLean.GlobalInfo) :
    GroundSource globals primes.certified.record.localDeclarations.toList ``points
      (.array [.constructor 0 [.boxed 1, .boxed 2] [], .constructor 0 [.boxed 3, .boxed 4] []]) :=
  points.certified.groundSource globals

/-- The statement of `primes.certified.groundRefines`: the pointer global of `primes` refines its
body. -/
example (globals : CertiLean.GlobalInfo) :
    GroundRefines primes.certified.groundCertificate.program
      "lp_certiLean_CertiLeanTest_Program_GroundArray_primes" globals
      primes.certified.record.localDeclarations.toList ``primes :=
  primes.certified.groundRefines globals

example (globals : CertiLean.GlobalInfo) :
    GroundRefines primes.certified.groundCertificate.program
      "lp_certiLean_CertiLeanTest_Program_GroundArray_points" globals
      primes.certified.record.localDeclarations.toList ``points :=
  points.certified.groundRefines globals

/-- The empty array: `Array.mkEmpty` of capacity zero and no `Array.push`. -/
def nothing : Array Nat := #[]

certify_ground nothing

example : layout nothing = .array [] := nothing.certified.groundLayout

example (globals : CertiLean.GlobalInfo) :
    GroundSource globals nothing.certified.record.localDeclarations.toList ``nothing (.array []) :=
  nothing.certified.groundSource globals

/-- An array of `Name` literals: the bodies of its elements call `Lean.Name.mkStr1`, which
`ToClight.groundOf?` reads (`ToClight.nameCall?`). -/
def labels : Array Lean.Name := #[`one, `two]

certify_ground labels

/-! `labels` has `labels.certified.ground` (the reader reads the array of the two names from the C),
`labels.certified.groundSource` and `labels.certified.groundRefines`: the source reader reads the
array and its two names. -/

run_meta do
  let env ← Lean.getEnv
  unless env.contains ``labels.certified.ground do
    throwError "certify_ground labels: labels.certified.ground is missing"
  unless env.contains ``labels.certified.groundSource &&
      env.contains ``labels.certified.groundRefines do
    throwError "certify_ground labels: labels.certified.groundSource or groundRefines is missing"

end CertiLeanTest.Program.GroundArray
