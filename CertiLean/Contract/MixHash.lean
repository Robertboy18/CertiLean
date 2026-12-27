/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.MixHash
public import CertiLean.Simulation.Concrete.Call.Rows
public import CertiLean.Simulation.Contract
public import CertiLean.Source.Claim.NumberCall

/-!
# The contracts of `lean_uint64_mix_hash` and `lean_uint32_mix_hash`

`mixHash` and `mixHash32` are the externs `lean_uint64_mix_hash` and `lean_uint32_mix_hash`, static
inline functions of `lean.h` (lines 2415 and 2425). Both are `opaque` in Lean, so the kernel cannot
unfold them and no theorem can say what they return. A C file of certify declares the two functions
without their bodies, so a call of them is an external call, and this module says what it does:

* `Call w`: on two words of the size `w`, the call returns `HashWord.mix w` of them
  (`ToClight.mixHash64` or `ToClight.mixHash32`) and leaves the memory unchanged.
* `entry w`: the registry entry with that rule, which reads no ghost, and `entries`, the two
  entries. The attribute `contract_family` records them as the row of `mixHash` and `mixHash32`.
* `Call.computes`: the results of the contract are proved from the C bodies. In every program and
  every runtime, the transcribed body of `lean.h` (`body`) returns the result of every call that the
  contract admits, and keeps every block of the caller's memory.
* `exists_call`: the contract admits a call on every pair of words.

Two assumptions remain. The compiled `mixHash` and `mixHash32` are these C functions. And a call of
them is a step of the runtime that leaves the memory exactly as it was (`Call`), while a run of the
body allocates and frees its own locals, so its final memory differs in the next free block; no
theorem relates the two. `CertiLeanTest.Program.NameHash` compares the compiled functions with the
models in the interpreter.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.MixHash

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Header (scalarValue)
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (HashWord)

/-- The C type of a hash: `uint64_t` or `uint32_t`. -/
def type : HashWord → Clight.CType
  | .w64 => ScalarClight.uint64Type
  | .w32 => ScalarClight.uint32Type

/-- The calls that the contract admits: two words, whose mix is returned in the same memory. -/
def Call (w : HashWord) (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ a b, arguments = [scalarValue w.kind a, scalarValue w.kind b] ∧
    result = scalarValue w.kind (w.mix a b) ∧ finalMemory = memory

/-- The registry entry of the C function that mixes two hashes, with the rule `Call` at every
ghost. -/
def entry (w : HashWord) : Entry where
  spec := ⟨w.symbol, [type w, type w], type w⟩
  rule _ := Call w

/-- The entries of `lean_uint64_mix_hash` and `lean_uint32_mix_hash`. -/
def entries : List Entry :=
  HashWord.all.map entry

/-- Every pair of words has an admitted call. -/
theorem exists_call (w : HashWord) (a b : w.kind.Word) (memory : Memory.State) :
    ∃ result, Call w [scalarValue w.kind a, scalarValue w.kind b] memory result memory :=
  ⟨_, a, b, rfl, rfl, rfl⟩

/-- The body in `lean.h`, over the identifiers `ident` of its C names. -/
def body (ident : String → Clight.Ident) : HashWord → Clight.Function
  | .w64 => UIntHeaderClight.mixHash64 (ident "h") (ident "k") (ident "m") (ident "r")
  | .w32 => UIntHeaderClight.mixHash32 (ident "h") (ident "k")

/-- **The bodies in `lean.h` return the results of the contract.** In every program and every
runtime, the body returns the result of every admitted call on its arguments (`Computes`, which
keeps every block of the caller's memory). The second part is the contract's own condition: an
admitted call leaves the memory unchanged. It says nothing about the final memory of the body. -/
theorem Call.computes {program : CheckedProgram} {runtime : Runtime.Interface}
    {ident : String → Clight.Ident} (injective : Function.Injective ident) {w : HashWord}
    {arguments : List Value} {memory finalMemory : Memory.State} {result : Value}
    (call : Call w arguments memory result finalMemory) :
    Computes program runtime (body ident w) arguments result ∧ finalMemory = memory := by
  obtain ⟨a, b, rfl, rfl, same⟩ := call
  refine ⟨?_, same⟩
  cases w with
  | w64 =>
    exact Tactic.Header.MixHash.computes_mixHash64 (by simp [injective.eq_iff]) a b
  | w32 => exact Tactic.Header.MixHash.computes_mixHash32 (injective.ne (by decide)) a b

attribute [contract_family HashWord.all Call.computes HashWord.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.MixHash
