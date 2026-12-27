/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.CallSite
public import CertiLean.Runtime.Header.Inline.MixHash
public import CertiLean.Simulation.Rows.Unsigned

/-!
# `lean_uint64_mix_hash` and `lean_uint32_mix_hash` compute their models

`computes_mixHash64` and `computes_mixHash32` state that the Clight1 bodies of the two hash
functions of `lean.h` (`Runtime.Header.Inline.MixHash`), run by the concrete model on two words,
return `ToClight.mixHash64` and `ToClight.mixHash32` of them (`Program.Ground.NameHash`), for
every program, every runtime and distinct identifiers of the parameters and variables. The words
stay variables: no hash of a concrete value is evaluated.

The Lean functions `mixHash` and `mixHash32` are `opaque`, so no theorem can state that the bodies
compute them. These theorems are the reason for the contracts of `Contract.MixHash`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.MixHash

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- One assignment of a body: the local gets the word `v`, the value of the expression at the
values that the locals have before it. -/
local macro "assigns " v:term:max : tactic =>
  `(tactic| refine .sequence (.assign (u := $v) (v := $v) (by simp) rfl
      (fun _ => by simp [header_simp, parameterValue?, setVariable, *] <;> rfl)
      (fun _ => by simp [header_simp]) (.next ?_)))

/-- **`lean_uint64_mix_hash` computes `mixHash64`** on every pair of words. -/
theorem computes_mixHash64 {first second multiplier shift : Clight.Ident}
    (distinct : [first, second, multiplier, shift].Nodup) (a b : UInt64) :
    Computes program runtime (UIntHeaderClight.mixHash64 first second multiplier shift)
      [.long a, .long b] (.long (ToClight.mixHash64 a b)) := by
  refine computes_of_callsReturn distinct (byValueType_of_all rfl) rfl
    ⟨UIntWidth.uint64.castedValue a, UIntWidth.uint64.castedValue b, trivial⟩ fun _ => ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at distinct
  obtain ⟨⟨hk, hm, hr⟩, ⟨km, kr⟩, mr⟩ := distinct
  have := And.intro (Ne.symm hk) (And.intro (Ne.symm hm) (And.intro (Ne.symm hr)
    (And.intro (Ne.symm km) (And.intro (Ne.symm kr) (Ne.symm mr)))))
  dsimp only [UIntHeaderClight.mixHash64, UIntHeaderClight.update, UIntHeaderClight.Width.uint64]
  let k₁ := b * ToClight.murmurMultiplier
  let k₂ := k₁ ^^^ (k₁ >>> 47)
  let k₃ := k₂ ^^^ ToClight.murmurMultiplier
  let h₁ := a ^^^ k₃
  assigns (Value.long ToClight.murmurMultiplier)
  refine .sequence (.assign (u := Value.int 47) (v := Value.long 47) (by simp) rfl
    (fun _ => rfl) (fun _ => by simp [header_simp]; decide) (.next ?_))
  assigns (Value.long k₁)
  assigns (Value.long k₂)
  assigns (Value.long k₃)
  assigns (Value.long h₁)
  assigns (Value.long (h₁ * ToClight.murmurMultiplier))
  exact .tail (execStmt?_return_of_cast (u := Value.long (h₁ * ToClight.murmurMultiplier))
    (fun _ => by simp [header_simp, setVariable]) (fun _ => by simp [header_simp]; rfl))

/-- **`lean_uint32_mix_hash` computes `mixHash32`** on every pair of words. -/
theorem computes_mixHash32 {first second : Clight.Ident} (distinct : first ≠ second)
    (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.mixHash32 first second)
      [.int a, .int b] (.int (ToClight.mixHash32 a b)) := by
  refine computes_of_callsReturn (by simpa [UIntHeaderClight.mixHash32] using distinct)
    (byValueType_of_all rfl) rfl
    ⟨UIntWidth.uint32.castedValue a, UIntWidth.uint32.castedValue b, trivial⟩ fun _ => ?_
  have := Ne.symm distinct
  dsimp only [UIntHeaderClight.mixHash32, UIntHeaderClight.update, UIntHeaderClight.Width.uint32]
  let k₁ := b * 0xcc9e2d51
  let k₂ := k₁ ^^^ (k₁ >>> 15)
  let k₃ := k₂ * 0x1b873593
  let h₁ := a ^^^ k₃
  let h₂ := (h₁ <<< 13) ||| (h₁ >>> 19)
  assigns (Value.int k₁)
  assigns (Value.int k₂)
  assigns (Value.int k₃)
  assigns (Value.int h₁)
  assigns (Value.int h₂)
  exact .tail (execStmt?_return_of_cast (u := Value.int (h₂ * 5 + 0xe6546b64))
    (fun _ => by simp [header_simp, setVariable]; rfl) (fun _ => by simp [header_simp]; rfl))

end CertiLean.Tactic.Header.MixHash
