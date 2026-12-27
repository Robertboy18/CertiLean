/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Program.Ground.NameHash
public import CertiLean.Runtime.RefCount.Leaf
public import CertiLean.Source.Claim.BuildConstant
public import CertiLean.Source.Claim.ExactCall

/-!
# Source steps for externs on one number or two hashes

The input representation distinguishes the word of a signed integer, the tagged
or heap `Nat` and the boxed or tagged `Int`. A conversion with a bound (`BoundedWord`:
`UInt8.ofNatLT`, …, `USize.ofNatLT`, `USize.ofNat32` and `Char.ofNatAux`) carries an erased proof
of it, and its step returns the word of the Lean function (`BoundedWord.value`).

`mixHash` and `mixHash32` are `opaque` in Lean, so no theorem says what they return. Their steps
return `ToClight.mixHash64` and `ToClight.mixHash32`, the functions that the C bodies in `lean.h`
compute (`Contract.MixHash`). That the compiled `mixHash` is this C function is an
assumption of the claims that use this table. The calls of `Source.Model.prims` have no such step.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The word sizes of the hashes that the runtime mixes. -/
inductive HashWord
  /-- The 64-bit hashes of `mixHash`. -/
  | w64
  /-- The 32-bit hashes of `mixHash32`. -/
  | w32
  deriving DecidableEq

namespace HashWord

/-- The two word sizes. -/
def all : List HashWord := [.w64, .w32]

/-- Every word size is listed. -/
theorem mem_all (w : HashWord) : w ∈ all := by
  cases w <;> simp [all]

/-- The Lean extern that mixes two hashes of this size. -/
def name : HashWord → Name
  | .w64 => ``mixHash
  | .w32 => ``mixHash32

/-- Its function in `lean.h`. -/
def symbol : HashWord → String
  | .w64 => "lean_uint64_mix_hash"
  | .w32 => "lean_uint32_mix_hash"

/-- The unboxed scalars that hold a hash of this size. -/
abbrev kind : HashWord → Source.ScalarKind
  | .w64 => .uint64
  | .w32 => .uint32

/-- The function that the C body computes. -/
def mix : (w : HashWord) → w.kind.Word → w.kind.Word → w.kind.Word
  | .w64 => EmitC.ToClight.mixHash64
  | .w32 => EmitC.ToClight.mixHash32

/-- A hash as an argument or a result of an impure call. -/
def scalar (w : HashWord) (a : w.kind.Word) : Value :=
  .scalar (w.kind.scalar a)

end HashWord

deriving instance DecidableEq for Source.ScalarKind

/-- The conversions of a natural number to a machine word that take a proof of a bound of the
number. Their C calls omit the proof. -/
inductive BoundedWord
  /-- `UInt8.ofNatLT`, …, `USize.ofNatLT`, for a number that fits in the word. -/
  | word (kind : Source.ScalarKind)
  /-- `USize.ofNat32`, for a number below `2 ^ 32`. -/
  | size32
  /-- `Char.ofNatAux`, for the code of a character. -/
  | char
  deriving DecidableEq

namespace BoundedWord

/-- The conversions: at the five kinds of words, then the other two. -/
def all : List BoundedWord :=
  [.word .uint8, .word .uint16, .word .uint32, .word .uint64, .word .usize, .size32, .char]

/-- Every conversion is listed. -/
theorem mem_all (w : BoundedWord) : w ∈ all := by
  rcases w with (_ | _ | _ | _ | _) | _ | _ <;> simp [all]

/-- The Lean extern. -/
def name : BoundedWord → Name
  | .word .uint8 => ``UInt8.ofNatLT
  | .word .uint16 => ``UInt16.ofNatLT
  | .word .uint32 => ``UInt32.ofNatLT
  | .word .uint64 => ``UInt64.ofNatLT
  | .word .usize => ``USize.ofNatLT
  | .size32 => ``USize.ofNat32
  | .char => ``Char.ofNatAux

/-- The kind of the word. A character is the word of its code. -/
abbrev kind : BoundedWord → Source.ScalarKind
  | .word kind => kind
  | .size32 => .usize
  | .char => .uint32

/-- The function in `lean.h`, which the kind of the word determines. -/
def symbol (w : BoundedWord) : String :=
  match w.kind with
  | .uint8 => "lean_uint8_of_nat"
  | .uint16 => "lean_uint16_of_nat"
  | .uint32 => "lean_uint32_of_nat"
  | .uint64 => "lean_uint64_of_nat"
  | .usize => "lean_usize_of_nat"

/-- The bound that the proof argument of the Lean function states. -/
abbrev Bound : BoundedWord → Nat → Prop
  | .word .uint8, n => n < UInt8.size
  | .word .uint16, n => n < UInt16.size
  | .word .uint32, n => n < UInt32.size
  | .word .uint64, n => n < UInt64.size
  | .word .usize, n => n < USize.size
  | .size32, n => n < 4294967296
  | .char, n => n.isValidChar

/-- The word that the Lean function returns: a `size_t` word is a `UInt64`, and a character the
`UInt32` of its code. -/
def value : (w : BoundedWord) → (n : Nat) → w.Bound n → w.kind.Word
  | .word .uint8, n, bound => UInt8.ofNatLT n bound
  | .word .uint16, n, bound => UInt16.ofNatLT n bound
  | .word .uint32, n, bound => UInt32.ofNatLT n bound
  | .word .uint64, n, bound => UInt64.ofNatLT n bound
  | .word .usize, n, bound => (USize.ofNatLT n bound).toUInt64
  | .size32, n, bound => (USize.ofNat32 n bound).toUInt64
  | .char, n, bound => (Char.ofNatAux n bound).val

/-- Within the bound the word is the one of the conversion without a bound, at every platform. -/
theorem value_eq (w : BoundedWord) (n : Nat) (bound : w.Bound n) :
    w.value n bound = w.kind.ofNatWord n := by
  have size {m : Nat} (h : m < USize.size) :
      (USize.ofNatLT m h).toUInt64 = UInt64.ofNat m := by
    rw [USize.toUInt64_ofNatLT, UInt64.ofNatLT_eq_ofNat]
  match w with
  | .word .uint8 => exact UInt8.ofNatLT_eq_ofNat n
  | .word .uint16 => exact UInt16.ofNatLT_eq_ofNat n
  | .word .uint32 => exact UInt32.ofNatLT_eq_ofNat n
  | .word .uint64 => exact UInt64.ofNatLT_eq_ofNat n
  | .word .usize => exact size bound
  | .size32 => exact size _
  | .char => exact UInt32.ofNatLT_eq_ofNat n

/-- Only a word of 64 bits holds a number of `2 ^ 63` or more, which is a heap object. -/
theorem Bound.kind_of_large {w : BoundedWord} {n : Nat} (bound : w.Bound n) (large : ¬ n < 2 ^ 63) :
    w.kind = .uint64 ∨ w.kind = .usize := by
  match w with
  | .word .uint64 | .word .usize | .size32 => simp
  | .word .uint8 => exact absurd (Nat.lt_trans bound (by decide)) large
  | .word .uint16 => exact absurd (Nat.lt_trans bound (by decide)) large
  | .word .uint32 => exact absurd (Nat.lt_trans bound (by decide)) large
  | .char =>
    have small : n < 0x110000 := by rcases bound with h | ⟨-, h⟩ <;> omega
    exact absurd (Nat.lt_trans small (by decide)) large

end BoundedWord

/-- The integer that a word holds under the signed type of its width. The word of a `size_t` is a
`UInt64`, as on the 64-bit runtime, so its signed type is `Int64`. -/
abbrev signedInt : (kind : Source.ScalarKind) → kind.Word → Int
  | .uint8, w => w.toInt8.toInt
  | .uint16, w => w.toInt16.toInt
  | .uint32, w => w.toInt32.toInt
  | .uint64, w => w.toInt64.toInt
  | .usize, w => w.toInt64.toInt

/-- The four platform queries with one boxed unit argument and a byte result. -/
inductive PlatformFlag
  | windows | osx | linux | emscripten
  deriving DecidableEq

namespace PlatformFlag

/-- The keys of the platform contract family. -/
def all : List PlatformFlag := [.windows, .osx, .linux, .emscripten]

/-- Every target query has a row. -/
theorem mem_all (q : PlatformFlag) : q ∈ all := by cases q <;> decide

/-- The opaque operations from `Init.System.Platform`. -/
def name : PlatformFlag → Name
  | .windows => ``System.Platform.getIsWindows
  | .osx => ``System.Platform.getIsOSX
  | .linux => ``System.Platform.getIsLinux
  | .emscripten => ``System.Platform.getIsEmscripten

/-- The corresponding functions in Lean's `runtime/platform.cpp`. -/
def symbol : PlatformFlag → String
  | .windows => "lean_system_platform_windows"
  | .osx => "lean_system_platform_osx"
  | .linux => "lean_system_platform_linux"
  | .emscripten => "lean_system_platform_emscripten"

/-- Leave the target flag symbolic. The proof works for either answer. -/
def value : PlatformFlag → Bool
  | .windows => System.Platform.getIsWindows ()
  | .osx => System.Platform.getIsOSX ()
  | .linux => System.Platform.getIsLinux ()
  | .emscripten => System.Platform.getIsEmscripten ()

end PlatformFlag

/-- Numeric runtime operations, including conversions, hashes and target queries. -/
inductive NumberOp
  /-- `Int.trailingZeros`. -/
  | trailingZeros
  /-- `Nat.trailingZeros`. -/
  | natTrailingZeros
  /-- `Int8.toInt`, …, `Int64.toInt` and `ISize.toInt`, on the word of the kind. -/
  | toInt (kind : Source.ScalarKind)
  /-- `Int.negSucc`. -/
  | negSucc
  /-- The conversions with a bound. -/
  | ofNatLT (w : BoundedWord)
  /-- `mixHash` and `mixHash32`. -/
  | mixHash (w : HashWord)
  /-- `lean_system_platform_nbits` on the LP64 target. -/
  | platformBits
  /-- A platform flag, returned as an unboxed byte. -/
  | platformFlag (q : PlatformFlag)
  /-- A numeric release or bootstrap macro, queried at unit. -/
  | constant (q : Tactic.Header.Inline.Constant)
  deriving DecidableEq

namespace NumberOp

/-- The operations in declaration order. -/
def all : List NumberOp :=
  [.trailingZeros, .natTrailingZeros, .toInt .uint8, .toInt .uint16, .toInt .uint32,
    .toInt .uint64, .toInt .usize, .negSucc] ++ BoundedWord.all.map .ofNatLT ++
      HashWord.all.map .mixHash ++ [.platformBits] ++ PlatformFlag.all.map .platformFlag ++
      Tactic.Header.Inline.Constant.all.map .constant

/-- Every operation has one of the listed cases. -/
theorem mem_all (op : NumberOp) : op ∈ all := by
  cases op with
  | trailingZeros | natTrailingZeros | negSucc | platformBits => simp [all]
  | toInt kind => cases kind <;> simp [all]
  | ofNatLT w => simp [all, BoundedWord.mem_all]
  | mixHash w => simp [all, HashWord.mem_all]
  | platformFlag q => simp [all, PlatformFlag.mem_all]
  | constant q => simp [all, q.mem_all]

/-- The Lean extern, including the conversions that take a proof. -/
def name : NumberOp → Name
  | .trailingZeros => ``Int.trailingZeros
  | .natTrailingZeros => ``Nat.trailingZeros
  | .toInt .uint8 => ``Int8.toInt
  | .toInt .uint16 => ``Int16.toInt
  | .toInt .uint32 => ``Int32.toInt
  | .toInt .uint64 => ``Int64.toInt
  | .toInt .usize => ``ISize.toInt
  | .negSucc => ``Int.negSucc
  | .ofNatLT w => w.name
  | .mixHash w => w.name
  | .platformBits => ``System.Platform.getNumBits
  | .platformFlag q => q.name
  | .constant q => q.source

/-- The symbols emitted by Lean 4.37. -/
def symbol : NumberOp → String
  | .trailingZeros => "lean_int_trailing_zeros"
  | .natTrailingZeros => "lean_nat_trailing_zeros"
  | .toInt .uint8 => "lean_int8_to_int"
  | .toInt .uint16 => "lean_int16_to_int"
  | .toInt .uint32 => "lean_int32_to_int"
  | .toInt .uint64 => "lean_int64_to_int_sint"
  | .toInt .usize => "lean_isize_to_int"
  | .negSucc => "lean_int_neg_succ_of_nat"
  | .ofNatLT w => w.symbol
  | .mixHash w => w.symbol
  | .platformBits => "lean_system_platform_nbits"
  | .platformFlag q => q.symbol
  | .constant q => q.symbol

/-- Only the conversions with a bound omit a proof at their C call. -/
def dropped : NumberOp → List Bool
  | .ofNatLT _ => [false, true]
  | .mixHash _ => [false, false]
  | _ => [false]

section

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq

/-- The first operation of the list with the name of a listed operation is that operation. -/
private theorem find_name :
    ∀ op ∈ all, all.find? (fun other => other.name == op.name) = some op := by
  decide +kernel

end

/-- The distinct Lean declarations determine a unique operation. -/
theorem name_inj {op op' : NumberOp} (same : op.name = op'.name) : op = op' := by
  have found := find_name op (mem_all op)
  rw [same, find_name op' (mem_all op')] at found
  exact (Option.some.inj found).symm

/-- The argument of a trailing-zero count may be an MPZ object. Its C result passes
through `size_t`. A conversion with a bound erases its proof but keeps the bound
(`BoundedWord.Bound`), and returns the word of the Lean function. The `Int`-valued
operations use Lean's small representation or allocate a fresh MPZ. Mixing two hashes returns
`HashWord.mix` of them and keeps the state. -/
def Step : NumberOp → List Value → State → State → Value → Prop
  | .trailingZeros, vs, s, s', r =>
    ∃ i v, vs = [v] ∧ IntRep s i v ∧ i.trailingZeros < 2 ^ 64 ∧
      LiteralEvaluation RuntimeLimits.lean64 (.nat i.trailingZeros) s s' r
  | .natTrailingZeros, vs, s, s', r =>
    ∃ n v, vs = [v] ∧ NatRep s n v ∧ n.trailingZeros < 2 ^ 64 ∧
      LiteralEvaluation RuntimeLimits.lean64 (.nat n.trailingZeros) s s' r
  | .toInt kind, vs, s, s', r =>
    ∃ w : kind.Word, vs = [.scalar (kind.scalar w)] ∧ IntResult s (signedInt kind w) s' r
  | .negSucc, vs, s, s', r =>
    ∃ n v kept, vs = [v] ∧ NatRep s n v ∧ ReferenceDecrement v 1 true false none s kept ∧
      IntResult kept (Int.negSucc n) s' r
  | .ofNatLT w, vs, s, s', r =>
    ∃ n v proof, vs = [v, proof] ∧ NatRep s n v ∧
      ∃ bound : w.Bound n, s' = s ∧ r = .scalar (w.kind.scalar (w.value n bound))
  | .mixHash w, vs, s, s', r =>
    ∃ a b, vs = [w.scalar a, w.scalar b] ∧ s' = s ∧ r = w.scalar (w.mix a b)
  | .platformBits, vs, s, s', r =>
    vs = [.tagged 0] ∧ s' = s ∧ r = .tagged (RuntimeLimits.lean64.wordBytes * 8)
  | .platformFlag q, vs, s, s', r =>
    vs = [.tagged 0] ∧ s' = s ∧ r = .scalar (.uint8 q.value.toUInt8)
  | .constant q, vs, s, s', r =>
    vs = [.tagged 0] ∧ s' = s ∧ r = q.result

/-- Reading a local variable is unaffected by the allocation of a number. -/
theorem Step.reads {op : NumberOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ∀ x, s'.read x = s.read x := by
  have built {i : Int} {kept : State} (result : IntResult kept i s' r) : ∀ x, s'.read x = kept.read x := by
    rcases result with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact fun _ => rfl
  cases op with
  | trailingZeros | natTrailingZeros =>
    obtain ⟨_, _, -, -, -, result⟩ := step
    cases result <;> exact fun _ => rfl
  | toInt => obtain ⟨_, -, result⟩ := step; exact built result
  | negSucc =>
    obtain ⟨_, _, _, -, -, drop, result⟩ := step
    exact fun id => (built result id).trans (drop.preserves_read id)
  | ofNatLT w =>
    obtain ⟨_, _, _, -, -, _, rfl, -⟩ := step
    exact fun _ => rfl
  | mixHash w =>
    obtain ⟨_, _, -, rfl, -⟩ := step
    exact fun _ => rfl
  | platformBits | platformFlag | constant =>
    obtain ⟨-, rfl, -⟩ := step
    exact fun _ => rfl

/-- The arguments and heap determine both the returned number and the final state. -/
theorem Step.unique {op : NumberOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (left : op.Step vs s s₁ r₁) (right : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  cases op with
  | trailingZeros | natTrailingZeros =>
    obtain ⟨i, v, rfl, a, -, ha⟩ := left
    obtain ⟨j, w, same, b, -, hb⟩ := right
    cases same
    obtain rfl := a.unique b
    exact ha.deterministic hb
  | toInt kind =>
    obtain ⟨w, rfl, a⟩ := left
    obtain ⟨v, same, b⟩ := right
    cases kind <;> cases same <;> exact a.unique b
  | negSucc =>
    obtain ⟨n, v, s, rfl, rep, drop, a⟩ := left
    obtain ⟨m, w, t, same, rep', drop', b⟩ := right
    cases same
    obtain rfl := rep.unique rep'
    rcases rep with ⟨-, rfl⟩ | ⟨-, addr, obj, rfl, lookup, payload⟩
    · cases drop; cases drop'; exact a.unique b
    · have leaf : obj.payload.synchronousChildren? = some [] := by rw [payload]; rfl
      obtain rfl := (drop.leaf_state lookup leaf).trans (drop'.leaf_state lookup leaf).symm
      exact a.unique b
  | ofNatLT w =>
    obtain ⟨n, v, p, rfl, a, _, rfl, rfl⟩ := left
    obtain ⟨m, w, q, same, b, _, rfl, rfl⟩ := right
    cases same
    obtain rfl := a.unique b
    exact ⟨rfl, rfl⟩
  | mixHash w =>
    obtain ⟨a, b, rfl, rfl, rfl⟩ := left
    obtain ⟨c, d, same, rfl, rfl⟩ := right
    cases w <;> cases same <;> exact ⟨rfl, rfl⟩
  | platformBits | platformFlag | constant =>
    exact ⟨left.2.1.trans right.2.1.symm, left.2.2.trans right.2.2.symm⟩

/-- The number steps as a standard extern table. -/
def table : CallTable NumberOp := ⟨name, symbol, dropped, Step, name_inj⟩

end NumberOp
end CertiLean.Source.Model
