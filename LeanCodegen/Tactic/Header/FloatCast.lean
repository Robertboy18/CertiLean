/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Basic
import LeanCodegen.Tactic.Header.LeanFloat
import LeanCodegen.Tactic.Header.FloatOrder
import LeanCodegen.Runtime.Header.Inline.FloatCast
import LeanCodegen.Runtime.Header.Inline.CallSite

/-!
# Header rows of the casts of `double` to the fixed-width integers

`lean_float_to_uint8` … `lean_float_to_uint64` return
`0. <= a ? (a < 2 ^ N ? (uintN_t)a : UINTN_MAX) : 0` (`FloatCastClight.unsignedCast`), and
`Float.toUInt8` … `Float.toUInt64` truncate the float toward zero and clamp it to `[0, 2 ^ N - 1]`
(`UnpackedFloat.toInt 0 (2 ^ N - 1)`, `UInt8.ofNatClamp`). `lean_float_to_int8` …
`lean_float_to_int64` store `0` in a local `result` when `a != a`, otherwise
`low < a ? (a < 2 ^ (N - 1) ? (intN_t)a : INTN_MAX) : INTN_MIN` at the `double` `low` below
`-2 ^ (N - 1)`, and return `(uintN_t)result` (`FloatCastClight.signedCast`); `Float.toInt8` …
`Float.toInt64` clamp the truncation to `[-2 ^ (N - 1), 2 ^ (N - 1) - 1]` (`UnpackedFloat.toInt`,
`Int8.ofIntClamp`). The header rows `Tactic.Header.Float.computes_toUInt8` … `computes_toUInt64`
and `computes_toInt8` … `computes_toInt64` (`@[header_row]`, `Tactic.Header.Row`) state that the
body on the bits of `a` returns the value of `Float.toUInt8 a` …. `lean_float_to_usize` has no
row: its body calls `lean_float_to_uint64` (on the LP64 targets), and a row's body has no call.
`lean_float_to_isize` has no row: its body tests `sizeof(size_t)` first.

* `computes_cast`: for every body, every lower test with its order facts on the unpacked value,
  every upper bound `high` with a finite positive canonical unpacked value, and every result `res`
  constant below `L` and from `U`: when the body returns `res 0` where `a != a` holds, `res L`
  where the lower test fails, `res U` where `a < high` fails, and `res i` where both hold and
  the concrete model's range check `floatToIntInRange` returns the truncation `i`, it returns
  `res (toInt L U a)` on the bits of every `Float` `a`. The unsigned rows test `0. <= a`, the
  signed ones `low < a`; the order facts are those of `Tactic.Header.FloatOrder`, proved once for
  every format and every bound;
* `float_cast_row` (unsigned) and `float_signed_row` (signed) declare, at one width, the unpacked
  values of the bounds, their canonical forms and integral values and the header row, from
  `computes_cast` and the `Computes` statements of the branches (by `header_computes`, and by
  `signed_computes` for the assignment of `result`, inside the proof of the row); each runs once per
  width;
* `cast_i8_signed_mod` and `cast_i16_signed_mod`: the sign extension of an `int` to `int8_t` or
  `int16_t` keeps the low byte or the low 16 bits, which the return of `result` reads.
-/

namespace LeanCodegen.Tactic.Header.FloatCast

open Float.Model Float.Model.UnpackedFloat
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.Tactic.Header.FloatOrder

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The model of the bits of `a` is the model of `a`. -/
theorem model_toBits (a : Float) : Binary64.model a.toBits = a.toModel :=
  LeanCodegen.Tactic.Header.LeanFloat.model_ofBits_toBits a.toModel

/-- The unpacked value of `0.` is the positive zero. -/
theorem zero_unpack : (Binary64.model 0).unpack = .zero .positive := rfl

/-- `a != a` on the bits `w` of a `double` is the negation of the IEEE equality of its unpacked
value with itself, which holds exactly when that value is not a NaN (`beq_self_iff`). -/
theorem notEqual_self (w : UInt64) :
    Binary64.notEqual w w = !(Binary64.model w).unpack.beq (Binary64.model w).unpack := rfl

/-- A `double` `w` with `w != w` is a NaN, so `0. <= w` fails. -/
theorem lessEqual_zero_of_notEqual {w : UInt64} (h : Binary64.notEqual w w = true) :
    Binary64.lessEqual 0 w = false := by
  have hnan : (Binary64.model w).unpack = .notANumber := Classical.byContradiction fun hn => by
    rw [notEqual_self, (beq_self_iff _).mpr hn] at h
    cases h
  rw [Binary64.lessEqual, Float.Model.le, zero_unpack, hnan] <;> rfl

/-- The body `f` returns `res (toInt L U a)` on the bits of `a`, from its four branches at a lower
test `lower` (on the unpacked value, `lowerU`) and the upper bound `high` of canonical value
`mh * 2 ^ eh`: `a != a` holds (`res 0`); `lower a` fails (`res L`, where the truncation clamped
to `[L, U]` is at most `L` by `hbelow`, and `res` is constant up to `L`); `a < high` fails
(`res U`, by `habove`, and `res` is constant from `U`); or both hold and
`floatToIntInRange Lr Hr` returns the truncation `i ∈ [lo, Nh)` (`res i`, by `hin`). The
unsigned casts test `0. <= a` (`toInt_of_le_false`, `le_toInt`, `floatToIntInRange_eq`), and
the signed ones `low < a` at a negative bound `low` (`toInt_le`, `le_toInt_signed`,
`floatToIntInRange_signed`); `lower` fails on a NaN in both. -/
theorem computes_cast {f : Clight.Function} {res : Int → Value} {high : UInt64} {mh : Nat}
    {eh : Int} {hh : 0 < mh} {Nh : Nat} {L U lo Lr Hr : Int}
    (lower : UInt64 → Bool) (lowerU : UnpackedFloat → Bool)
    (hlower : ∀ w, lower w = lowerU (Binary64.model w).unpack)
    (hhigh : (Binary64.model high).unpack = .finite .positive mh eh hh)
    (hbelow : ∀ m : Float.Model, m.unpack.beq m.unpack = true → lowerU m.unpack = false →
      m.unpack.toInt L U ≤ L)
    (habove : ∀ m : Float.Model, lowerU m.unpack = true →
      m.unpack.lt (.finite .positive mh eh hh) = false → U ≤ m.unpack.toInt L U)
    (hin : ∀ m : Float.Model, lowerU m.unpack = true →
      m.unpack.lt (.finite .positive mh eh hh) = true →
      floatToIntInRange Lr Hr m.unpack = some (m.unpack.toInt L U) ∧
        lo ≤ m.unpack.toInt L U ∧ m.unpack.toInt L U < Nh)
    (hmin : ∀ i, i ≤ L → res i = res L) (hmax : ∀ i, U ≤ i → res i = res U)
    (nan : ∀ w, Binary64.notEqual w w = true → Computes program runtime f [.float w] (res 0))
    (below : ∀ w, Binary64.notEqual w w = false → lower w = false →
      Computes program runtime f [.float w] (res L))
    (above : ∀ w, Binary64.notEqual w w = false → lower w = true →
      Binary64.less w high = false → Computes program runtime f [.float w] (res U))
    (cast : ∀ w i, Binary64.notEqual w w = false → lower w = true →
      Binary64.less w high = true → floatToIntInRange Lr Hr (Binary64.model w).unpack = some i →
      lo ≤ i → i < Nh → Computes program runtime f [.float w] (res i))
    (a : Float) :
    Computes program runtime f [.float a.toBits] (res (a.toModel.unpack.toInt L U)) := by
  rw [← model_toBits]
  generalize a.toBits = w
  have hhi : Binary64.less w high =
      (Binary64.model w).unpack.lt (.finite .positive mh eh hh) := by
    rw [Binary64.less, Float.Model.lt, hhigh] <;> rfl
  cases h₀ : (Binary64.model w).unpack.beq (Binary64.model w).unpack
  · have hnan : (Binary64.model w).unpack = .notANumber := Classical.byContradiction fun hn => by
      rw [(beq_self_iff _).mpr hn] at h₀
      cases h₀
    rw [hnan]
    exact nan _ (by rw [notEqual_self, h₀]; rfl)
  · have hn : Binary64.notEqual w w = false := by rw [notEqual_self, h₀]; rfl
    cases h₁ : lowerU (Binary64.model w).unpack
    · rw [hmin _ (hbelow _ h₀ h₁)]
      exact below _ hn ((hlower w).trans h₁)
    · cases h₂ : (Binary64.model w).unpack.lt (.finite .positive mh eh hh)
      · rw [hmax _ (habove _ h₁ h₂)]
        exact above _ hn ((hlower w).trans h₁) (hhi.trans h₂)
      · obtain ⟨hr, hlr, hhr⟩ := hin _ h₁ h₂
        exact cast _ _ hn ((hlower w).trans h₁) (hhi.trans h₂) hr hlr hhr

set_option hygiene false in
/-- `float_cast_row W "symbol" target bound e j U word repr H cast?` declares in the namespace
`Tactic.Header.FloatCast.W`, for the word `W` (`UInt8` …) of `Generate.widths`: `bound_unpack`
(the `double` of bits `bound` is `2 ^ 52 * 2 ^ e`), `bound_canonical`, `bound_scaled` (its integral
value is `2 ^ j`), `ofNatClamp_max` (`W.ofNatClamp` is constant from `U = 2 ^ j - 1`), and the
header row `Tactic.Header.Float.computes_toW` of `Float.toW` and `symbol`, from `computes_cast` at
the test `0. <= a` and the `Computes` statements of the branches of `FloatCastClight.unsignedCast`
at `target`, proved inside the row (its cast branch returns `cast n`, or `n`, of the word `n` of
`Binary64.word .unsigned a`, and `repr i` is the word of the range check `[0, H]`). -/
local macro "float_cast_row " W:ident symbol:str target:ident bound:num e:term:max j:num U:num
    word:ident repr:ident H:term:max cast:(term:max)? : command => do
  let some w := Generate.width? W.getId | Lean.Macro.throwError "float_cast_row: not a word"
  let targetFn := Lean.mkIdent (`FloatCastClight.Target ++ target.getId)
  let body ← `(FloatCastClight.unsignedCast ScalarClight.float64Type $targetFn first temporary)
  let field := "to" ++ w.type
  let row := Lean.mkIdent
    (`_root_.LeanCodegen.Tactic.Header.Float ++ .mkSimple ("computes_" ++ field))
  let fn := Lean.mkIdent (`Float ++ .mkSimple field)
  let wordFn := Lean.mkIdent (`Binary64 ++ word.getId)
  let wide := word.getId != `toWord32
  let (wordType, constructor) := if wide then (`UInt64, `Value.long) else (`UInt32, `Value.int)
  let ofNatClamp := w.const "ofNatClamp"
  let value (n : Lean.Term) : Lean.MacroM Lean.Term := do w.value (← `($ofNatClamp $n))
  let castWord (n : Lean.Term) : Lean.MacroM Lean.Term := match cast with
    | some c => `($(Lean.mkIdent constructor) ($c $n))
    | none => `($(Lean.mkIdent constructor) $n)
  let reprSimp : Array Lean.Ident := (if cast.isSome then
      #[Lean.mkIdent `Word32.cast, Lean.mkIdent `FixedWidth.zeroExtend] else #[]) ++
    #[repr, Lean.mkIdent `FixedWidth.repr,
      Lean.mkIdent (if wide then `Word64.ofBits else `Word32.ofBits)]
  let lemmas ← (#[ofNatClamp, Lean.mkIdent `BitVec.toNat_ofNatClamp] ++ reprSimp).mapM
    fun l => `(Lean.Parser.Tactic.simpLemma| $l:ident)
  let toNatInj := Lean.mkIdent (wordType ++ `toNat_inj ++ `mp)
  let doc := Generate.docComment
    s!"`{symbol.getString}` on the bits of `a` returns the value of `Float.{field} a`."
  `(namespace $W
    attribute [local header_simp] FloatCastClight.unsignedCast $targetFn:ident
    variable {first temporary : Clight.Ident}
    theorem bound_unpack :
        (Binary64.model $bound).unpack = .finite .positive (2 ^ 52) $e (by decide) := rfl
    theorem bound_canonical : Canonical .binary64 (2 ^ 52) $e :=
      ⟨by decide, by decide, fun _ => by decide⟩
    theorem bound_scaled :
        scaled .binary64 (2 ^ 52) $e = 2 ^ $j * 2 ^ (-Format.binary64.minExponent).toNat :=
      scaled_two_pow (by decide)
    theorem ofNatClamp_max (n : Nat) (h : $U ≤ n) : $ofNatClamp n = $ofNatClamp $U := by
      simp only [$ofNatClamp:ident]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNatClamp]
      omega
    $doc:docComment @[header_row $fn $symbol]
    theorem $row (a : Float) :
        Computes program runtime $body [.float a.toBits] $(← w.value (← `($fn a))) := by
      have zero (w : UInt64) (h : Binary64.lessEqual 0 w = false) :
          Computes program runtime $body [.float w] $(← value (Lean.Syntax.mkNumLit "0")) := by
        header_computes [h]
      have atMax (w : UInt64) (h : Binary64.lessEqual 0 w = true)
          (h₂ : Binary64.less w $bound = false) :
          Computes program runtime $body [.float w] $(← value U) := by
        header_computes [h, h₂]
      have word (w : UInt64) (n : $(Lean.mkIdent wordType))
          (h : Binary64.lessEqual 0 w = true) (h₂ : Binary64.less w $bound = true)
          (h₃ : $wordFn .unsigned w = some n) :
          Computes program runtime $body [.float w] $(← castWord (Lean.mkIdent `n)) := by
        header_computes [h, h₂, h₃]
      have inRange (w : UInt64) (i : Int) (h : Binary64.lessEqual 0 w = true)
          (h₂ : Binary64.less w $bound = true)
          (hr : floatToIntInRange 0 $H (Binary64.model w).unpack = some i) (h₀ : 0 ≤ i)
          (hN : i < 2 ^ $j) :
          Computes program runtime $body [.float w] $(← value (← `(i.toNat))) := by
        have h₃ : $wordFn .unsigned w = some ($repr i) :=
          (show $wordFn .unsigned w = (floatToIntInRange 0 $H (Binary64.model w).unpack).map $repr
            from rfl).trans (by rw [hr]; try rfl)
        rw [show $(← value (← `(i.toNat))) = $(← castWord (← `($repr i))) by
          congr 1
          apply $toNatInj
          simp [$lemmas,*]
          omega]
        exact word w _ h h₂ h₃
      exact computes_cast (res := fun i => $(← value (← `(i.toNat)))) (L := 0) (U := $U)
        (lo := 0) (Lr := 0) (Hr := $H) (Binary64.lessEqual 0) (UnpackedFloat.zero .positive).le
        (fun _ => by rw [Binary64.lessEqual, Float.Model.le, zero_unpack] <;> rfl) bound_unpack
        (fun _ _ h₁ => Int.toNat_eq_zero.mp (toInt_of_le_false h₁))
        (fun _ h₁ h₂ => le_toInt bound_canonical bound_scaled (by decide) h₁ h₂)
        (fun _ h₁ h₂ => floatToIntInRange_eq bound_canonical bound_scaled h₁ h₂ (Int.le_refl 0)
          (by decide))
        (fun i h => by simp only [Int.toNat_eq_zero.mpr h, Int.toNat_zero])
        (fun i h => congrArg (fun x => $(← w.value (Lean.mkIdent `x)))
          ((ofNatClamp_max _ (by omega)).trans rfl))
        (fun w h => zero w (lessEqual_zero_of_notEqual h)) (fun w _ h => zero w h)
        (fun w _ h h₂ => atMax w h h₂) (fun w i _ h h₂ hr h₀ hN => inRange w i h h₂ hr h₀ hN) a
    end $W)

float_cast_row UInt8 "lean_float_to_uint8" uint8 0x4070000000000000 (-44) 8 255 toWord32
  Word32.repr (2 ^ 32 - 1) (Word32.cast .i8 .unsigned)
float_cast_row UInt16 "lean_float_to_uint16" uint16 0x40F0000000000000 (-36) 16 65535 toWord32
  Word32.repr (2 ^ 32 - 1) (Word32.cast .i16 .unsigned)
float_cast_row UInt32 "lean_float_to_uint32" uint32 0x41F0000000000000 (-20) 32 4294967295
  toWord32 Word32.repr (2 ^ 32 - 1)
float_cast_row UInt64 "lean_float_to_uint64" uint64 0x43F0000000000000 12 64
  18446744073709551615 toWord64 Word64.repr (2 ^ 64 - 1)

/-- The sign extension `(int8_t)` of an `int` keeps its low byte. -/
theorem cast_i8_signed_mod (a : UInt32) : Word32.cast .i8 .signed a % 256 = a % 256 := by
  apply UInt32.toNat_inj.mp
  simp [Word32.cast, FixedWidth.signExtend, Word32.ofBits, BitVec.truncate_eq_setWidth,
    BitVec.toNat_signExtend]
  split <;> omega

/-- The sign extension `(int16_t)` of an `int` keeps its low 16 bits. -/
theorem cast_i16_signed_mod (a : UInt32) :
    Word32.cast .i16 .signed a % 65536 = a % 65536 := by
  apply UInt32.toNat_inj.mp
  simp [Word32.cast, FixedWidth.signExtend, Word32.ofBits, BitVec.truncate_eq_setWidth,
    BitVec.toNat_signExtend]
  split <;> omega

/-- `signed_computes d₁ … [extra]` proves `Computes` of a `FloatCastClight.signedCast` body by
`computes_of_callsReturn`: the side conditions as `header_computes` does, the body by the
`CallsReturn` steps of its sequences, skips, temporaries and the assignment of its variable, its
conditionals in order by the decisions `dᵢ` (`1` or `0`: the condition evaluates to `dᵢ` by `simp`
at `header_simp` and `extra`), and its `return` by `header_exec`. -/
local macro "signed_computes " ds:num* " [" extra:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => do
  let steps ← `(tactic| repeat (first
    | refine CallsReturn.sequence ?_
    | refine CallsReturn.next ?_
    | refine CallsReturn.setTemp (fun _ => by simp [header_simp, $extra,*] <;> rfl) ?_
    | refine CallsReturn.assign (by simp [header_simp]) rfl
        (fun _ => by simp [header_simp, $extra,*] <;> rfl)
        (fun _ => by simp [header_simp, $extra,*] <;> rfl) ?_))
  let mut body ← `(tactic| $steps:tactic)
  for d in ds do
    let branch ← if d.getNat == 1 then
        `(tactic| refine CallsReturn.ifThenElse (u := .int 1) (decision := true)
          (fun _ => by simp [header_simp, $extra,*]) (fun _ => by first | rfl | simp) ?_)
      else
        `(tactic| refine CallsReturn.ifThenElse (u := .int 0) (decision := false)
          (fun _ => by simp [header_simp, $extra,*]) (fun _ => by first | rfl | simp) ?_)
    body ← `(tactic| ($body:tactic; $branch:tactic; $steps:tactic))
  `(tactic| (
    refine computes_of_callsReturn (by simp [header_simp, $extra,*]) (byValueType_of_all rfl) rfl
      ?_ fun _ => ?_
    · simp only [ParametersCasted, header_simp, $extra,*]
      and_intros <;> first | trivial | exact castedValue_float64 _
    · $body:tactic
      exact CallsReturn.tail fun _ => by header_exec [setVariable, $extra,*]))

set_option hygiene false in
/-- `float_signed_row W "symbol" target c ml el Nl d e Nh L U word repr Lr H cast?` declares in the
namespace `Tactic.Header.FloatCast.W`, for the signed word `W` (`Int8` …) of
`Generate.Signed.all`: `low_unpack` (the negation of the `double` of bits `c` is
`-(ml * 2 ^ el)`), `low_canonical`, `low_scaled` (its integral value is `-Nl`), `high_unpack`,
`high_canonical` and `high_scaled` for the upper bound of bits `d` (`2 ^ 52 * 2 ^ e`) of integral
value `Nh`, `ofIntClamp_min` and `ofIntClamp_max` (`W.ofIntClamp` is constant up to `L` and from
`U`), and the header row `Tactic.Header.Float.computes_toW` of `Float.toW` and `symbol`, from
`computes_cast` at the test `low < a` and the `Computes` statements of the branches of
`FloatCastClight.signedCast` at `target`, proved inside the row (its cast branch returns `cast n`,
or `n`, of the word `n` of `Binary64.word .signed a`, and `repr i` is the word of the range check
`[Lr, H]` of `Binary64.word`). -/
local macro "float_signed_row " W:ident symbol:str target:ident c:num ml:term:max el:term:max
    Nl:num d:num e:term:max Nh:num L:term:max U:num word:ident repr:ident Lr:term:max H:term:max
    cast:(term:max)? : command => do
  let some s := Generate.Signed.find? W.getId | Lean.Macro.throwError "float_signed_row: not a word"
  let targetFn := Lean.mkIdent (`FloatCastClight.SignedTarget ++ target.getId)
  let body ← `(FloatCastClight.signedCast $targetFn first result temporary)
  let field := "to" ++ s.type
  let row := Lean.mkIdent
    (`_root_.LeanCodegen.Tactic.Header.Float ++ .mkSimple ("computes_" ++ field))
  let fn := Lean.mkIdent (`Float ++ .mkSimple field)
  let wordFn := Lean.mkIdent (`Binary64 ++ word.getId)
  let wide := word.getId != `toWord32
  let (wordType, constructor) := if wide then (`UInt64, `Value.long) else (`UInt32, `Value.int)
  let ofIntClamp := s.const "ofIntClamp"
  let minValue := s.const "minValue"
  let maxValue := s.const "maxValue"
  let value (n : Lean.Term) : Lean.MacroM Lean.Term := do s.value (← `($ofIntClamp $n))
  let castWord (n : Lean.Term) : Lean.MacroM Lean.Term := match cast with
    | some c => `($(Lean.mkIdent constructor) ($c $n))
    | none => `($(Lean.mkIdent constructor) $n)
  let toNatInj := Lean.mkIdent (wordType ++ `toNat_inj ++ `mp)
  let reprSimp : Array Lean.Ident := (if cast.isSome then
      #[Lean.mkIdent `Word32.cast, Lean.mkIdent `FixedWidth.zeroExtend,
        Lean.mkIdent `FixedWidth.signExtend, Lean.mkIdent `BitVec.truncate_eq_setWidth,
        Lean.mkIdent `BitVec.toNat_signExtend] else #[]) ++
    #[repr, Lean.mkIdent `FixedWidth.repr,
      Lean.mkIdent (if wide then `Word64.ofBits else `Word32.ofBits)]
  let lemmas ← (#[s.const "ofIntLE", s.const "ofInt", Lean.mkIdent `BitVec.toNat_ofInt] ++
    reprSimp).mapM fun l => `(Lean.Parser.Tactic.simpLemma| $l:ident)
  let doc := Generate.docComment
    s!"`{symbol.getString}` on the bits of `a` returns the value of `Float.{field} a`."
  `(namespace $W
    attribute [local header_simp] FloatCastClight.signedCast $targetFn:ident
    variable {first result temporary : Clight.Ident}
    theorem low_unpack : (Binary64.model (Binary64.neg $c)).unpack =
        .finite .negative $ml $el (by decide) := rfl
    theorem low_canonical : Canonical .binary64 $ml $el :=
      ⟨by decide, by decide, fun _ => by decide⟩
    theorem low_scaled :
        scaled .binary64 $ml $el = $Nl * 2 ^ (-Format.binary64.minExponent).toNat := by
      decide +kernel
    theorem high_unpack : (Binary64.model $d).unpack =
        .finite .positive (2 ^ 52) $e (by decide) := rfl
    theorem high_canonical : Canonical .binary64 (2 ^ 52) $e :=
      ⟨by decide, by decide, fun _ => by decide⟩
    theorem high_scaled :
        scaled .binary64 (2 ^ 52) $e = $Nh * 2 ^ (-Format.binary64.minExponent).toNat := by
      decide +kernel
    theorem minValue_toInt : ($minValue).toInt = $L := by decide
    theorem maxValue_toInt : ($maxValue).toInt = $U := by decide
    theorem ofIntClamp_min (i : Int) (h : i ≤ $L) : $ofIntClamp i = $ofIntClamp $L := by
      by_cases hi : i = $L
      · rw [hi]
      · rw [show $ofIntClamp $L = $minValue by decide]
        unfold $ofIntClamp:ident
        rw [dite_eq_right (by rw [minValue_toInt]; omega)]
    theorem ofIntClamp_max (i : Int) (h : $U ≤ i) : $ofIntClamp i = $ofIntClamp $U := by
      by_cases hi : i = $U
      · rw [hi]
      · rw [show $ofIntClamp $U = $maxValue by decide]
        unfold $ofIntClamp:ident
        rw [dite_eq_left (by rw [minValue_toInt]; omega),
          dite_eq_right (by rw [maxValue_toInt]; omega)]
    $doc:docComment @[header_row $fn $symbol]
    theorem $row (distinct : first ≠ result) (a : Float) :
        Computes program runtime $body [.float a.toBits] $(← s.value (← `($fn a))) := by
      have nan (w : UInt64) (h : Binary64.notEqual w w = true) :
          Computes program runtime $body [.float w] $(← value (Lean.Syntax.mkNumLit "0")) := by
        signed_computes 1 [distinct, h, cast_i8_signed_mod, cast_i16_signed_mod,
            ScalarClight.signedLongType]
      have atMin (w : UInt64) (h : Binary64.notEqual w w = false)
          (h₂ : Binary64.less (Binary64.neg $c) w = false) :
          Computes program runtime $body [.float w] $(← value L) := by
        signed_computes 0 0 [distinct, h, h₂, cast_i8_signed_mod, cast_i16_signed_mod,
            ScalarClight.signedLongType]
      have atMax (w : UInt64) (h : Binary64.notEqual w w = false)
          (h₂ : Binary64.less (Binary64.neg $c) w = true)
          (h₃ : Binary64.less w $d = false) :
          Computes program runtime $body [.float w] $(← value U) := by
        signed_computes 0 1 0
          [distinct, h, h₂, h₃, cast_i8_signed_mod, cast_i16_signed_mod,
            ScalarClight.signedLongType]
      have word (w : UInt64) (n : $(Lean.mkIdent wordType))
          (h : Binary64.notEqual w w = false) (h₂ : Binary64.less (Binary64.neg $c) w = true)
          (h₃ : Binary64.less w $d = true) (h₄ : $wordFn .signed w = some n) :
          Computes program runtime $body [.float w] $(← castWord (Lean.mkIdent `n)) := by
        signed_computes 0 1 1
          [distinct, h, h₂, h₃, h₄, cast_i8_signed_mod, cast_i16_signed_mod,
            ScalarClight.signedLongType]
      have inRange (w : UInt64) (i : Int) (h : Binary64.notEqual w w = false)
          (h₂ : Binary64.less (Binary64.neg $c) w = true)
          (h₃ : Binary64.less w $d = true)
          (hr : floatToIntInRange $Lr $H (Binary64.model w).unpack = some i)
          (h₀ : 1 - ($Nl : Int) ≤ i) (hN : i < $Nh) :
          Computes program runtime $body [.float w] $(← value (Lean.mkIdent `i)) := by
        have h₄ : $wordFn .signed w = some ($repr i) :=
          (show $wordFn .signed w =
              (floatToIntInRange $Lr $H (Binary64.model w).unpack).map $repr
            from rfl).trans (by rw [hr]; try rfl)
        rw [show $(← value (Lean.mkIdent `i)) = $(← castWord (← `($repr i))) by
          congr 1
          apply $toNatInj
          unfold $ofIntClamp:ident
          rw [dite_eq_left (show ($minValue).toInt ≤ i by rw [minValue_toInt]; omega),
            dite_eq_left (show i ≤ ($maxValue).toInt by rw [maxValue_toInt]; omega)]
          simp [$lemmas,*]
          all_goals (split <;> omega)]
        exact word w _ h h₂ h₃ h₄
      exact computes_cast (res := fun n => $(← value (Lean.mkIdent `n))) (L := $L) (U := $U)
        (lo := 1 - $Nl) (Lr := $Lr) (Hr := $H) (Binary64.less (Binary64.neg $c))
        (UnpackedFloat.finite .negative $ml $el (by decide)).lt
        (fun _ => by rw [Binary64.less, Float.Model.lt, low_unpack] <;> rfl) high_unpack
        (fun _ h₀ h₁ => toInt_le low_canonical low_scaled (by decide) h₀ h₁)
        (fun _ h₁ h₂ => le_toInt_signed (L := $L) high_canonical high_scaled (by decide) h₁ h₂)
        (fun _ h₁ h₂ => floatToIntInRange_signed (L := $L) (U := $U) low_canonical low_scaled
          high_canonical high_scaled h₁ h₂ (by decide) (by decide))
        (fun i h => congrArg (fun x => $(← s.value (Lean.mkIdent `x))) (ofIntClamp_min i h))
        (fun i h => congrArg (fun x => $(← s.value (Lean.mkIdent `x))) (ofIntClamp_max i h))
        nan atMin atMax inRange a
    end $W)

float_signed_row Int8 "lean_float_to_int8" int8 0x4060200000000000 (129 * 2 ^ 45) (-45) 129
  0x4060000000000000 (-45) 128 (-128) 127 toWord32 Word32.repr (-(2 ^ 31)) (2 ^ 31 - 1)
  (fun n => Word32.cast .i8 .unsigned (Word32.cast .i8 .signed n))
float_signed_row Int16 "lean_float_to_int16" int16 0x40E0002000000000 (32769 * 2 ^ 37) (-37)
  32769 0x40E0000000000000 (-37) 32768 (-32768) 32767 toWord32 Word32.repr (-(2 ^ 31))
  (2 ^ 31 - 1) (fun n => Word32.cast .i16 .unsigned (Word32.cast .i16 .signed n))
float_signed_row Int32 "lean_float_to_int32" int32 0x41E0000000200000 (2147483649 * 2 ^ 21)
  (-21) 2147483649 0x41E0000000000000 (-21) 2147483648 (-2147483648) 2147483647 toWord32
  Word32.repr (-(2 ^ 31)) (2 ^ 31 - 1)
float_signed_row Int64 "lean_float_to_int64" int64 0x43E0000000000000 (2 ^ 52) 11
  9223372036854775808 0x43E0000000000000 11 9223372036854775808 (-9223372036854775808)
  9223372036854775807 toWord64 Word64.repr (-(2 ^ 63)) (2 ^ 63 - 1)

end LeanCodegen.Tactic.Header.FloatCast
