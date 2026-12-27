/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.FloatOrder
public import CertiLean.Contract.Rows.FloatSingle
public import CertiLean.Contract.Rows.LeanFloat
public import CertiLean.Contract.Rows.LeanFloat32
public import CertiLean.Runtime.Header.Inline.CallSite
public import CertiLean.Runtime.Header.Inline.FloatCast
public import CertiLean.Simulation.Rows.Basic

import all Init.Data.BitVec.BasicAux
import all Init.Data.Float.Float
import all Init.Data.Float.Float32
import all Init.Data.SInt.Basic
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32
import all Init.Data.UInt.BasicAux

/-!
# Header rows of the casts of `double` and `float` to the fixed-width integers

`lean_float_to_uint8` … `lean_float_to_uint64` return
`0. <= a ? (a < 2 ^ N ? (uintN_t)a : UINTN_MAX) : 0` (`FloatCastClight.unsignedCast`), and
`Float.toUInt8` … `Float.toUInt64` truncate the float toward zero and clamp it to `[0, 2 ^ N - 1]`
(`UnpackedFloat.toInt 0 (2 ^ N - 1)`, `UInt8.ofNatClamp`). `lean_float_to_int8` …
`lean_float_to_int64` store `0` in a local `result` when `a != a`, otherwise
`low < a ? (a < 2 ^ (N - 1) ? (intN_t)a : INTN_MAX) : INTN_MIN` at the `double` `low`
`-2 ^ (N - 1) - 1` (at `N = 64` the literal is the `double` `-2 ^ 63`), and return
`(uintN_t)result` (`FloatCastClight.signedCast`); `Float.toInt8` … `Float.toInt64` clamp the
truncation to `[-2 ^ (N - 1), 2 ^ (N - 1) - 1]` (`UnpackedFloat.toInt`, `Int8.ofIntClamp`).
`lean_float32_to_uint8` … `lean_float32_to_int64` are the same texts on a `float a`, compared
with the same `double` bounds after the conversion of `a` to `double`, and
`Float32.toUInt8` … `Float32.toInt64` are the same functions of the unpacked value of the
`Float32`. The header rows `Tactic.Header.Float.computes_toUInt8` … `computes_toUInt64` and
`computes_toInt8` … `computes_toInt64`, and `Tactic.Header.Float32.computes_toUInt8` …
`computes_toInt64` (`@[header_row]`, `Tactic.Header.Row`), state that the body on the bits of `a`
returns the value of `Float.toUInt8 a` … (`Float32.toUInt8 a` …), for every `a`. They follow from
`computes_toUInt8_bits` …, the same on every bit pattern `w`: the body on the `double` of the bits
`w` returns the value of `Float.toUInt8 (Float.ofBits w)`. The source rows of the calls
(`Source.Rows.floatToUInt8` …) use these.
`lean_float_to_usize` and `lean_float32_to_usize` have no row: their bodies call
`lean_float_to_uint64` (`lean_float32_to_uint64`) on the LP64 targets, and a row's body has no
call. `lean_float_to_isize` and `lean_float32_to_isize` have no row: their bodies test
`sizeof(size_t)` first.

* `computes_cast_of`: for every body, every argument `value w` compared as the `double`
  `double w`, every lower test with its order facts on the unpacked value, every upper bound
  `high` with a finite positive canonical unpacked value, and every result `res` constant below
  `L` and from `U`: when the body returns `res 0` where `a != a` holds, `res L` where the lower
  test fails, `res U` where `a < high` fails, and `res i` where both hold and the concrete model's
  range check `floatToIntInRange` returns the truncation `i`, it returns `res (toInt L U u)` on
  `value w`, for the unpacked value `u` of `double w`. The unsigned rows test `0. <= a`, the
  signed ones `low < a`; the order facts are those of `Tactic.Header.FloatOrder`, proved once for
  every format and every bound;
* `computes_cast` (a `double` argument, its own `double`) and `computes_cast_single` (a `float`
  argument, compared after `Binary64.ofSingle`, with its NaN test `a != a` and its range check in
  `binary32`, by the exactness of the conversion, `Tactic.Header.FloatSingle`) are its instances
  on the bits of every `Float` and every `Float32`;
* `float_cast_row` (unsigned) and `float_signed_row` (signed) declare, at one width, the unpacked
  values of the bounds, their canonical forms and integral values and the two header rows (the
  `double` and the `float` source), from `computes_cast` or `computes_cast_single` and the
  `Computes` statements of the branches (by `header_computes`, and by `signed_computes` for the
  assignment of `result`, inside the proof of the row); each runs once per width;
* `cast_i8_signed_mod` and `cast_i16_signed_mod`: the sign extension of an `int` to `int8_t` or
  `int16_t` keeps the low byte or the low 16 bits, which the return of `result` reads.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.FloatCast

open Float.Model Float.Model.UnpackedFloat
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.FloatOrder

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The unpacked value of `0.` is the positive zero. -/
theorem zero_unpack : (Binary64.model 0).unpack = .zero .positive := rfl

/-- `a != a` on the bits `w` of a `double` is the negation of the IEEE equality of its unpacked
value with itself, which holds exactly when that value is not a NaN (`beq_self_iff`). -/
theorem notEqual_self (w : UInt64) :
    FloatFormat.notEqual w w = !(Binary64.model w).unpack.beq (Binary64.model w).unpack := rfl

/-- A `double` `w` with `w != w` is a NaN, so `0. <= w` fails. -/
theorem lessEqual_zero_of_notEqual {w : UInt64} (h : FloatFormat.notEqual w w = true) :
    FloatFormat.lessEqual 0 w = false := by
  have hnan : (Binary64.model w).unpack = .notANumber := Classical.byContradiction fun hn => by
    rw [notEqual_self, (beq_self_iff _).mpr hn] at h
    cases h
  simp only [FloatFormat.lessEqual, FloatModel.le, FloatFormat.model]; rw [Float.Model.le,
      zero_unpack, hnan] <;> rfl

/-- The body `f` returns `res (toInt L U u)` on the argument `value w`, for every word `w` of
`double` `double w` of unpacked value `u`, from its four branches at a lower test `lower` (on the
unpacked value, `lowerU`) and the upper bound `high` of canonical value `mh * 2 ^ eh`: `a != a`
holds (`res 0`); `lower a` fails (`res L`, where the truncation clamped to `[L, U]` is at most `L`
by `hbelow`, and `res` is constant up to `L`); `a < high` fails (`res U`, by `habove`, and `res`
is constant from `U`); or both hold and `floatToIntInRange Lr Hr` returns the truncation
`i ∈ [lo, Nh)` (`res i`, by `hin`). The unsigned casts test `0. <= a` (`toInt_of_le_false`,
`le_toInt`, `floatToIntInRange_eq`), and the signed ones `low < a` at a negative bound `low`
(`toInt_le`, `le_toInt_signed`, `floatToIntInRange_signed`); `lower` fails on a NaN in both. A
`double` argument is its own `double` (`computes_cast`), a `float` one is compared after its
conversion `Binary64.ofSingle` (`computes_cast_single`). -/
theorem computes_cast_of {W : Type} (value : W → Value) (double : W → UInt64)
    {f : Clight.Function} {res : Int → Value} {high : UInt64} {mh : Nat}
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
    (nan : ∀ w, FloatFormat.notEqual (double w) (double w) = true →
      Computes program runtime f [value w] (res 0))
    (below : ∀ w, FloatFormat.notEqual (double w) (double w) = false → lower (double w) = false →
      Computes program runtime f [value w] (res L))
    (above : ∀ w, FloatFormat.notEqual (double w) (double w) = false → lower (double w) = true →
      FloatFormat.less (double w) high = false → Computes program runtime f [value w] (res U))
    (cast : ∀ w i, FloatFormat.notEqual (double w) (double w) = false → lower (double w) = true →
      FloatFormat.less (double w) high = true →
      floatToIntInRange Lr Hr (Binary64.model (double w)).unpack = some i →
      lo ≤ i → i < Nh → Computes program runtime f [value w] (res i))
    (w : W) :
    Computes program runtime f [value w]
      (res ((Binary64.model (double w)).unpack.toInt L U)) := by
  have hhi : FloatFormat.less (double w) high =
      (Binary64.model (double w)).unpack.lt (.finite .positive mh eh hh) := by
    simp only [FloatFormat.less, FloatModel.lt, FloatFormat.model]; rw [Float.Model.lt,
        hhigh] <;> rfl
  cases h₀ : (Binary64.model (double w)).unpack.beq (Binary64.model (double w)).unpack
  · have hnan : (Binary64.model (double w)).unpack = .notANumber :=
      Classical.byContradiction fun hn => by
        rw [(beq_self_iff _).mpr hn] at h₀
        cases h₀
    rw [hnan]
    exact nan _ (by rw [notEqual_self, h₀]; rfl)
  · have hn : FloatFormat.notEqual (double w) (double w) = false := by
      rw [notEqual_self, h₀]; rfl
    cases h₁ : lowerU (Binary64.model (double w)).unpack
    · rw [hmin _ (hbelow _ h₀ h₁)]
      exact below _ hn ((hlower _).trans h₁)
    · cases h₂ : (Binary64.model (double w)).unpack.lt (.finite .positive mh eh hh)
      · rw [hmax _ (habove _ h₁ h₂)]
        exact above _ hn ((hlower _).trans h₁) (hhi.trans h₂)
      · obtain ⟨hr, hlr, hhr⟩ := hin _ h₁ h₂
        exact cast _ _ hn ((hlower _).trans h₁) (hhi.trans h₂) hr hlr hhr

/-- `computes_cast_of` at a `double` argument: the body returns `res (toInt L U u)` on every bit
pattern `w`, for the unpacked value `u` of `w`. -/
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
    (nan : ∀ w, FloatFormat.notEqual w w = true → Computes program runtime f [.float w] (res 0))
    (below : ∀ w, FloatFormat.notEqual w w = false → lower w = false →
      Computes program runtime f [.float w] (res L))
    (above : ∀ w, FloatFormat.notEqual w w = false → lower w = true →
      FloatFormat.less w high = false → Computes program runtime f [.float w] (res U))
    (cast : ∀ w i, FloatFormat.notEqual w w = false → lower w = true →
      FloatFormat.less w high = true → floatToIntInRange Lr Hr (Binary64.model w).unpack = some i →
      lo ≤ i → i < Nh → Computes program runtime f [.float w] (res i))
    (w : UInt64) :
    Computes program runtime f [.float w] (res ((Binary64.model w).unpack.toInt L U)) :=
  computes_cast_of .float (fun w => w) lower lowerU hlower hhigh hbelow habove hin hmin hmax
    nan below above cast w

/-- `computes_cast_of` at a `float` argument, compared after its conversion `Binary64.ofSingle`
to `double`: the body returns `res (toInt L U u)` on every bit pattern `w` of a `float`, for the
unpacked value `u` of `w`, from its branches at `w`, where `w != w` is the NaN test and the range
check is that of the truncation of `w` (`notEqual_ofSingle`, `floatToIntInRange_ofSingle` and
`toInt_ofSingle` of `Tactic.Header.FloatSingle`: the conversion is exact). -/
theorem computes_cast_single {f : Clight.Function} {res : Int → Value} {high : UInt64} {mh : Nat}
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
    (nan : ∀ w, FloatFormat.notEqual w w = true → Computes program runtime f [.single w] (res 0))
    (below : ∀ w, FloatFormat.notEqual w w = false → lower (Binary64.ofSingle w) = false →
      Computes program runtime f [.single w] (res L))
    (above : ∀ w, FloatFormat.notEqual w w = false → lower (Binary64.ofSingle w) = true →
      FloatFormat.less (Binary64.ofSingle w) high = false →
      Computes program runtime f [.single w] (res U))
    (cast : ∀ w i, FloatFormat.notEqual w w = false → lower (Binary64.ofSingle w) = true →
      FloatFormat.less (Binary64.ofSingle w) high = true →
      floatToIntInRange Lr Hr (Binary32.model w).unpack = some i →
      lo ≤ i → i < Nh → Computes program runtime f [.single w] (res i))
    (w : UInt32) :
    Computes program runtime f [.single w] (res ((Binary32.model w).unpack.toInt L U)) := by
  rw [← FloatSingle.toInt_ofSingle]
  exact computes_cast_of .single Binary64.ofSingle lower lowerU hlower hhigh hbelow habove hin
    hmin hmax (fun w h => nan w ((FloatSingle.notEqual_ofSingle w).symm.trans h))
    (fun w h => below w ((FloatSingle.notEqual_ofSingle w).symm.trans h))
    (fun w h => above w ((FloatSingle.notEqual_ofSingle w).symm.trans h))
    (fun w i h h₁ h₂ hr => cast w i ((FloatSingle.notEqual_ofSingle w).symm.trans h) h₁ h₂
      ((FloatSingle.floatToIntInRange_ofSingle Lr Hr w).symm.trans hr)) w

set_option hygiene false in
/-- `float_cast_row W "symbol" "symbol32" target bound e j U word H cast?` declares in the
namespace `Tactic.Header.FloatCast.W`, for the word `W` (`UInt8` …) of `Generate.widths`:
`bound_unpack` (the `double` of bits `bound` is `2 ^ 52 * 2 ^ e`), `bound_canonical`,
`bound_scaled` (its integral value is `2 ^ j`), `ofNatClamp_max` (`W.ofNatClamp` is constant from
`U = 2 ^ j - 1`), and the header rows `Tactic.Header.Float.computes_toW` of `Float.toW` and
`symbol` and `Tactic.Header.Float32.computes_toW` of `Float32.toW` and `symbol32`, from
`computes_cast` (`computes_cast_single`) at the test `0. <= a` and the `Computes` statements of the
branches of `FloatCastClight.unsignedCast` at `double` (`float`) and `target`, proved inside the
row (its cast branch returns `cast n`, or `n`, of the word `n` of `FloatFormat.toWord word
.unsigned a` (`FloatFormat.toWord`), and `FixedWord.repr i` is the word of the range check `[0,
H]`). -/
local macro "float_cast_row " W:ident symbol:str symbol32:str target:ident bound:num e:term:max
    j:num U:num word:ident H:term:max cast:(term:max)? : command => do
  let some w := Generate.width? W.getId | Lean.Macro.throwError "float_cast_row: not a word"
  let targetFn := Lean.mkIdent (`FloatCastClight.Target ++ target.getId)
  let field := "to" ++ w.type
  let wide := word.getId != `UInt32
  let wordType := word.getId
  let constructor := if wide then `Value.long else `Value.int
  let repr ← `((FixedWord.repr : Int → $word))
  let ofNatClamp := w.const "ofNatClamp"
  let value (n : Lean.Term) : Lean.MacroM Lean.Term := do w.value (← `($ofNatClamp $n))
  let castWord (n : Lean.Term) : Lean.MacroM Lean.Term := match cast with
    | some c => `($(Lean.mkIdent constructor) ($c $n))
    | none => `($(Lean.mkIdent constructor) $n)
  let reprSimp : Array Lean.Ident := (if cast.isSome then
      #[Lean.mkIdent `Word32.cast, Lean.mkIdent `FixedWidth.zeroExtend] else #[]) ++
    #[Lean.mkIdent `FixedWord.repr, Lean.mkIdent `FixedWidth.repr,
      Lean.mkIdent (if wide then `Word64.ofBits else `Word32.ofBits)]
  let lemmas ← (#[ofNatClamp, Lean.mkIdent `BitVec.toNat_ofNatClamp] ++ reprSimp).mapM
    fun l => `(Lean.Parser.Tactic.simpLemma| $l:ident)
  let toNatInj := Lean.mkIdent (wordType ++ `toNat_inj ++ `mp)
  -- The row at the source `Float` (`double`, bits `UInt64`) or `Float32` (`float`, bits `UInt32`,
  -- compared after `Binary64.ofSingle`).
  let mkRow (single : Bool) (symbol : Lean.StrLit) :
      Lean.MacroM (Lean.Command × Lean.Command) := do
    let source := if single then `Float32 else `Float
    let binary := if single then `Binary32 else `Binary64
    let sourceType := Lean.mkIdent
      (if single then `ScalarClight.float32Type else `ScalarClight.float64Type)
    let body ← `(FloatCastClight.unsignedCast $sourceType $targetFn first temporary)
    let row := Lean.mkIdent
      (`_root_.CertiLean.Tactic.Header ++ source ++ .mkSimple ("computes_" ++ field))
    let fn := Lean.mkIdent (source ++ .mkSimple field)
    let general := Lean.mkIdent
      (`_root_.CertiLean.Tactic.Header ++ source ++ .mkSimple ("computes_" ++ field ++ "_bits"))
    let float := Lean.mkIdent (source ++ `ofBits)
    let float_toBits := Lean.mkIdent
      (.str `CertiLean.Tactic.Header s!"Lean{source}" ++ `ofBits_toBits)
    let wordFn ← `(($(Lean.mkIdent `FloatFormat.toWord) $word))
    let model := Lean.mkIdent (binary ++ `model)
    let bits := Lean.mkIdent (if single then `UInt32 else `UInt64)
    let arg := Lean.mkIdent (if single then `Value.single else `Value.float)
    let x := Lean.mkIdent `w
    let double ← if single then `(Binary64.ofSingle $x) else pure x
    let castTheorem :=
      Lean.mkIdent (if single then `computes_cast_single else `computes_cast)
    let nanTest ← if single then `((FloatSingle.notEqual_ofSingle w).trans h) else `(h)
    let doc := Generate.docComment
      s!"`{symbol.getString}` on the bits of `a` returns the value of `{source}.{field} a`."
    let docBits := Generate.docComment s!"`{symbol.getString}` on every bit pattern `w` returns the \
      value of `{source}.{field}` of the float that `{source}.ofBits` reads from `w`."
    return (← `($docBits:docComment
      theorem $general (w : $bits) :
          Computes program runtime $body [$arg w] $(← w.value (← `($fn ($float w)))) := by
        have zero (w : $bits) (h : FloatFormat.lessEqual 0 $double = false) :
            Computes program runtime $body [$arg w] $(← value (Lean.Syntax.mkNumLit "0")) := by
          header_computes [h]
        have atMax (w : $bits) (h : FloatFormat.lessEqual 0 $double = true)
            (h₂ : FloatFormat.less $double $bound = false) :
            Computes program runtime $body [$arg w] $(← value U) := by
          header_computes [h, h₂]
        have word (w : $bits) (n : $(Lean.mkIdent wordType))
            (h : FloatFormat.lessEqual 0 $double = true)
                (h₂ : FloatFormat.less $double $bound = true)
            (h₃ : $wordFn .unsigned w = some n) :
            Computes program runtime $body [$arg w] $(← castWord (Lean.mkIdent `n)) := by
          header_computes [h, h₂, h₃]
        have inRange (w : $bits) (i : Int) (h : FloatFormat.lessEqual 0 $double = true)
            (h₂ : FloatFormat.less $double $bound = true)
            (hr : floatToIntInRange 0 $H ($model w).unpack = some i) (h₀ : 0 ≤ i)
            (hN : i < 2 ^ $j) :
            Computes program runtime $body [$arg w] $(← value (← `(i.toNat))) := by
          have h₃ : $wordFn .unsigned w = some ($repr i) :=
            (show $wordFn .unsigned w = (floatToIntInRange 0 $H ($model w).unpack).map $repr
              from rfl).trans (by rw [hr]; try rfl)
          rw [show $(← value (← `(i.toNat))) = $(← castWord (← `($repr i))) by
            congr 1
            apply $toNatInj
            simp [$lemmas,*]
            omega]
          exact word w _ h h₂ h₃
        exact $castTheorem (res := fun i => $(← value (← `(i.toNat)))) (L := 0) (U := $U)
          (lo := 0) (Lr := 0) (Hr := $H) (FloatFormat.lessEqual 0) (UnpackedFloat.zero .positive).le
          (fun _ => by simp only [FloatFormat.lessEqual, FloatModel.le,
              FloatFormat.model]; rw [Float.Model.le, zero_unpack] <;> rfl) bound_unpack
          (fun _ _ h₁ => Int.toNat_eq_zero.mp (toInt_of_le_false h₁))
          (fun _ h₁ h₂ => le_toInt bound_canonical bound_scaled (by decide) h₁ h₂)
          (fun _ h₁ h₂ => floatToIntInRange_eq bound_canonical bound_scaled h₁ h₂ (Int.le_refl 0)
            (by decide))
          (fun i h => by simp only [Int.toNat_eq_zero.mpr h, Int.toNat_zero])
          (fun i h => congrArg (fun x => $(← w.value (Lean.mkIdent `x)))
            ((ofNatClamp_max _ (by omega)).trans rfl))
          (fun w h => zero w (lessEqual_zero_of_notEqual $nanTest)) (fun w _ h => zero w h)
          (fun w _ h h₂ => atMax w h h₂) (fun w i _ h h₂ hr h₀ hN => inRange w i h h₂ hr h₀ hN) w),
      ← `($doc:docComment @[header_row $fn $symbol]
      theorem $row (a : $(Lean.mkIdent source)) :
          Computes program runtime $body [$arg a.toBits] $(← w.value (← `($fn a))) := by
        have onBits := $general (program := program) (runtime := runtime) (first := first)
          (temporary := temporary) a.toBits
        rwa [$float_toBits:ident] at onBits))
  let (bits64, row64) ← mkRow false symbol
  let (bits32, row32) ← mkRow true symbol32
  `(namespace $W
    attribute [local header_simp] FloatCastClight.unsignedCast $targetFn:ident
    variable {first temporary : Clight.Ident}
    /-- The `double` upper bound `2 ^ N` of the unsigned cast to this `N`-bit word unpacks to a
    positive finite float of significand `2 ^ 52`. -/
    theorem bound_unpack :
        (Binary64.model $bound).unpack = .finite .positive (2 ^ 52) $e (by decide) := rfl
    /-- The significand `2 ^ 52` and the exponent of the upper bound are in the canonical binary64
    form (`Canonical`). -/
    theorem bound_canonical : Canonical .binary64 (2 ^ 52) $e :=
      ⟨by decide, by decide, fun _ => by decide⟩
    /-- The upper bound scaled by `2 ^ (-minExponent)` (`scaled`) is `2 ^ N` times that factor:
    its integral value is `2 ^ N`. -/
    theorem bound_scaled :
        scaled .binary64 (2 ^ 52) $e = 2 ^ $j * 2 ^ (-Format.binary64.minExponent).toNat :=
      scaled_two_pow (by decide)
    /-- `ofNatClamp` of this word is constant from the word's maximum `2 ^ N - 1`. -/
    theorem ofNatClamp_max (n : Nat) (h : $U ≤ n) : $ofNatClamp n = $ofNatClamp $U := by
      simp only [$ofNatClamp:ident]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNatClamp]
      omega
    $bits64:command
    $row64:command
    $bits32:command
    $row32:command
    end $W)

float_cast_row UInt8 "lean_float_to_uint8" "lean_float32_to_uint8" uint8 0x4070000000000000 (-44) 8
  255 UInt32 (2 ^ 32 - 1) (Word32.cast .i8 .unsigned)
float_cast_row UInt16 "lean_float_to_uint16" "lean_float32_to_uint16" uint16 0x40F0000000000000
  (-36) 16 65535 UInt32 (2 ^ 32 - 1) (Word32.cast .i16 .unsigned)
float_cast_row UInt32 "lean_float_to_uint32" "lean_float32_to_uint32" uint32 0x41F0000000000000
  (-20) 32 4294967295 UInt32 (2 ^ 32 - 1)
float_cast_row UInt64 "lean_float_to_uint64" "lean_float32_to_uint64" uint64 0x43F0000000000000 12
  64 18446744073709551615 UInt64 (2 ^ 64 - 1)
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
      and_intros <;> first | trivial | exact castedValue_float64 _ | exact castedValue_float32 _
    · $body:tactic
      exact CallsReturn.tail fun _ => by header_exec [setVariable, $extra,*]))

set_option hygiene false in
/-- `float_signed_row W "symbol" "symbol32" target c ml el Nl d e Nh L U word Lr H cast?`
declares in the namespace `Tactic.Header.FloatCast.W`, for the signed word `W` (`Int8` …) of
`Generate.Signed.all`: `low_unpack` (the negation of the `double` of bits `c` is
`-(ml * 2 ^ el)`), `low_canonical`, `low_scaled` (its integral value is `-Nl`), `high_unpack`,
`high_canonical` and `high_scaled` for the upper bound of bits `d` (`2 ^ 52 * 2 ^ e`) of integral
value `Nh`, `ofIntClamp_min` and `ofIntClamp_max` (`W.ofIntClamp` is constant up to `L` and from
`U`), and the header rows `Tactic.Header.Float.computes_toW` of `Float.toW` and `symbol` and
`Tactic.Header.Float32.computes_toW` of `Float32.toW` and `symbol32`, from `computes_cast`
(`computes_cast_single`) at the test `low < a` and the `Computes` statements of the branches of
`FloatCastClight.signedCast` at `double` (`float`) and `target`, proved inside the row (its cast
branch returns `cast n`, or `n`, of the word `n` of `FloatFormat.toWord word .signed a`
(`FloatFormat.toWord`), and `FixedWord.repr i` is the word of the range check `[Lr, H]`). -/
local macro "float_signed_row " W:ident symbol:str symbol32:str target:ident c:num ml:term:max
    el:term:max
    Nl:num d:num e:term:max Nh:num L:term:max U:num word:ident Lr:term:max H:term:max
    cast:(term:max)? : command => do
  let some s := Generate.Signed.find? W.getId | Lean.Macro.throwError "float_signed_row: not a word"
  let targetFn := Lean.mkIdent (`FloatCastClight.SignedTarget ++ target.getId)
  let field := "to" ++ s.type
  let wide := word.getId != `UInt32
  let wordType := word.getId
  let constructor := if wide then `Value.long else `Value.int
  let repr ← `((FixedWord.repr : Int → $word))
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
    #[Lean.mkIdent `FixedWord.repr, Lean.mkIdent `FixedWidth.repr,
      Lean.mkIdent (if wide then `Word64.ofBits else `Word32.ofBits)]
  let lemmas ← (#[s.const "ofIntLE", s.const "ofInt", Lean.mkIdent `BitVec.toNat_ofInt] ++
    reprSimp).mapM fun l => `(Lean.Parser.Tactic.simpLemma| $l:ident)
  let extra : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) ← #[`cast_i8_signed_mod,
      `cast_i16_signed_mod, `ScalarClight.signedLongType, `Scalar.evaluateFloat,
      `Scalar.compareFloat].mapM fun l =>
    `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent l):ident)
  -- The row at the source `Float` (`double`, bits `UInt64`) or `Float32` (`float`, bits `UInt32`,
  -- compared after `Binary64.ofSingle`, with the NaN test `w != w` in `binary32`).
  let mkRow (single : Bool) (symbol : Lean.StrLit) :
      Lean.MacroM (Lean.Command × Lean.Command) := do
    let source := if single then `Float32 else `Float
    let binary := if single then `Binary32 else `Binary64
    let sourceType := Lean.mkIdent
      (if single then `ScalarClight.float32Type else `ScalarClight.float64Type)
    let body ← `(FloatCastClight.signedCast $sourceType $targetFn first result temporary)
    let row := Lean.mkIdent
      (`_root_.CertiLean.Tactic.Header ++ source ++ .mkSimple ("computes_" ++ field))
    let fn := Lean.mkIdent (source ++ .mkSimple field)
    let general := Lean.mkIdent
      (`_root_.CertiLean.Tactic.Header ++ source ++ .mkSimple ("computes_" ++ field ++ "_bits"))
    let float := Lean.mkIdent (source ++ `ofBits)
    let float_toBits := Lean.mkIdent
      (.str `CertiLean.Tactic.Header s!"Lean{source}" ++ `ofBits_toBits)
    let wordFn ← `(($(Lean.mkIdent `FloatFormat.toWord) $word))
    let model := Lean.mkIdent (binary ++ `model)
    let notEqual := Lean.mkIdent `FloatFormat.notEqual
    let bits := Lean.mkIdent (if single then `UInt32 else `UInt64)
    let arg := Lean.mkIdent (if single then `Value.single else `Value.float)
    let x := Lean.mkIdent `w
    let double ← if single then `(Binary64.ofSingle $x) else pure x
    let castTheorem :=
      Lean.mkIdent (if single then `computes_cast_single else `computes_cast)
    let doc := Generate.docComment
      s!"`{symbol.getString}` on the bits of `a` returns the value of `{source}.{field} a`."
    let docBits := Generate.docComment s!"`{symbol.getString}` on every bit pattern `w` returns the \
      value of `{source}.{field}` of the float that `{source}.ofBits` reads from `w`."
    return (← `($docBits:docComment
      theorem $general (distinct : first ≠ result) (w : $bits) :
          Computes program runtime $body [$arg w] $(← s.value (← `($fn ($float w)))) := by
        have nan (w : $bits) (h : $notEqual w w = true) :
            Computes program runtime $body [$arg w] $(← value (Lean.Syntax.mkNumLit "0")) := by
          signed_computes 1 [distinct, h, $extra,*]
        have atMin (w : $bits) (h : $notEqual w w = false)
            (h₂ : FloatFormat.less (FloatFormat.neg $c) $double = false) :
            Computes program runtime $body [$arg w] $(← value L) := by
          signed_computes 0 0 [distinct, h, h₂, $extra,*]
        have atMax (w : $bits) (h : $notEqual w w = false)
            (h₂ : FloatFormat.less (FloatFormat.neg $c) $double = true)
            (h₃ : FloatFormat.less $double $d = false) :
            Computes program runtime $body [$arg w] $(← value U) := by
          signed_computes 0 1 0 [distinct, h, h₂, h₃, $extra,*]
        have word (w : $bits) (n : $(Lean.mkIdent wordType))
            (h : $notEqual w w = false) (h₂ : FloatFormat.less (FloatFormat.neg $c) $double = true)
            (h₃ : FloatFormat.less $double $d = true) (h₄ : $wordFn .signed w = some n) :
            Computes program runtime $body [$arg w] $(← castWord (Lean.mkIdent `n)) := by
          signed_computes 0 1 1 [distinct, h, h₂, h₃, h₄, $extra,*]
        have inRange (w : $bits) (i : Int) (h : $notEqual w w = false)
            (h₂ : FloatFormat.less (FloatFormat.neg $c) $double = true)
            (h₃ : FloatFormat.less $double $d = true)
            (hr : floatToIntInRange $Lr $H ($model w).unpack = some i)
            (h₀ : 1 - ($Nl : Int) ≤ i) (hN : i < $Nh) :
            Computes program runtime $body [$arg w] $(← value (Lean.mkIdent `i)) := by
          have h₄ : $wordFn .signed w = some ($repr i) :=
            (show $wordFn .signed w = (floatToIntInRange $Lr $H ($model w).unpack).map $repr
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
        exact $castTheorem (res := fun n => $(← value (Lean.mkIdent `n))) (L := $L) (U := $U)
          (lo := 1 - $Nl) (Lr := $Lr) (Hr := $H) (FloatFormat.less (FloatFormat.neg $c))
          (UnpackedFloat.finite .negative $ml $el (by decide)).lt
          (fun _ => by simp only [FloatFormat.less, FloatModel.lt,
              FloatFormat.model]; rw [Float.Model.lt, low_unpack] <;> rfl) high_unpack
          (fun _ h₀ h₁ => toInt_le low_canonical low_scaled (by decide) h₀ h₁)
          (fun _ h₁ h₂ => le_toInt_signed (L := $L) high_canonical high_scaled (by decide) h₁ h₂)
          (fun _ h₁ h₂ => floatToIntInRange_signed (L := $L) (U := $U) low_canonical low_scaled
            high_canonical high_scaled h₁ h₂ (by decide) (by decide))
          (fun i h => congrArg (fun x => $(← s.value (Lean.mkIdent `x))) (ofIntClamp_min i h))
          (fun i h => congrArg (fun x => $(← s.value (Lean.mkIdent `x))) (ofIntClamp_max i h))
          nan atMin atMax inRange w),
      ← `($doc:docComment @[header_row $fn $symbol]
      theorem $row (distinct : first ≠ result) (a : $(Lean.mkIdent source)) :
          Computes program runtime $body [$arg a.toBits] $(← s.value (← `($fn a))) := by
        have onBits := $general (program := program) (runtime := runtime) (temporary := temporary)
          distinct a.toBits
        rwa [$float_toBits:ident] at onBits))
  let (bits64, row64) ← mkRow false symbol
  let (bits32, row32) ← mkRow true symbol32
  `(namespace $W
    attribute [local header_simp] FloatCastClight.signedCast $targetFn:ident
    variable {first result temporary : Clight.Ident}
    /-- The negation of the `double` constant of the lower test of the signed cast to this `N`-bit
    word, the bound `-2 ^ (N - 1) - 1` (`-2 ^ 63` at `N = 64`), unpacks to a negative finite
    float. -/
    theorem low_unpack : (Binary64.model (FloatFormat.neg $c)).unpack =
        .finite .negative $ml $el (by decide) := rfl
    /-- The significand and exponent of the lower bound are in the canonical binary64 form
    (`Canonical`). -/
    theorem low_canonical : Canonical .binary64 $ml $el :=
      ⟨by decide, by decide, fun _ => by decide⟩
    /-- The magnitude of the lower bound scaled by `2 ^ (-minExponent)` (`scaled`) is
    `2 ^ (N - 1) + 1` (`2 ^ 63` at `N = 64`) times that factor. -/
    theorem low_scaled :
        scaled .binary64 $ml $el = $Nl * 2 ^ (-Format.binary64.minExponent).toNat := by
      decide +kernel
    /-- The `double` upper bound `2 ^ (N - 1)` of the signed cast unpacks to a positive finite
    float of significand `2 ^ 52`. -/
    theorem high_unpack : (Binary64.model $d).unpack =
        .finite .positive (2 ^ 52) $e (by decide) := rfl
    /-- The significand `2 ^ 52` and the exponent of the upper bound are in the canonical
    binary64 form (`Canonical`). -/
    theorem high_canonical : Canonical .binary64 (2 ^ 52) $e :=
      ⟨by decide, by decide, fun _ => by decide⟩
    /-- The upper bound scaled by `2 ^ (-minExponent)` (`scaled`) is `2 ^ (N - 1)` times that
    factor: its integral value is `2 ^ (N - 1)`. -/
    theorem high_scaled :
        scaled .binary64 (2 ^ 52) $e = $Nh * 2 ^ (-Format.binary64.minExponent).toNat := by
      decide +kernel
    /-- The minimum of this signed word is `-2 ^ (N - 1)`. -/
    theorem minValue_toInt : ($minValue).toInt = $L := by decide
    /-- The maximum of this signed word is `2 ^ (N - 1) - 1`. -/
    theorem maxValue_toInt : ($maxValue).toInt = $U := by decide
    /-- `ofIntClamp` of this word is constant up to the word's minimum `-2 ^ (N - 1)`. -/
    theorem ofIntClamp_min (i : Int) (h : i ≤ $L) : $ofIntClamp i = $ofIntClamp $L := by
      by_cases hi : i = $L
      · rw [hi]
      · rw [show $ofIntClamp $L = $minValue by decide]
        unfold $ofIntClamp:ident
        rw [dite_eq_right (by rw [minValue_toInt]; omega)]
    /-- `ofIntClamp` of this word is constant from the word's maximum `2 ^ (N - 1) - 1`. -/
    theorem ofIntClamp_max (i : Int) (h : $U ≤ i) : $ofIntClamp i = $ofIntClamp $U := by
      by_cases hi : i = $U
      · rw [hi]
      · rw [show $ofIntClamp $U = $maxValue by decide]
        unfold $ofIntClamp:ident
        rw [dite_eq_left (by rw [minValue_toInt]; omega),
          dite_eq_right (by rw [maxValue_toInt]; omega)]
    $bits64:command
    $row64:command
    $bits32:command
    $row32:command
    end $W)

float_signed_row Int8 "lean_float_to_int8" "lean_float32_to_int8" int8 0x4060200000000000
  (129 * 2 ^ 45) (-45) 129 0x4060000000000000 (-45) 128 (-128) 127 UInt32
  (-(2 ^ 31)) (2 ^ 31 - 1) (fun n => Word32.cast .i8 .unsigned (Word32.cast .i8 .signed n))
float_signed_row Int16 "lean_float_to_int16" "lean_float32_to_int16" int16 0x40E0002000000000
  (32769 * 2 ^ 37) (-37) 32769 0x40E0000000000000 (-37) 32768 (-32768) 32767 UInt32
  (-(2 ^ 31)) (2 ^ 31 - 1) (fun n => Word32.cast .i16 .unsigned (Word32.cast .i16 .signed n))
float_signed_row Int32 "lean_float_to_int32" "lean_float32_to_int32" int32 0x41E0000000200000
  (2147483649 * 2 ^ 21) (-21) 2147483649 0x41E0000000000000 (-21) 2147483648 (-2147483648)
  2147483647 UInt32 (-(2 ^ 31)) (2 ^ 31 - 1)
float_signed_row Int64 "lean_float_to_int64" "lean_float32_to_int64" int64 0x43E0000000000000
  (2 ^ 52) 11 9223372036854775808 0x43E0000000000000 11 9223372036854775808 (-9223372036854775808)
  9223372036854775807 UInt64 (-(2 ^ 63)) (2 ^ 63 - 1)

end CertiLean.Tactic.Header.FloatCast
