/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Rows.Generate

/-!
# The lemmas of both binary formats, generated from one text

Lean's `Float.Model` (binary64) and `Float32.Model` (binary32) are two structures, over `UInt64`
and `UInt32`, with the same definitions over the format-generic `Float.Model.UnpackedFloat`
(`ofBits` is `pack (UnpackedFloat.unpack spec a.toBitVec)`, `add` is
`pack (UnpackedFloat.add spec a.unpack b.unpack)`, …); the concrete model's operations on the
bits (`FloatFormat.isNaN`, `quietNaN`, `binary`, `neg`, …, `CompCert.V318.Concrete`) are defined
once over the class `FloatFormat`, whose two instances read the bits through the two structures,
with the masks of each width (`Binary64.exponentMask`, `Binary32.exponentMask`, …). The facts about
`UnpackedFloat` are proved once for every format (`Tactic.Header.LeanFloat.pack_unpack` and the
others); the facts about the two structures and the two instances are generated here from one
text per fact, once per width:

* `float_model_theorems M F`, in the namespace of the lemmas of the model `M` (`Float.Model` or
  `Float32.Model`) of the float type `F` (`Float` or `Float32`), declares
  `model_ofBits_toBits` (`M.ofBits x.toBits = x`), `ofBits_toBits` (`F.ofBits x.toBits = x`),
  `model_eq_nan_of_isNaN` (a model whose `isNaN` holds is `M.nan`), `nan_unpack`, the eight NaN
  propagation lemmas `nan_add`, `add_nan`, …, `div_nan` (`M.add .nan y = .nan`, …), and
  `decide_lt`, `decide_le` (`F.decLt` and `F.decLe` decide by `F.lt` and `F.le`);
* `binary_word_theorems L M F spec U W n p k q`, in the namespace `Binary64` or `Binary32` of the
  concrete model, with `L` the namespace of the model lemmas of `M`, `U` the unsigned type and `W`
  the word type of the width `n`, `p` and `k` the widths of the mantissa and exponent fields and
  `q` the quiet bit, declares the mask lemmas of `isNaN`, `quietNaN` and `neg`
  (`exponent_of_and_exponentMask`, …, `sign_neg`), `unpack_of_isNaN`, `unpack_quietNaN`,
  `model_of_unpack`, `model_binary` (`binary operation` is the model's `operation` on the floats
  the bits read as, for an operation that returns the NaN at a NaN argument), `model_add`, …,
  `model_div`, `ofBits_add`, …, `ofBits_div` (`F.ofBits (add a b) = F.ofBits a + F.ofBits b`, …),
  `unpack_neg`, `model_neg`, `ofBits_neg` (`F.ofBits (neg v) = -F.ofBits v`) and the comparisons
  `equal_eq_beq`, `less_eq_lt`, `lessEqual_eq_le`, for every bit pattern.

The generated text is not hygienic: it names the masks of the width by the names of the
namespace it runs in and the operations by their names in `FloatFormat`, and the modules that run
the commands open `Float.Model` and `Float.Model.UnpackedFloat` (`Tactic.Header.LeanFloat`,
`Tactic.Header.LeanFloat32`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Header.Generate

open Lean Elab Command

/-- The constant `name` of the namespace `ns`. -/
def nsIdent (ns : Ident) (name : String) : Ident :=
  mkIdent (ns.getId ++ name.toName)

/-- The four arithmetic operations with the nouns of their results. -/
def floatOperations : List (String × String) :=
  [("add", "sum"), ("sub", "difference"), ("mul", "product"), ("div", "quotient")]

set_option hygiene false in
/-- `float_model_theorems M F` declares the lemmas of the model `M` of `F` (module docstring). -/
elab "float_model_theorems " M:ident F:ident : command => do
  let c := nsIdent M
  let packUnpack := mkIdent `CertiLean.Tactic.Header.LeanFloat.pack_unpack
  elabCommand (← `(
    /-- `ofBits` of the bits of a model is that model. -/
    theorem model_ofBits_toBits (x : $M) : $(c "ofBits") x.toBits = x := by
      obtain ⟨t, valid⟩ := x
      simp only [$(c "ofBits"):ident, $(c "pack"):ident, $(c "mk.injEq"):ident]
      rw [$packUnpack:ident valid]))
  elabCommand (← `(
    /-- `ofBits` of the bits of a float is that float. -/
    theorem ofBits_toBits (x : $F) : $(nsIdent F "ofBits") x.toBits = x :=
      congrArg $(nsIdent F "ofModel") (model_ofBits_toBits x.toModel)))
  elabCommand (← `(
    /-- A model whose `isNaN` holds is the NaN. -/
    theorem model_eq_nan_of_isNaN {x : $M} (h : x.isNaN = true) : x = $(c "nan") := by
      rw [← model_ofBits_toBits x]
      have hu : x.unpack = .notANumber := by
        revert h
        unfold $(c "isNaN"):ident
        cases x.unpack <;> simp [UnpackedFloat.isNaN]
      show $(c "pack") x.unpack = _
      rw [hu]; rfl))
  elabCommand (← `(
    /-- The NaN of the model unpacks to `UnpackedFloat.notANumber`. -/
    theorem nan_unpack : $(c "nan").unpack = .notANumber := rfl))
  for (op, noun) in floatOperations do
    let operation := c op
    elabCommand (← `(
      $(docComment s!"The {noun} of the NaN and a float is the NaN."):docComment
      theorem $(mkIdent (.mkSimple s!"nan_{op}")) (y : $M) : $operation .nan y = .nan := by
        unfold $operation:ident; rw [nan_unpack]; rfl))
    elabCommand (← `(
      $(docComment s!"The {noun} of a float and the NaN is the NaN."):docComment
      theorem $(mkIdent (.mkSimple s!"{op}_nan")) (x : $M) : $operation x .nan = .nan := by
        unfold $operation:ident; rw [nan_unpack]; cases x.unpack <;> rfl))
  elabCommand (← `(
    $(docComment (s!"`{F.getId}.decLt` decides `a < b` by the Boolean " ++
        s!"`{F.getId}.lt a b`.")):docComment
    theorem decide_lt (a b : $F) : decide (a < b) = a.lt b := by
      show decide (a.lt b = true) = a.lt b
      cases a.lt b <;> rfl))
  elabCommand (← `(
    $(docComment (s!"`{F.getId}.decLe` decides `a ≤ b` by the Boolean " ++
        s!"`{F.getId}.le a b`.")):docComment
    theorem decide_le (a b : $F) : decide (a ≤ b) = a.le b := by
      show decide (a.le b = true) = a.le b
      cases a.le b <;> rfl))

set_option hygiene false in
/-- `binary_word_theorems L M F spec U W n p k q` declares the lemmas of the concrete binary
operations of one width (module docstring). -/
elab "binary_word_theorems " L:ident M:ident F:ident spec:ident U:ident W:ident n:num p:num k:num
    q:num : command => do
  let lemma := nsIdent (mkIdent `CertiLean.Tactic.Header.LeanFloat)
  let s := Syntax.mkNumLit (toString (n.getNat - 1))
  let cmds : Array Command := #[
    ← `(
    /-- The exponent test of `isNaN`: the exponent field is all ones. -/
    theorem exponent_of_and_exponentMask {v : $W} (h : v &&& exponentMask = exponentMask) :
        BitVec.extractLsb' $p $k v.toBitVec = -BitVec.ofNat $k 1 := by
      have hb := congrArg $(nsIdent U "toBitVec") h
      rw [$(nsIdent U "toBitVec_and"):ident] at hb
      have hE : ∀ j < $k, exponentMask.toBitVec.getLsbD ($p + j) = true := by decide
      ext j hj
      have := congrArg (·.getLsbD ($p + j)) hb
      simp only [BitVec.getLsbD_and, hE j hj, Bool.and_true] at this
      rw [BitVec.getElem_extractLsb', BitVec.neg_one_eq_allOnes, BitVec.getElem_allOnes, this]),
    ← `(
    /-- The fraction test of `isNaN`: the mantissa field is not zero. -/
    theorem mantissa_of_and_fractionMask {v : $W} (h : v &&& fractionMask ≠ 0) :
        BitVec.extractLsb' 0 $p v.toBitVec ≠ BitVec.ofNat $p 0 := by
      intro hm
      apply h
      apply $(nsIdent U "toBitVec_inj").1
      rw [$(nsIdent U "toBitVec_and"):ident]
      have hF : ∀ i < $n, $p ≤ i → fractionMask.toBitVec.getLsbD i = false := by decide
      ext i hi
      by_cases hlt : i < $p
      · have := congrArg (·.getLsbD i) hm
        simp [hlt] at this
        have h1 : v.toBitVec[i] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact this
        simp [h1]
      · have h2 : fractionMask.toBitVec[i] = false := by
          rw [← BitVec.getLsbD_eq_getElem]; exact hF i hi (by omega)
        simp [h2]),
    ← `(
    /-- `quietNaN` keeps the exponent field. -/
    theorem exponent_quietNaN (v : $W) :
        BitVec.extractLsb' $p $k (FloatFormat.quietNaN v).toBitVec = BitVec.extractLsb' $p $k
            v.toBitVec := by
      have hQ : ∀ j < $k, quietMask.toBitVec.getLsbD ($p + j) = false := by decide
      ext j hj
      simp only [BitVec.getElem_extractLsb', FloatFormat.quietNaN, FloatFormat.quietMask,
          $(nsIdent U "toBitVec_or"):ident,
        BitVec.getLsbD_or, hQ j hj, Bool.or_false]),
    ← `(
    /-- The mantissa field of `quietNaN v` is not zero: its quiet bit is set. -/
    theorem mantissa_quietNaN (v : $W) :
        BitVec.extractLsb' 0 $p (FloatFormat.quietNaN v).toBitVec ≠ BitVec.ofNat $p 0 := by
      intro h
      have hQ : quietMask.toBitVec[$q] = true := by decide
      have := congrArg (·.getLsbD $q) h
      simp [FloatFormat.quietNaN, FloatFormat.quietMask, $(nsIdent U "toBitVec_or"):ident,
          hQ] at this),
    ← `(
    /-- A bit pattern that `isNaN` accepts unpacks to the NaN. -/
    theorem unpack_of_isNaN {v : $W} (h : FloatFormat.isNaN v = true) :
        UnpackedFloat.unpack $spec v.toBitVec = .notANumber :=
      have h := of_decide_eq_true h
      $(lemma "unpack_eq_notANumber") (exponent_of_and_exponentMask h.1)
        (mantissa_of_and_fractionMask h.2)),
    ← `(
    /-- The quieted bit pattern of a NaN unpacks to the NaN. -/
    theorem unpack_quietNaN {v : $W} (h : FloatFormat.isNaN v = true) :
        UnpackedFloat.unpack $spec (FloatFormat.quietNaN v).toBitVec = .notANumber :=
      have h := of_decide_eq_true h
      $(lemma "unpack_eq_notANumber")
        ((exponent_quietNaN v).trans (exponent_of_and_exponentMask h.1)) (mantissa_quietNaN v)),
    ← `(
    /-- A bit pattern that unpacks to the NaN reads as the NaN. -/
    theorem model_of_unpack {v : $W}
        (h : UnpackedFloat.unpack $spec v.toBitVec = .notANumber) : model v = .nan := by
      unfold model $(nsIdent M "ofBits"):ident; rw [h]; rfl),
    ← `(
    /-- **`binary` is the operation of the model on the floats the bits read as**, for an
    operation that returns the NaN when an argument is the NaN: the NaN results of `binary` (the
    quieted NaN argument, or `defaultNaN`) read as the NaN, and its other results are the bits of
    the model's result. -/
    theorem model_binary {operation : $M → $M → $M}
        (left : ∀ y, operation .nan y = .nan) (right : ∀ x, operation x .nan = .nan) (a b : $W) :
        model (FloatFormat.binary operation a b) = operation (model a) (model b) := by
      unfold FloatFormat.binary
      split
      · rename_i ha
        rw [model_of_unpack (unpack_quietNaN ha), model_of_unpack (unpack_of_isNaN ha), left]
      · split
        · rename_i hb
          rw [model_of_unpack (unpack_quietNaN hb), model_of_unpack (unpack_of_isNaN hb), right]
        · simp only
          split
          · rename_i hr
            rw [$(nsIdent L "model_eq_nan_of_isNaN"):ident (x := operation (model a) (model b)) hr]
            decide
          · exact $(nsIdent L "model_ofBits_toBits") _),
    ← `(
    /-- `neg` keeps the mantissa field. -/
    theorem mantissa_neg (v : $W) :
        BitVec.extractLsb' 0 $p (FloatFormat.neg v).toBitVec = BitVec.extractLsb' 0 $p v.toBitVec
            := by
      have hS : ∀ j < $p, signMask.toBitVec.getLsbD (0 + j) = false := by decide
      ext j hj
      simp only [BitVec.getElem_extractLsb', FloatFormat.neg, FloatFormat.signMask,
          $(nsIdent U "toBitVec_xor"):ident,
        BitVec.getLsbD_xor, hS j hj, Bool.xor_false]),
    ← `(
    /-- `neg` keeps the exponent field. -/
    theorem exponent_neg (v : $W) :
        BitVec.extractLsb' $p $k (FloatFormat.neg v).toBitVec = BitVec.extractLsb' $p $k
            v.toBitVec := by
      have hS : ∀ j < $k, signMask.toBitVec.getLsbD ($p + j) = false := by decide
      ext j hj
      simp only [BitVec.getElem_extractLsb', FloatFormat.neg, FloatFormat.signMask,
          $(nsIdent U "toBitVec_xor"):ident,
        BitVec.getLsbD_xor, hS j hj, Bool.xor_false]),
    ← `(
    /-- The sign that the sign field of `neg v` reads as is the opposite of the sign of `v`. -/
    theorem sign_neg (v : $W) :
        Sign.ofBitVec (BitVec.extractLsb' $s 1 (FloatFormat.neg v).toBitVec) =
          -Sign.ofBitVec (BitVec.extractLsb' $s 1 v.toBitVec) := by
      have hS : signMask.toBitVec[$s] = true := by decide
      have hx : BitVec.extractLsb' $s 1 (FloatFormat.neg v).toBitVec =
          BitVec.extractLsb' $s 1 v.toBitVec ^^^ 1#1 := by
        ext j hj
        obtain rfl : j = 0 := by omega
        simp [BitVec.getElem_extractLsb', FloatFormat.neg, FloatFormat.signMask,
            $(nsIdent U "toBitVec_xor"):ident, hS]
      rw [hx]
      generalize BitVec.extractLsb' $s 1 v.toBitVec = x
      have : x = 0#1 ∨ x = 1#1 := by
        have := x.isLt
        rcases Nat.lt_or_ge x.toNat 1 with h | h
        · left; apply BitVec.eq_of_toNat_eq; simp; omega
        · right; apply BitVec.eq_of_toNat_eq; simp; omega
      rcases this with rfl | rfl <;> decide),
    ← `(
    /-- `neg v` unpacks to the negation of the unpacking of `v`. -/
    theorem unpack_neg (v : $W) :
        UnpackedFloat.unpack $spec (FloatFormat.neg v).toBitVec =
          (UnpackedFloat.unpack $spec v.toBitVec).neg :=
      $(lemma "unpack_of_neg_sign") (mantissa_neg v) (exponent_neg v) (sign_neg v)),
    ← `(
    /-- **`neg v` reads as the negation of the float `v` reads as**, for every bit pattern (a NaN
    reads as the NaN, whatever its sign bit). -/
    theorem model_neg (v : $W) : model (FloatFormat.neg v) = -model v := by
      show $(nsIdent M "pack") (UnpackedFloat.unpack $spec (FloatFormat.neg v).toBitVec) =
        $(nsIdent M "pack") (UnpackedFloat.unpack $spec
          ($(nsIdent U "ofBitVec") (UnpackedFloat.pack $spec
            (UnpackedFloat.unpack $spec v.toBitVec))).toBitVec).neg
      rw [unpack_neg, $(nsIdent U "toBitVec_ofBitVec"):ident]
      by_cases h : UnpackedFloat.unpack $spec v.toBitVec = .notANumber
      · rw [h]; rfl
      · rw [$(lemma "pack_unpack"):ident ($(lemma "valid_of_unpack_ne") h)]),
    ← `(
    $(docComment s!"`{F.getId}.ofBits (FloatFormat.neg v) = -{F.getId}.ofBits v`."):docComment
    theorem ofBits_neg (v : $W) : $(nsIdent F "ofBits") (FloatFormat.neg v) =
        -$(nsIdent F "ofBits") v :=
      congrArg $(nsIdent F "ofModel") (model_neg v)),
    ← `(
    $(docComment s!"`equal x y` is `{F.getId}.beq` of the floats that `{F.getId}.ofBits` reads \
      from `x` and `y`."):docComment
    theorem equal_eq_beq (x y : $W) :
        FloatFormat.equal x y = ($(nsIdent F "ofBits") x == $(nsIdent F "ofBits") y) := rfl),
    ← `(
    $(docComment s!"`less x y` is `{F.getId}.lt` of the floats that `{F.getId}.ofBits` reads \
      from `x` and `y`."):docComment
    theorem less_eq_lt (x y : $W) :
        FloatFormat.less x y = ($(nsIdent F "ofBits") x).lt ($(nsIdent F "ofBits") y) := by
      show $(nsIdent M "lt") (model x) (model y) =
        decide ($(nsIdent M "lt") (model x) (model y) = true)
      cases $(nsIdent M "lt") (model x) (model y) <;> rfl),
    ← `(
    $(docComment s!"`lessEqual x y` is `{F.getId}.le` of the floats that `{F.getId}.ofBits` \
      reads from `x` and `y`."):docComment
    theorem lessEqual_eq_le (x y : $W) :
        FloatFormat.lessEqual x y = ($(nsIdent F "ofBits") x).le ($(nsIdent F "ofBits") y) := by
      show $(nsIdent M "le") (model x) (model y) =
        decide ($(nsIdent M "le") (model x) (model y) = true)
      cases $(nsIdent M "le") (model x) (model y) <;> rfl)]
  for cmd in cmds do elabCommand cmd
  for (op, noun) in floatOperations do
    let name := mkIdent (.mkSimple s!"model_{op}")
    let operation := mkIdent (`FloatFormat ++ Name.mkSimple op)
    let symbol := match op with
      | "add" => "+" | "sub" => "-" | "mul" => "*" | _ => "/"
    elabCommand (← `(
      $(docComment s!"`{op} a b` reads as the {noun} of the floats `a` and `b` read as."):docComment
      theorem $name (a b : $W) :
          model ($operation a b) = $(nsIdent M op) (model a) (model b) :=
        model_binary $(nsIdent L s!"nan_{op}") $(nsIdent L s!"{op}_nan") a b))
    let ofBits := nsIdent F "ofBits"
    let statement ← match op with
      | "add" => `($ofBits ($operation a b) = $ofBits a + $ofBits b)
      | "sub" => `($ofBits ($operation a b) = $ofBits a - $ofBits b)
      | "mul" => `($ofBits ($operation a b) = $ofBits a * $ofBits b)
      | _ => `($ofBits ($operation a b) = $ofBits a / $ofBits b)
    elabCommand (← `(
      $(docComment s!"`{F.getId}.ofBits ({op} a b) = {F.getId}.ofBits a {symbol} \
        {F.getId}.ofBits b`."):docComment
      theorem $(mkIdent (.mkSimple s!"ofBits_{op}")) (a b : $W) : $statement :=
        congrArg $(nsIdent F "ofModel") ($name a b)))

end CertiLean.Tactic.Header.Generate
