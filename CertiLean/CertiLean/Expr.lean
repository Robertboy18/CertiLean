/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Composites
import CertiLean.Memory
import LeanCodegen.CompCert.V318.Semantics.Eval

/-!
# Expressions: our evaluation is CompCert4Lean's

For every checked program, every runtime and every expression: if our Clight semantics
(`ClightSemantics.EvalExpr` and `EvalLValue` in `clightModel`) evaluates an expression, then
CompCert4Lean's (`Clight.eval_expr`, `Clight.eval_lvalue`) evaluates its translation to the
translated value or location (`eval_expr_val`, `eval_lvalue_val`). The premises are `Agrees`
(composite environments, local variables, temporaries, global symbols and memories).

The direction is forward only: where our evaluation is stuck, nothing is claimed. Reads through a
bitfield (`deref_loc_val`) rest on `bitfield_extract`: our extraction is `Cop.bitfield_extract` on
the carrier word.
-/

namespace CertiLean.Expr

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean.Cfrontend CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ intOfZ_zOfInt)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat Z.le Z.lt Z.add)
open Translate (ident type int32 int64)
open Values (val)

/-- The type of a translated expression is the translation of its type, for every expression. -/
theorem typeof_expr (a : Clight.Expr) : Clight.typeof (Translate.expr a) = type a.typeOf := by
  cases a <;> rfl

/-- `Ptrofs.repr` of an integer is the word of our offset of it, for every integer. -/
theorem repr_ofInt (z : Int) :
    Integers.Ptrofs.repr (zOfInt z) = int64 (Offset.ofInt z) := by
  have e : (Offset.ofInt z).toBitVec = BitVec.ofInt 64 z := by
    apply BitVec.eq_of_toNat_eq
    simp only [Offset.ofInt, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', BitVec.toNat_ofInt]
    omega
  rw [Words.int64_eq, e]
  exact (Words.word_ofInt z).symm

/-- Our offset `o` plus the offset of an integer `z` is `Ptrofs.add` of the word of `o` and
`Ptrofs.repr z`, for every offset and integer. -/
theorem repr_add (o : Offset) (z : Int) :
    Integers.Ptrofs.repr (Z.of_nat (Offset.add o (Offset.ofInt z)).toNat) =
      Integers.Ptrofs.add (Integers.Ptrofs.repr (Z.of_nat o.toNat))
        (Integers.Ptrofs.repr (zOfInt z)) :=
  (Words.word_add o.toBitVec (Offset.ofInt z).toBitVec).trans
    (congrArg (Integers.Ptrofs.add _) (repr_ofInt z).symm)

/-- For every size, signedness, position `p ≥ 0` and width `w > 0` with `p + w ≤ 32`, and every
carrier word `c`, `Cop.bitfield_extract` of the word of `c` is the word of our
`Memory.extractBitfield`. -/
theorem bitfield_extract (s : Clight.IntSize) (g : Clight.Signedness) {p w : Int}
    (hp : 0 ≤ p) (hw : 0 < w) (hpw : p + w ≤ 32) (c : UInt32) :
    Cop.bitfield_extract (Translate.intsize s) (Translate.signedness g) (zOfInt p) (zOfInt w)
        (int32 c) = int32 (Memory.extractBitfield s g p w c) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, w = ((n + 1 : Nat) : Int) := ⟨w.toNat - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : Nat, p = (k : Int) := ⟨p.toNat, by omega⟩
  have hk : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    omega
  have sh := Words.word_shru c.toBitVec (BitVec.ofNat 32 k)
  rw [hk, Words.word_ofNat] at sh
  have cond : ((private% CompCert4Lean.Cfrontend.Cop.intsizeEq) (Translate.intsize s) .IBool ||
      (private% CompCert4Lean.Cfrontend.Cop.signednessEq) (Translate.signedness g) .Unsigned) =
      decide (s = .ibool ∨ g = .unsigned) := by
    cases s <;> cases g <;> rfl
  unfold Cop.bitfield_extract Memory.extractBitfield Cop.first_bit
  simp only [Int.toNat_natCast, cond, decide_eq_true_eq, CompCert4Lean.X86_64.Archi.big_endian,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hc : s = .ibool ∨ g = .unsigned <;> simp only [hc, ↓reduceIte]
  · exact (congrArg (Integers.WordCore.zero_ext _) sh.symm).trans
      (Words.word_zero_ext (n + 1) _).symm
  · exact (congrArg (Integers.WordCore.sign_ext _) sh.symm).trans (Words.word_sign_ext n _).symm

/-- The carrier chunk of a bitfield is CompCert4Lean's. -/
theorem chunk_for_carrier (s : Clight.IntSize) :
    Translate.chunk (Memory.bitfieldCarrierChunk s) =
      Cop.chunk_for_carrier (Translate.intsize s) := by
  cases s <;> rfl

/-- The carrier width of a bitfield is CompCert4Lean's. -/
theorem bitsize_carrier (s : Clight.IntSize) :
    Cop.bitsize_carrier (Translate.intsize s) = zOfInt (Memory.bitfieldCarrierWidth s) := by
  cases s <;> rfl

/-- For every size `s`, signedness `g`, position `p` and width `w` that pass our range check:
the side conditions of CompCert4Lean's `load_bitfield` and `store_bitfield` hold at the
translated size, position and width, and the translated signedness of the value type of the
field is the one they require. -/
theorem bitfield_conditions {s : Clight.IntSize} (g : Clight.Signedness) {p w : Int}
    (hr : Memory.bitfieldRangeValid s p w = true) :
    Z.le (zOfInt 0) (zOfInt p) ∧
      (Z.lt (zOfInt 0) (zOfInt w) ∧
        Z.le (zOfInt w) (Ctypes.bitsize_intsize (Translate.intsize s))) ∧
      Z.le (Z.add (zOfInt p) (zOfInt w)) (Cop.bitsize_carrier (Translate.intsize s)) ∧
      Translate.signedness (Memory.bitfieldValueSignedness s g w) =
        (if (private% CompCert4Lean.Cfrontend.Cop.zltBool) (zOfInt w)
          (Ctypes.bitsize_intsize (Translate.intsize s)) then .Signed
        else Translate.signedness g) := by
  simp only [Memory.bitfieldRangeValid, decide_eq_true_eq] at hr
  obtain ⟨hp, hw, hws, hpw⟩ := hr
  refine ⟨Words.le_iff.mpr hp, ⟨Words.lt_iff.mpr hw, ?_⟩, ?_, ?_⟩
  · rw [Composites.bitsize_intsize]
    exact Words.le_iff.mpr hws
  · rw [Words.zOfInt_add, bitsize_carrier]
    exact Words.le_iff.mpr hpw
  · rw [Cast.zlt_bool, Composites.bitsize_intsize, intOfZ_zOfInt, intOfZ_zOfInt]
    unfold Memory.bitfieldValueSignedness
    by_cases hc : w < bitSizeOfIntSize s <;>
      simp only [hc, ↓reduceIte, decide_true, decide_false] <;> rfl

/-- For every type `t`, block `b`, offset `o` and bitfield `bf`, in memories that agree: if our
`dereferenceLocation` reads `v`, then `Clight.deref_loc` reads `val v` at the translated location
(by value, by reference, by copy or through a bitfield). -/
theorem deref_loc_val {memory : Memory.State} {m : Mem.mem} (h : CertiLean.Memory.Agrees memory m)
    {t : Clight.CType} {b : Block} {o : Offset} {bf : Bitfield} {v : Value}
    (hd : Memory.dereferenceLocation t memory b o bf = some v) :
    Clight.deref_loc (type t) m (ident b) (Integers.Ptrofs.repr (Z.of_nat o.toNat))
      (Composites.bitfield bf) (val v) := by
  cases bf with
  | full =>
    unfold Memory.dereferenceLocation at hd
    cases k : accessMode t with
    | byValue c =>
      rw [k] at hd
      exact .deref_loc_value (Translate.chunk c) _ (by rw [Composites.access_mode, k]; rfl)
        (CertiLean.Memory.loadv h hd)
    | byReference =>
      rw [k] at hd
      cases hd
      exact .deref_loc_reference (by rw [Composites.access_mode, k]; rfl)
    | byCopy =>
      rw [k] at hd
      cases hd
      exact .deref_loc_copy (by rw [Composites.access_mode, k]; rfl)
    | byNothing =>
      rw [k] at hd
      cases hd
  | bits size sg pos width =>
    cases t <;> simp only [Memory.dereferenceLocation, reduceCtorEq] at hd
    rename_i vs vg a
    split at hd
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hr, rfl⟩, rfl⟩ := hc
      obtain ⟨c0, c1, c2, c3⟩ := bitfield_conditions sg hr
      simp only [Memory.bitfieldRangeValid, decide_eq_true_eq] at hr
      obtain ⟨hp, hw, -, hpw⟩ := hr
      split at hd
      next carrier hl =>
        cases hd
        have hpw32 : pos + width ≤ 32 := by
          cases vs <;> simp only [Memory.bitfieldCarrierWidth] at hpw <;> omega
        have hl' := CertiLean.Memory.loadv h hl
        rw [chunk_for_carrier] at hl'
        show Clight.deref_loc _ _ _ _ _ (.Vint (int32 _))
        rw [← bitfield_extract vs sg hp hw hpw32 carrier]
        exact .deref_loc_bitfield _ _ _ _ _
          (.load_bitfield_intro _ _ _ _ _ _ _ _ _ c0 c1 c2 c3 hl')
      next => cases hd
    next => cases hd

/-- Our local variables agree with CompCert4Lean's local environment `e`: every identifier is bound
to the translated block and type, or unbound in both. -/
def Locals (locals : ClightSemantics.LocalEnvironmentData Block) (e : Clight.env) : Prop :=
  ∀ i, PTree.get (ident i) e = (locals.lookup i).map fun p => (ident p.1, type p.2)

/-- Every temporary we hold is held translated in `le` (not conversely). -/
def Temps (temps : Clight.Ident → Option Value) (le : Clight.temp_env) : Prop :=
  ∀ i v, temps i = some v → PTree.get (ident i) le = some (val v)

/-- Every global symbol of `program` that we find is found in `ge` at the translated block. -/
def Symbols (program : CheckedProgram) (ge : Clight.genv) : Prop :=
  ∀ i b, (Global.ofProgram program.input).findSymbol i = some b →
    CompCert4Lean.Common.Globalenvs.Genv.find_symbol ge.genv_genv (ident i) = some (ident b)

/-- Our evaluation context agrees with CompCert4Lean's: the composite environments, the local
variables (`Locals`), the temporaries (`Temps`), the global symbols (`Symbols`) and the memories
agree. -/
structure Agrees (program : CheckedProgram) (ge : Clight.genv)
    (locals : ClightSemantics.LocalEnvironmentData Block) (temps : Clight.Ident → Option Value)
    (memory : Memory.State) (e : Clight.env) (le : Clight.temp_env) (m : Mem.mem) : Prop where
  composites : Composites.Agree program.composites ge.genv_cenv
  locals : Locals locals e
  temps : Temps temps le
  symbols : Symbols program ge
  memory : CertiLean.Memory.Agrees memory m

open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)

variable [BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)]
  {program : CheckedProgram} {runtime : Runtime.Interface} {ge : Clight.genv}
  {locals : ClightSemantics.LocalEnvironmentData Block} {temps : Clight.Ident → Option Value}
  {memory : Memory.State} {e : Clight.env} {le : Clight.temp_env} {m : Mem.mem}

mutual

/-- **Expressions agree.** For every checked program, runtime and expression `a`, given `Agrees`: if
our semantics evaluates `a` to `v`, CompCert4Lean's evaluates the translation of `a` to `val v`. -/
theorem eval_expr_val (h : Agrees program ge locals temps memory e le m) :
    ∀ {a : Clight.Expr} {v : Value},
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory a v →
        Clight.eval_expr ge e le m (Translate.expr a) (val v)
  | _, _, .constInt => .const_int _ _
  | _, _, .constFloat => .const_float _ _
  | _, _, .constSingle => .const_single _ _
  | _, _, .constLong => .const_long _ _
  | _, _, .temp hl => .eval_Etempvar _ _ _ (h.temps _ _ hl)
  | _, _, .addressOf hl => .eval_Eaddrof _ _ _ _ (eval_lvalue_val h hl)
  | _, _, .unary hv ho => .unary _ _ _ _ _ (eval_expr_val h hv) (by
      rw [typeof_expr]
      exact (Cast.sem_unary_val (CertiLean.Memory.valid h.memory _).weak _ _ _).trans
        (congrArg (Option.map val) ho))
  | _, _, .binary hl hr ho =>
      .binary _ _ _ _ _ _ _ (eval_expr_val h hl) (eval_expr_val h hr) (by
        rw [typeof_expr, typeof_expr]
        exact Cast.sem_binary_val (CertiLean.Memory.valid h.memory _)
          (Composites.sizeof h.composites) ho)
  | _, _, .cast hv hc => .cast _ _ _ _ (eval_expr_val h hv) (by
      rw [typeof_expr]
      exact Cast.sem_cast_val (CertiLean.Memory.valid h.memory _).weak hc)
  | _, _, .sizeOf (measured := t) (type := t') => by
      have k := Clight.eval_expr.sizeof_type (ge := ge) (e := e) (le := le) (m := m)
        (type t) (type t')
      rw [Composites.sizeof h.composites, repr_ofInt, Cast.vptrofs_int64] at k
      exact k
  | _, _, .alignOf (measured := t) (type := t') => by
      have k := Clight.eval_expr.alignof_type (ge := ge) (e := e) (le := le) (m := m)
        (type t) (type t')
      rw [Composites.alignof h.composites, repr_ofInt, Cast.vptrofs_int64] at k
      exact k
  | _, _, .lvalue hl hd => .eval_Elvalue _ _ _ _ _ (eval_lvalue_val h hl) (by
      rw [typeof_expr]
      exact deref_loc_val h.memory hd)

/-- **L-values agree.** For every checked program, runtime and expression `a`, given `Agrees`: if
our semantics evaluates `a` as an l-value to block `b`, offset `o` and bitfield `bf`,
CompCert4Lean's evaluates the translation of `a` to `ident b`, the word of `o` and the translated
bitfield. -/
theorem eval_lvalue_val (h : Agrees program ge locals temps memory e le m) :
    ∀ {a : Clight.Expr} {b : Block} {o : Offset} {bf : Bitfield},
      ClightSemantics.EvalLValue (clightModel program runtime) locals temps memory a b o bf →
        Clight.eval_lvalue ge e le m (Translate.expr a) (ident b)
          (Integers.Ptrofs.repr (Z.of_nat o.toNat)) (Composites.bitfield bf)
  | _, _, _, _, .local hl => .eval_Evar_local _ _ _ (by
      rw [h.locals]; rw [show locals.lookup _ = _ from hl]; rfl)
  | _, _, _, _, .global hl hg =>
      .eval_Evar_global _ _ _ (by rw [h.locals]; rw [show locals.lookup _ = _ from hl]; rfl)
        (h.symbols _ _ hg)
  | _, _, _, _, .dereference hp => .eval_Ederef _ _ _ _ (eval_expr_val h hp)
  | _, _, _, _, .structField hp ht hf => by
      obtain ⟨co, δ, hco, hoff, rfl⟩ := Composites.struct_field h.composites hf
      refine (congrArg (fun x => Clight.eval_lvalue ge e le m _ _ x _) (repr_add _ δ)).mpr ?_
      exact .eval_Efield_struct _ _ _ _ _ _ co _ _ _ (eval_expr_val h hp)
        (by rw [typeof_expr, ht]; rfl) hco hoff
  | _, _, _, _, .unionField hp ht hf => by
      obtain ⟨co, δ, hco, hoff, rfl⟩ := Composites.union_field h.composites hf
      refine (congrArg (fun x => Clight.eval_lvalue ge e le m _ _ x _) (repr_add _ δ)).mpr ?_
      exact .eval_Efield_union _ _ _ _ _ _ co _ _ _ (eval_expr_val h hp)
        (by rw [typeof_expr, ht]; rfl) hco hoff

end

/-! ## Checks -/

/-- A checked program with no composites, no definitions and no public names (a witness for the
relations of this package). -/
def blank : CheckedProgram where
  input := { compositeTypes := [], definitions := [], publicNames := [], main := .one }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- No local variables. -/
def noLocals : ClightSemantics.LocalEnvironmentData Block where
  lookup _ := .none
  elements := []
  elementsOrdered := .nil
  elementsLookup _ _ := by simp

/-- `Agrees` is satisfiable: at the program `blank`, with no locals or temporaries, the empty global
environments and the empty memories. -/
example : Agrees blank ⟨CompCert4Lean.Common.Globalenvs.Genv.empty_genv _ _ [], PTree.empty _⟩
    noLocals (fun _ => .none) Concrete.Memory.empty (PTree.empty _) (PTree.empty _) Mem.empty where
  composites := Composites.Agree.empty
  locals _ := rfl
  temps _ _ h := by cases h
  symbols _ _ h := by cases h
  memory := CertiLean.Memory.empty

end CertiLean.Expr
