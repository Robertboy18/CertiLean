/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Semantics
public import CertiLean.Source.Program

import all Lean.Compiler.LCNF.Basic

@[expose] public section

/- The `simp` calls below realize `Lean.Compiler.LCNF.Alt.alt.congr_simp` and `Alt.ctorAlt.congr_simp`;
no proof term references them. `Impure.Semantics` realizes both too: importing it keeps one copy of each. -/

/-!
# The guard: deciding `Program.WF` and `Program.InFragment`

`Guard.check P` is a Boolean function written by structural recursion through the nested
`Array (Alt _)` and the join-point declarations of `Code`, so the kernel evaluates it on a
recorded program (`by decide`).
`Guard.check_sound : Guard.check P = true → P.WF ∧ P.InFragment` makes the result usable by a
certificate (`Source.Check.guard`). The guard establishes structural well-formedness and fragment
membership only; agreement with the kernel definition comes from the `Source.Step` proofs of a
certificate.
-/

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source.Guard

/-- `true` when no element of the list occurs twice. -/
def nodup : List Name → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodup l

/-- `nodup` is sound. -/
theorem nodup_sound : ∀ {l : List Name}, nodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      simp only [nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_sound h.2⟩
      exact Bool.noConfusion (h.1.symm.trans (List.contains_iff_mem.2 hm))

/-- `true` for the literals of F0⁻. -/
def litOk : LitValue → Bool
  | .nat _ | .uint8 _ | .uint32 _ => true
  | .str _ | .uint16 _ | .uint64 _ | .usize _ => false

/-- `true` for the `let` values of F0⁻. -/
def letValueOk (callable : Name → Bool) : LetValue .impure → Bool
  | .lit l => litOk l
  | .fap f _ _ => callable f
  | .erased | .fvar .. | .ctor .. | .oproj .. | .uproj .. | .sproj .. | .pap .. | .reset ..
  | .reuse .. | .box .. | .unbox .. | .isShared .. => false

mutual
/-- `true` for the code forms of `CodeInFragment`. -/
def codeOk (callable : Name → Bool) : Code .impure → Bool
  | .let d k => letValueOk callable d.value && codeOk callable k
  | .cases ⟨_, _, _, alts⟩ => altsOk callable alts
  | .return _ => true
  | .jp (.mk _ _ _ _ b) k => codeOk callable b && codeOk callable k
  | .jmp .. => true
  | .fun .. | .unreach .. | .oset .. | .uset .. | .sset .. | .setTag ..
  | .inc .. | .dec .. | .del .. => false
  termination_by structural c => c

/-- `true` when every alternative is in the fragment. -/
def altsOk (callable : Name → Bool) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListOk callable alts
  termination_by structural alts => alts

/-- `true` when every alternative of the list is in the fragment. -/
def altListOk (callable : Name → Bool) : List (Alt .impure) → Bool
  | [] => true
  | alt :: alts => altOk callable alt && altListOk callable alts
  termination_by structural alts => alts

/-- `true` when the code of an alternative is in the fragment. -/
def altOk (callable : Name → Bool) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt _ k _ => codeOk callable k
  | .default k => codeOk callable k
  termination_by structural alt => alt
end

/-- `litOk` is sound. -/
theorem litOk_sound {l : LitValue} (h : litOk l = true) : LitInFragment l := by
  cases l <;> first | exact .nat _ | exact .uint8 _ | exact .uint32 _ | simp [litOk] at h

/-- `letValueOk` is sound. -/
theorem letValueOk_sound {callable : Name → Bool} {v : LetValue .impure}
    (h : letValueOk callable v = true) : LetInFragment (callable · = true) v := by
  cases v with
  | lit l => exact .lit (litOk_sound h)
  | fap f args _ => exact .fap h
  | _ => first | contradiction | simp [letValueOk] at h

mutual
/-- `codeOk` is sound. -/
theorem codeOk_sound (callable : Name → Bool) :
    ∀ c : Code .impure, codeOk callable c = true → CodeInFragment (callable · = true) c
  | .let d k, h => by
      simp only [codeOk, Bool.and_eq_true] at h
      exact .let (letValueOk_sound h.1) (codeOk_sound callable k h.2)
  | .cases ⟨_, _, _, alts⟩, h => .cases (altsOk_sound callable alts h)
  | .return x, _ => .return x
  | .jp (.mk _ _ _ _ b) k, h => by
      simp only [codeOk, Bool.and_eq_true] at h
      exact .jp (codeOk_sound callable b h.1) (codeOk_sound callable k h.2)
  | .jmp x args, _ => .jmp x args
  | .fun .., h | .unreach .., h | .oset .., h | .uset .., h
  | .sset .., h | .setTag .., h | .inc .., h | .dec .., h | .del .., h => by
      simp [codeOk] at h
  termination_by structural c _ => c

/-- `altsOk` is sound. -/
theorem altsOk_sound (callable : Name → Bool) :
    ∀ alts : Array (Alt .impure), altsOk callable alts = true →
      ∀ alt ∈ alts.toList, CodeInFragment (callable · = true) alt.getCode
  | ⟨alts⟩, h => altListOk_sound callable alts h
  termination_by structural alts _ => alts

/-- `altListOk` is sound. -/
theorem altListOk_sound (callable : Name → Bool) :
    ∀ alts : List (Alt .impure), altListOk callable alts = true →
      ∀ alt ∈ alts, CodeInFragment (callable · = true) alt.getCode
  | [], _ => fun _ h => nomatch h
  | a :: alts, h => by
      simp only [altListOk, Bool.and_eq_true] at h
      have ha := altOk_sound callable a h.1
      have hs := altListOk_sound callable alts h.2
      intro alt hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ha
      · exact hs alt hm
  termination_by structural alts _ => alts

/-- `altOk` is sound. -/
theorem altOk_sound (callable : Name → Bool) :
    ∀ alt : Alt .impure, altOk callable alt = true → CodeInFragment (callable · = true) alt.getCode
  | .alt .., h => by simp [altOk] at h
  | .ctorAlt _ k _, h => codeOk_sound callable k h
  | .default k, h => codeOk_sound callable k h
  termination_by structural alt _ => alt
end

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq

mutual
/-- `true` when the join points of the code are lexically scoped against `scope` (`JoinScoped`). The join point names
are compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def scopedOk (scope : List Name) : Code .impure → Bool
  | .let _ k => scopedOk scope k
  | .cases ⟨_, _, _, alts⟩ => altsScopedOk scope alts
  | .return _ => true
  | .jp (.mk x _ _ _ b) k =>
      !(scope.contains x.name) && scopedOk scope b && scopedOk (x.name :: scope) k
  | .jmp x _ => scope.contains x.name
  | .fun .. | .unreach .. | .oset .. | .uset .. | .sset .. | .setTag ..
  | .inc .. | .dec .. | .del .. => false
  termination_by structural c => c

/-- `true` when the code of every alternative is scoped against `scope`. -/
def altsScopedOk (scope : List Name) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListScopedOk scope alts
  termination_by structural alts => alts

/-- `true` when the code of every alternative of the list is scoped against `scope`. -/
def altListScopedOk (scope : List Name) : List (Alt .impure) → Bool
  | [] => true
  | alt :: alts => altScopedOk scope alt && altListScopedOk scope alts
  termination_by structural alts => alts

/-- `true` when the code of an alternative is scoped against `scope`. -/
def altScopedOk (scope : List Name) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt _ k _ => scopedOk scope k
  | .default k => scopedOk scope k
  termination_by structural alt => alt
end

mutual
/-- `scopedOk` is sound. -/
theorem scopedOk_sound :
    ∀ (scope : List Name) (c : Code .impure), scopedOk scope c = true → JoinScoped scope c
  | scope, .let _ k, h => .let (scopedOk_sound scope k h)
  | scope, .cases ⟨_, _, _, alts⟩, h => .cases (altsScopedOk_sound scope alts h)
  | _, .return x, _ => .return x
  | scope, .jp (.mk x _ _ _ b) k, h => by
      simp only [scopedOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact .jp (fun hm => Bool.noConfusion (h.1.1.symm.trans (List.contains_iff_mem.2 hm)))
        (scopedOk_sound scope b h.1.2) (scopedOk_sound (x.name :: scope) k h.2)
  | _, .jmp x args, h => .jmp args (List.contains_iff_mem.1 h)
  | _, .fun .., h | _, .unreach .., h | _, .oset .., h | _, .uset .., h
  | _, .sset .., h | _, .setTag .., h | _, .inc .., h | _, .dec .., h | _, .del .., h => by
      simp [scopedOk] at h
  termination_by structural _ c _ => c

/-- `altsScopedOk` is sound. -/
theorem altsScopedOk_sound :
    ∀ (scope : List Name) (alts : Array (Alt .impure)), altsScopedOk scope alts = true →
      ∀ alt ∈ alts.toList, JoinScoped scope alt.getCode
  | scope, ⟨alts⟩, h => altListScopedOk_sound scope alts h
  termination_by structural _ alts _ => alts

/-- `altListScopedOk` is sound. -/
theorem altListScopedOk_sound :
    ∀ (scope : List Name) (alts : List (Alt .impure)), altListScopedOk scope alts = true →
      ∀ alt ∈ alts, JoinScoped scope alt.getCode
  | _, [], _ => fun _ h => nomatch h
  | scope, a :: alts, h => by
      simp only [altListScopedOk, Bool.and_eq_true] at h
      have ha := altScopedOk_sound scope a h.1
      have hs := altListScopedOk_sound scope alts h.2
      intro alt hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ha
      · exact hs alt hm
  termination_by structural _ alts _ => alts

/-- `altScopedOk` is sound. -/
theorem altScopedOk_sound :
    ∀ (scope : List Name) (alt : Alt .impure), altScopedOk scope alt = true →
      JoinScoped scope alt.getCode
  | _, .alt .., h => by simp [altScopedOk] at h
  | scope, .ctorAlt _ k _, h => scopedOk_sound scope k h
  | scope, .default k, h => scopedOk_sound scope k h
  termination_by structural _ alt _ => alt
end

end ByteComparisons

/-- `true` when the value is code whose join points are lexically scoped. -/
def valueScopedOk : DeclValue .impure → Bool
  | .code body => scopedOk [] body
  | .extern _ => false

/-- `true` when the value is code in the fragment. -/
def valueOk (callable : Name → Bool) : DeclValue .impure → Bool
  | .code body => codeOk callable body
  | .extern _ => false

/-- Decides `P.WF ∧ P.InFragment` by kernel evaluation: unique names, no declaration named like
an extern of `primNames`, unique and nonempty parameter lists, modeled externs, code of
the fragment (F0⁻ with join points, `CodeInFragment`) whose calls resolve to an extern of
`P.prims` or a declaration of `P`, and lexically scoped join points (`JoinScoped`, which rejects
a join point whose body jumps to itself). It checks structure and fragment membership only; what a
body computes is the business of `Source.Step`. -/
def check (P : Program) : Bool :=
  nodup P.names &&
  P.decls.all (fun d => !(primNames.contains d.name)) &&
  P.decls.all (fun d => nodup (d.params.toList.map (·.fvarId.name))) &&
  P.decls.all (fun d => decide (0 < d.params.size)) &&
  P.prims.all (fun f => primNames.contains f) &&
  P.decls.all (fun d => valueOk (fun f => P.prims.contains f || P.names.contains f) d.value) &&
  P.decls.all (fun d => valueScopedOk d.value)

/-- A program accepted by the guard is well formed and in the fragment (`Program.WF`,
`Program.InFragment`). Structural only: equational agreement of a body with a kernel
definition is the separate `Source.Step` obligation of a certificate. -/
theorem check_sound {P : Program} (h : check P = true) : P.WF ∧ P.InFragment := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at h
  obtain ⟨⟨⟨⟨⟨⟨hnames, hdisj⟩, hparams⟩, harity⟩, hprims⟩, hcode⟩, hscoped⟩ := h
  have hval : ∀ d ∈ P.decls, ∃ body, d.value = .code body ∧
      CodeInFragment (fun f => f ∈ P.prims ∨ f ∈ P.names) body := by
    intro d hd
    have hv := hcode d hd
    revert hv
    cases d.value with
    | extern _ => simp [valueOk]
    | code body =>
        intro hv
        refine ⟨body, rfl, ?_⟩
        have hf := codeOk_sound _ body hv
        simp only [Bool.or_eq_true, List.contains_iff_mem] at hf
        exact hf
  refine ⟨⟨nodup_sound hnames, fun d hd hm => ?_, fun d hd => ?_, fun d hd => nodup_sound
    (hparams d hd), harity, fun d hd body hb => ?_⟩,
    ⟨fun f hf => List.contains_iff_mem.1 (hprims f hf), ?_⟩⟩
  · have := hdisj d hd
    rw [List.contains_iff_mem.2 hm] at this
    exact Bool.noConfusion this
  · obtain ⟨body, hb, -⟩ := hval d hd
    exact ⟨body, hb⟩
  · have hs := hscoped d hd
    rw [hb] at hs
    exact scopedOk_sound [] body hs
  · intro d hd body hb
    obtain ⟨body', hb', hf⟩ := hval d hd
    rw [hb] at hb'
    cases hb'
    exact hf

end CertiLean.Source.Guard
