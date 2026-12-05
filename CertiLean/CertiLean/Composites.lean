/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Concrete.Model
import CertiLean.Cast

/-!
# Composite environments: ours is CompCert4Lean's

For every checked program (so for all programs that pass our layout check): the composite
environment that CompCert4Lean's `build_composite_env` computes from the translated composite
definitions agrees with ours (`Concrete.buildCompositeEnvironment`), identifier by identifier
(`Agree`): at the translation of every identifier both have no composite, or both have one, with
the translated kind, members and attribute and the same size, alignment and rank (`Rel`).

* `add_composite_definitions`, `build`: whenever our `addCompositeDefinitions` succeeds from an
  environment that agrees with a CompCert4Lean environment, CompCert4Lean's
  `add_composite_definitions` of the translated definitions succeeds too, and the results agree;
* `program`: so `Translate.program` succeeds on every checked program, and the environment of the
  translated program agrees with the checked program's (`agree`);
* at agreeing environments, for every type (complete or not; a struct or union name without a
  composite has size 0 on both sides, and alignment 1 before its `alignas` attribute):
  `complete_type`, `alignof`, `sizeof`,
  `rank_type` of the translated type are ours (`complete_type`, `alignof`, `sizeof`, `rank_type`),
  and so are the member functions of the layout (`type_member`, `complete_members`,
  `alignof_composite`, `next_field`, `bitsizeof_struct`, `sizeof_union`, `sizeof_composite`,
  `rank_members`);
* `sizes`, `alignments`: for every checked program `p` and its translation `q`, `sizeof` and
  `alignof` of `q.prog_comp_env` at the translation of every type are our `sizeOf` and `alignOf`
  in `p.composites`; `context_sizes` is the premise `sizes` of `Cast.sem_binary_val` at the
  scalar context of `p.composites`, so the binary operators of every checked program agree at the
  environment of its translation (`binary`);
* field offsets, at agreeing environments: CompCert4Lean's `layout_field`, `field_offset_rec`,
  `field_offset` and `union_field_offset` of translated names and members succeed exactly when
  ours do, with the translated offset and designator (`offset`, `bitfield`, `ok`); `struct_field`
  and `union_field` (both through `lookup`): whenever our `FieldLayout` lookup of a field gives an
  offset and a designator, CompCert4Lean's environment has the composite and the `.OK` premise of
  `eval_Efield_struct` or `eval_Efield_union`;
* `access_mode` (for every type) and `alignof_blockcopy` (at agreeing environments, for every
  type) of the translated type are ours (`mode` translates access modes).

The integer arithmetic of the layout commutes with `zOfInt` (`Words.zOfInt_add`, ..., and
`zOfInt_align`, `zOfInt_floor` here); CompCert4Lean's `Z.div` is floor division, ours `/` Euclidean
division, and they agree at the nonnegative divisors of the layout (alignments, which are
positive, and `8`).
-/

namespace CertiLean.Composites

open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean.Cfrontend CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z positive zOfInt intOfZ intOfZ_zOfInt
  zOfInt_intOfZ posToNat_posOfNat)
open CompCert4Lean.Common.Errors (res)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.Zpower (two_power_nat)
open Translate (ident type member)
open Words (zOfInt_add zOfInt_sub zOfInt_mul zOfInt_div zOfInt_max zOfInt_min zOfInt_pow lt_iff le_iff
  ge_iff)

/-! ## Integer arithmetic -/

/-- `Coqlib.align` of translated integers is our `align` when the amount is positive. -/
theorem zOfInt_align (n : Int) {m : Int} (h : 0 < m) :
    Coqlib.align (zOfInt n) (zOfInt m) = zOfInt (Concrete.align n m) := by
  change Z.mul (Z.div (Z.sub (Z.add (zOfInt n) (zOfInt m)) (zOfInt 1)) (zOfInt m)) (zOfInt m) = _
  rw [zOfInt_add, zOfInt_sub, zOfInt_div _ (Int.le_of_lt h), zOfInt_mul]
  rfl

/-- `Coqlib.floor` of translated integers is our `floor` when the amount is not negative. -/
theorem zOfInt_floor (n : Int) {m : Int} (h : 0 ≤ m) :
    Coqlib.floor (zOfInt n) (zOfInt m) = zOfInt (Concrete.floor n m) := by
  unfold Coqlib.floor
  rw [zOfInt_div _ h, zOfInt_mul]
  rfl

/-- The `N` of a natural number has that natural number. -/
theorem natN_to_nat (n : Nat) :
    CompCert4Lean.Foundation.Numbers.Rocq.Coq.NArith.BinNat.N.to_nat (Translate.natN n) = n := by
  cases n with
  | zero => rfl
  | succ n => exact posToNat_posOfNat (Nat.succ_pos n)

/-- `align_attr` of a translated attribute and alignment is our `alignAttribute`. -/
theorem align_attr (a : Clight.Attr) (x : Int) :
    Ctypes.align_attr (Translate.attr a) (zOfInt x) = zOfInt (alignAttribute a x) := by
  rcases a with ⟨_, _ | n⟩
  · rfl
  · exact (congrArg _ (natN_to_nat n)).trans (zOfInt_pow n)


/-! ## Environments -/

/-- Our composite `c` and CompCert4Lean's `co` agree: `co` has the translated kind, members and
attribute of `c`, and its size, alignment and rank. -/
structure Rel (c : Composite) (co : Ctypes.composite) : Prop where
  su : co.co_su = Translate.su c.kind
  members : co.co_members = c.members.map member
  attr : co.co_attr = Translate.attr c.attr
  size : co.co_sizeof = zOfInt c.size
  alignment : co.co_alignof = zOfInt c.alignment
  rank : co.co_rank = c.rank

/-- Our environment `env` and CompCert4Lean's `ce` agree: at the translation of every identifier
`i`, both have no composite, or `ce` has one that agrees with ours at `i` (`Rel`). -/
def Agree (env : CompositeEnvironment) (ce : Ctypes.composite_env) : Prop :=
  ∀ i, Option.Rel Rel (env i) (PTree.get (ident i) ce)

variable {env : CompositeEnvironment} {ce : Ctypes.composite_env}

/-- The empty environments agree. -/
theorem Agree.empty : Agree CompositeEnvironment.empty (PTree.empty Ctypes.composite) := fun i => by
  rw [PTree.gempty Ctypes.composite (ident i)]
  exact .none

/-- Adding agreeing composites at an identifier and its translation keeps the environments
agreeing. -/
theorem Agree.set (h : Agree env ce) {c : Composite} {co : Ctypes.composite} (r : Rel c co)
    (n : Clight.Ident) : Agree (env.set n c) (PTree.set (ident n) co ce) := fun i => by
  by_cases e : i = n
  · subst e
    rw [PTree.gss (A := Ctypes.composite) (ident i) co ce,
      show env.set i c i = some c from ite_eq_left rfl]
    exact .some r
  · rw [PTree.gso (A := Ctypes.composite) co ce (fun h' => e (Values.ident_injective h')),
      show env.set n c i = env i from ite_eq_right e]
    exact h i

/-- At every identifier of agreeing environments, neither has a composite, or both have agreeing
ones. -/
theorem Agree.get (h : Agree env ce) (i : Clight.Ident) :
    env i = none ∧ PTree.get (ident i) ce = none ∨
      ∃ c co, env i = some c ∧ PTree.get (ident i) ce = some co ∧ Rel c co := by
  have hi := h i
  revert hi
  cases env i <;> cases PTree.get (ident i) ce <;> intro hi <;> cases hi
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl, ‹_›⟩

/-! ## Types -/

/-- At agreeing environments, a translated type is complete exactly when ours is, for every
type. -/
theorem complete_type (h : Agree env ce) :
    ∀ t, Ctypes.complete_type ce (type t) = completeType env t
  | .void | .int .. | .long .. | .float .. | .pointer .. | .function .. => rfl
  | .array e _ _ => complete_type h e
  | .struct i _ | .union i _ => by
      rcases h.get i with ⟨e1, e2⟩ | ⟨c, co, e1, e2, -⟩ <;>
        simp only [Translate.type, Ctypes.complete_type, completeType, e1, e2, Option.isSome_none,
          Option.isSome_some]

/-- At agreeing environments, `alignof` of a translated type is our alignment, for every type. -/
theorem alignof (h : Agree env ce) : ∀ t, Ctypes.alignof ce (type t) = zOfInt (alignOf env t)
  | .void | .function .. => rfl
  | .int .i8 _ a | .int .ibool _ a => align_attr a 1
  | .int .i16 _ a => align_attr a 2
  | .int .i32 _ a => align_attr a 4
  | .long _ a => align_attr a 8
  | .float .f32 a => align_attr a 4
  | .float .f64 a => align_attr a 8
  | .pointer _ a => align_attr a 8
  | .array e _ a => by
      show Ctypes.align_attr _ (Ctypes.alignof ce (type e)) = _
      rw [alignof h e]
      exact align_attr a _
  | .struct i a | .union i a => by
      rcases h.get i with ⟨e1, e2⟩ | ⟨c, co, e1, e2, r⟩
      · simp only [Translate.type, Ctypes.alignof, Concrete.alignOf, e1, e2]
        exact align_attr a 1
      · simp only [Translate.type, Ctypes.alignof, Concrete.alignOf, e1, e2, r.alignment]
        exact align_attr a _

/-- At agreeing environments, `sizeof` of a translated type is our size, for every type. -/
theorem sizeof (h : Agree env ce) :
    ∀ t, Ctypes.sizeof ce (type t) = zOfInt (Concrete.sizeOf env t)
  | .void | .int .i8 .. | .int .i16 .. | .int .i32 .. | .int .ibool .. | .long .. | .float .f32 ..
  | .float .f64 .. | .pointer .. | .function .. => rfl
  | .array e n _ => by
      show Z.mul (Ctypes.sizeof ce (type e)) (Z.max (zOfInt 0) (zOfInt n)) = _
      rw [sizeof h e, zOfInt_max, zOfInt_mul]
      rfl
  | .struct i _ | .union i _ => by
      rcases h.get i with ⟨e1, e2⟩ | ⟨c, co, e1, e2, r⟩
      · simp only [Translate.type, Ctypes.sizeof, Concrete.sizeOf, e1, e2]
        rfl
      · simp only [Translate.type, Ctypes.sizeof, Concrete.sizeOf, e1, e2, r.size]

/-- At agreeing environments, the rank of a translated type is ours, for every type. -/
theorem rank_type (h : Agree env ce) : ∀ t, Ctypes.rank_type ce (type t) = rankOfType env t
  | .void | .int .. | .long .. | .float .. | .pointer .. | .function .. => rfl
  | .array e _ _ => congrArg Nat.succ (rank_type h e)
  | .struct i _ | .union i _ => by
      rcases h.get i with ⟨e1, e2⟩ | ⟨c, co, e1, e2, r⟩
      · simp only [Translate.type, Ctypes.rank_type, rankOfType, e1, e2]
      · simp only [Translate.type, Ctypes.rank_type, rankOfType, e1, e2, r.rank]

/-- At agreeing environments, every type has a positive alignment on our side. -/
theorem alignOf_pos (h : Agree env ce) (t : Clight.CType) : 0 < alignOf env t := by
  have a := Ctypes.alignof_pos ce (type t)
  rw [alignof h t] at a
  exact (lt_iff (a := 0)).mp a

/-- At agreeing environments, every type has a positive alignment in bits on our side. -/
theorem bitAlignmentOf_pos (h : Agree env ce) (t : Clight.CType) : 0 < bitAlignmentOf env t :=
  Int.mul_pos (alignOf_pos h t) (by decide)

/-! ## Members -/

/-- `bitsize_intsize` of a translated integer size is ours. -/
theorem bitsize_intsize (s : Clight.IntSize) :
    Ctypes.bitsize_intsize (Translate.intsize s) = zOfInt (bitSizeOfIntSize s) := by
  cases s <;> rfl

/-- `bitalignof_intsize` of a translated integer size is ours. -/
theorem bitalignof_intsize (s : Clight.IntSize) :
    Ctypes.bitalignof_intsize (Translate.intsize s) = zOfInt (bitAlignmentOfIntSize s) := by
  cases s <;> rfl

/-- The storage alignment of every bitfield size is positive. -/
theorem storage_pos (s : Clight.IntSize) : 0 < bitAlignmentOfIntSize s := by
  cases s <;> decide

/-- At agreeing environments, `bitalignof` of a translated type is ours, for every type. -/
theorem bitalignof (h : Agree env ce) (t : Clight.CType) :
    Ctypes.bitalignof ce (type t) = zOfInt (bitAlignmentOf env t) := by
  show Z.mul (Ctypes.alignof ce (type t)) (zOfInt 8) = _
  rw [alignof h, zOfInt_mul]
  rfl

/-- At agreeing environments, `bitsizeof` of a translated type is ours, for every type. -/
theorem bitsizeof (h : Agree env ce) (t : Clight.CType) :
    Ctypes.bitsizeof ce (type t) = zOfInt (bitSizeOf env t) := by
  show Z.mul (Ctypes.sizeof ce (type t)) (zOfInt 8) = _
  rw [sizeof h, zOfInt_mul]
  rfl

/-- A translated member is padding exactly when ours is. -/
theorem padding (m : Clight.Member) : Ctypes.member_is_padding (member m) = memberIsPadding m := by
  cases m <;> rfl

/-- The name of a translated member is the translated name. -/
theorem name_member (m : Clight.Member) : Ctypes.name_member (member m) = ident (memberName m) := by
  cases m <;> rfl

/-- The type of a translated member is the translated type of the member, for every member
(a bitfield narrower than its size is read as signed on both sides). -/
theorem type_member : ∀ m, Ctypes.type_member (member m) = type (memberType m)
  | .plain .. => rfl
  | .bitfield _ s _ _ w _ => by
      simp only [Translate.member, Ctypes.type_member, memberType]
      split
      next l _ =>
        rw [bitsize_intsize] at l
        rw [ite_eq_left (lt_iff.mp l)]; rfl
      next l _ =>
        rw [bitsize_intsize] at l
        rw [ite_eq_right (Int.not_lt.mpr (ge_iff.mp l))]; rfl

/-- At agreeing environments, the translated members are complete exactly when ours are. -/
theorem complete_members (h : Agree env ce) :
    ∀ ms, Ctypes.complete_members ce (ms.map member) = completeMembers env ms
  | [] => rfl
  | m :: ms => by
      show (Ctypes.complete_type ce (Ctypes.type_member (member m)) &&
        Ctypes.complete_members ce (ms.map member)) = _
      rw [type_member, complete_type h, complete_members h ms]
      rfl

/-- At agreeing environments, the alignment of translated members is ours. -/
theorem alignof_composite (h : Agree env ce) :
    ∀ ms, Ctypes.alignof_composite ce (ms.map member) = zOfInt (alignOfComposite env ms)
  | [] => rfl
  | m :: ms => by
      show (if Ctypes.member_is_padding (member m) = true then
          Ctypes.alignof_composite ce (ms.map member)
        else Z.max (Ctypes.alignof ce (Ctypes.type_member (member m)))
          (Ctypes.alignof_composite ce (ms.map member))) = _
      rw [padding, type_member, alignof h, alignof_composite h ms, zOfInt_max]
      show _ = zOfInt (if memberIsPadding m then alignOfComposite env ms
        else max (alignOf env (memberType m)) (alignOfComposite env ms))
      cases memberIsPadding m <;> rfl

/-- At agreeing environments, the attributed alignment of every member list is positive on our
side. -/
theorem alignment_pos (h : Agree env ce) (a : Clight.Attr) (ms : List Clight.Member) :
    0 < alignAttribute a (alignOfComposite env ms) := by
  have p := Ctypes.alignof_composite_pos ce (ms.map member) (Translate.attr a)
  rw [alignof_composite h, align_attr] at p
  exact (lt_iff (a := 0)).mp p

/-- At agreeing environments, the bit position after a translated member is ours, at every
position and for every member. -/
theorem next_field (h : Agree env ce) (p : Int) :
    ∀ m, Ctypes.next_field ce (zOfInt p) (member m) = zOfInt (nextField env p m)
  | .plain _ t => by
      show Z.add (Coqlib.align (zOfInt p) (Ctypes.bitalignof ce (type t)))
        (Ctypes.bitsizeof ce (type t)) = _
      rw [bitalignof h, bitsizeof h,
        zOfInt_align _ (bitAlignmentOf_pos h t), zOfInt_add]
      rfl
  | .bitfield _ s _ _ w _ => by
      simp only [Translate.member, Ctypes.next_field, nextField]
      split
      next l _ =>
        rw [ite_eq_left ((le_iff (b := 0)).mp l), bitalignof_intsize]
        exact zOfInt_align _ (storage_pos s)
      next l _ =>
        rw [ite_eq_right (Int.not_le.mpr ((lt_iff (a := 0)).mp l))]
        split
        next l' _ =>
          simp only [bitalignof_intsize, zOfInt_floor _ (Int.le_of_lt (storage_pos s)),
            zOfInt_add] at l' ⊢
          rw [ite_eq_left (le_iff.mp l')]
        next l' _ =>
          simp only [bitalignof_intsize, zOfInt_floor _ (Int.le_of_lt (storage_pos s)),
            zOfInt_add] at l' ⊢
          rw [ite_eq_right (Int.not_le.mpr (lt_iff.mp l'))]

/-- At agreeing environments, the bit size of translated struct members is ours, from every
position. -/
theorem bitsizeof_struct (h : Agree env ce) :
    ∀ ms (p : Int), Ctypes.bitsizeof_struct ce (zOfInt p) (ms.map member) =
      zOfInt (bitSizeOfStruct env p ms)
  | [], _ => rfl
  | m :: ms, p => by
      show Ctypes.bitsizeof_struct ce (Ctypes.next_field ce (zOfInt p) (member m))
        (ms.map member) = _
      rw [next_field h]
      exact bitsizeof_struct h ms _

/-- At agreeing environments, the size of translated struct members is ours. -/
theorem sizeof_struct (h : Agree env ce) (ms : List Clight.Member) :
    Ctypes.sizeof_struct ce (ms.map member) = zOfInt (sizeOfStruct env ms) := by
  show Z.div (Z.add (Ctypes.bitsizeof_struct ce (zOfInt 0) (ms.map member)) (zOfInt 7))
    (zOfInt 8) = _
  rw [bitsizeof_struct h, zOfInt_add, zOfInt_div _ (by decide)]
  rfl

/-- At agreeing environments, the size of translated union members is ours. -/
theorem sizeof_union (h : Agree env ce) :
    ∀ ms, Ctypes.sizeof_union ce (ms.map member) = zOfInt (sizeOfUnion env ms)
  | [] => rfl
  | m :: ms => by
      show Z.max (Ctypes.sizeof ce (Ctypes.type_member (member m)))
        (Ctypes.sizeof_union ce (ms.map member)) = _
      rw [type_member, sizeof h, sizeof_union h ms, zOfInt_max]
      rfl

/-- At agreeing environments, the unrounded size of translated members is ours, for both
kinds. -/
theorem sizeof_composite (h : Agree env ce) (k : Clight.StructOrUnion) (ms : List Clight.Member) :
    Ctypes.sizeof_composite ce (Translate.su k) (ms.map member) =
      zOfInt (sizeOfComposite env k ms) := by
  cases k
  · exact sizeof_struct h ms
  · exact sizeof_union h ms

/-- At agreeing environments, the rank of translated members is ours. -/
theorem rank_members (h : Agree env ce) :
    ∀ ms, Ctypes.rank_members ce (ms.map member) = rankOfMembers env ms
  | [] => rfl
  | .plain _ t :: ms => by
      show Nat.max (Ctypes.rank_type ce (type t)) (Ctypes.rank_members ce (ms.map member)) = _
      rw [rank_type h, rank_members h ms]
      rfl
  | .bitfield .. :: ms => rank_members h ms

/-! ## Building the environments -/

/-- At agreeing environments, whenever our `compositeOfDefinition` lays out a definition `d` as
`c`, CompCert4Lean's `composite_of_def` of the translated definition succeeds with a composite
that agrees with `c`, for every definition. -/
theorem composite_of_def (h : Agree env ce) {d : Clight.CompositeDefinition} {c : Composite}
    (e : compositeOfDefinition env d = .ok c) :
    ∃ co, Ctypes.composite_of_def ce (ident d.name) (Translate.su d.kind)
        (d.members.map member) (Translate.attr d.attr) = .OK co ∧ Rel c co := by
  unfold compositeOfDefinition at e
  rcases h.get d.name with ⟨e1, e2⟩ | ⟨_, _, e1, -, -⟩
  · rw [e1] at e
    by_cases hc : completeMembers env d.members = true
    · rw [ite_eq_left hc] at e
      cases e
      unfold Ctypes.composite_of_def
      split
      next _ g => rw [e2] at g; cases g
      next =>
        split
        next _ g => rw [complete_members h, hc] at g; cases g
        next =>
          refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, rank_members h _⟩
          · show Coqlib.align (Ctypes.sizeof_composite ce _ _)
              (Ctypes.align_attr _ (Ctypes.alignof_composite ce _)) = _
            rw [sizeof_composite h, alignof_composite h, align_attr,
              zOfInt_align _ (alignment_pos h _ _)]
          · exact (congrArg _ (alignof_composite h _)).trans (align_attr _ _)
    · rw [ite_eq_right hc] at e
      cases e
  · rw [e1] at e
    cases e

/-- Whenever our `addCompositeDefinitions` succeeds on a list of definitions from an environment
that agrees with a CompCert4Lean environment, CompCert4Lean's `add_composite_definitions` of the
translated list succeeds too, and the results agree, for every list. -/
theorem add_composite_definitions :
    ∀ (ds : List Clight.CompositeDefinition) {env : CompositeEnvironment}
      {ce : Ctypes.composite_env} {env' : CompositeEnvironment}, Agree env ce →
      addCompositeDefinitions env ds = .ok env' →
      ∃ ce', Ctypes.add_composite_definitions ce (ds.map Translate.composite) = .OK ce' ∧
        Agree env' ce'
  | [], _, ce, _, h, e => by
      cases e
      exact ⟨ce, rfl, h⟩
  | d :: ds, env, _, _, h, e => by
      unfold addCompositeDefinitions at e
      cases hd : compositeOfDefinition env d with
      | error => rw [hd] at e; cases e
      | ok c =>
          rw [hd] at e
          obtain ⟨co, e1, r⟩ := composite_of_def h hd
          obtain ⟨ce', e2, h'⟩ := add_composite_definitions ds (h.set r d.name) e
          refine ⟨ce', ?_, h'⟩
          simp only [List.map_cons, Translate.composite, Ctypes.add_composite_definitions, e1]
          exact e2

/-- Whenever our `buildCompositeEnvironment` succeeds on a list of definitions, CompCert4Lean's
`build_composite_env` of the translated list succeeds too, with an environment that agrees with
ours, for every list. -/
theorem build {ds : List Clight.CompositeDefinition} {env : CompositeEnvironment}
    (e : buildCompositeEnvironment ds = .ok env) :
    ∃ ce, Ctypes.build_composite_env (ds.map Translate.composite) = .OK ce ∧ Agree env ce :=
  add_composite_definitions ds Agree.empty e

/-! ## Programs -/

/-- For every checked program `p`, `Translate.program` of its input succeeds, and the composite
environment of the translated program agrees with `p.composites`. -/
theorem program (p : CheckedProgram) :
    ∃ q, Translate.program p.input = .OK q ∧ Agree p.composites q.prog_comp_env := by
  obtain ⟨ce, e, a⟩ := build p.compositeCheck
  unfold Translate.program
  split
  next _ g =>
    rw [e] at g
    cases g
    exact ⟨_, rfl, a⟩
  next _ g =>
    rw [e] at g
    cases g

/-- For every checked program `p` and every translation `q` of its input, the composite
environment of `q` agrees with `p.composites`. -/
theorem agree (p : CheckedProgram) {q : Clight.program} (e : Translate.program p.input = .OK q) :
    Agree p.composites q.prog_comp_env := by
  obtain ⟨q', e', a⟩ := program p
  rw [e] at e'
  cases e'
  exact a

/-- **Sizes agree.** For every checked program `p`, every translation `q` of its input and every
type `t` (complete or not), `sizeof` of the translated type in the environment of `q` is our
`sizeOf` of `t` in `p.composites`. -/
theorem sizes (p : CheckedProgram) {q : Clight.program} (e : Translate.program p.input = .OK q) :
    ∀ t, Ctypes.sizeof q.prog_comp_env (type t) = zOfInt (Concrete.sizeOf p.composites t) :=
  sizeof (agree p e)

/-- **Alignments agree.** For every checked program `p`, every translation `q` of its input and
every type `t` (complete or not), `alignof` of the translated type in the environment of `q` is
our `alignOf` of `t` in `p.composites`. -/
theorem alignments (p : CheckedProgram) {q : Clight.program}
    (e : Translate.program p.input = .OK q) :
    ∀ t, Ctypes.alignof q.prog_comp_env (type t) = zOfInt (alignOf p.composites t) :=
  alignof (agree p e)

/-- For every checked program `p` and every translation `q` of its input: the premise `sizes` of
`Cast.sem_binary_val` (and of `Cast.sem_add_val`, `Cast.sem_sub_val`, `Cast.add_pointer_int`,
`Cast.add_pointer_long`) at the environment of `q` and the scalar context of `p.composites`. -/
theorem context_sizes (p : CheckedProgram) {q : Clight.program}
    (e : Translate.program p.input = .OK q) :
    ∀ t, Ctypes.sizeof q.prog_comp_env (type t) =
      zOfInt ((Memory.scalarContext p.composites).sizeOf t) :=
  sizes p e

open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate) in
/-- **Binary operators agree in every checked program.** For every checked program `p`, every
translation `q` of its input, every operator, operands and types, and every CompCert4Lean memory
`m` with the pointer validity of our memory: if our `Scalar.binary` at the scalar context of
`p.composites` gives `r`, then `sem_binary_operation` of the translations in the environment of
`q` gives `val r`, pointer cases included, given `FloatOps` (`Cast.sem_binary_val` with
`context_sizes`). -/
theorem binary [BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
    [BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)] (p : CheckedProgram)
    {q : Clight.program} (e : Translate.program p.input = .OK q) {memory : Memory.State}
    {m : CompCert4Lean.Common.Memory.Mem.mem}
    (valid : Cast.Valid (Memory.scalarContext p.composites) memory m) (floats : Cast.FloatOps)
    {op : Clight.BinaryOperation} {v w r : Value} {s t : Clight.CType}
    (h : Scalar.binary (Memory.scalarContext p.composites) op v s w t memory = some r) :
    Cop.sem_binary_operation q.prog_comp_env (Translate.binop op) (Values.val v) (type s)
      (Values.val w) (type t) m = some (Values.val r) :=
  Cast.sem_binary_val valid floats (context_sizes p e) h

/-! ## Field offsets -/

/-- Access designators, constructor for constructor, the position and width through `zOfInt`. -/
def bitfield : Bitfield → Ctypes.bitfield
  | .full => .Full
  | .bits s g p w => .Bits (Translate.intsize s) (Translate.signedness g) (zOfInt p) (zOfInt w)

/-- The success of one of our field lookups, its offset through `zOfInt` and its designator
through `bitfield`; `none` for every error. -/
def offset : Except LayoutError (Int × Bitfield) → Option (Z × Ctypes.bitfield)
  | .ok (o, b) => some (zOfInt o, bitfield b)
  | .error _ => none

/-- The success of a CompCert4Lean computation; `none` for every error. -/
def ok {α : Type} : res α → Option α
  | .OK x => some x
  | .Error _ => none

/-- A computation whose success is `y` gives `.OK y`. -/
theorem ok_eq {α : Type} {x : res α} {y : α} (e : ok x = some y) : x = .OK y := by
  cases x with
  | OK a => exact congrArg _ (Option.some.inj e)
  | Error _ => cases e

/-- `Z.of_nat 8` is the translation of `8`. -/
theorem of_nat_eight : Z.of_nat 8 = zOfInt 8 := rfl

/-- At agreeing environments, `layout_field` of a translated member succeeds exactly when our
`layoutField` does, with the translated offset and designator, at every position and for every
member. -/
theorem layout_field (h : Agree env ce) (p : Int) :
    ∀ m, ok (Ctypes.layout_field ce (zOfInt p) (member m)) = offset (layoutField env p m)
  | .plain _ t => by
      show some (Z.div (Coqlib.align (zOfInt p) (Ctypes.bitalignof ce (type t))) (zOfInt 8),
        Ctypes.bitfield.Full) = _
      rw [bitalignof h, zOfInt_align _ (bitAlignmentOf_pos h t), zOfInt_div _ (by decide)]
      rfl
  | .bitfield _ s g _ w _ => by
      simp only [Translate.member, Ctypes.layout_field, layoutField]
      split
      next l _ =>
        rw [ite_eq_left ((le_iff (b := 0)).mp l)]
        rfl
      next l _ =>
        rw [ite_eq_right (Int.not_le.mpr ((lt_iff (a := 0)).mp l))]
        split
        next l' _ =>
          rw [bitsize_intsize] at l'
          rw [ite_eq_left (lt_iff.mp l')]
          rfl
        next l' _ =>
          rw [bitsize_intsize] at l'
          rw [ite_eq_right (Int.not_lt.mpr (ge_iff.mp l'))]
          split
          next l'' _ =>
            simp only [bitalignof_intsize, zOfInt_floor _ (Int.le_of_lt (storage_pos s)),
              zOfInt_add, zOfInt_sub, of_nat_eight, zOfInt_div _ (by decide : (0 : Int) ≤ 8)]
              at l'' ⊢
            rw [ite_eq_left (le_iff.mp l'')]
            rfl
          next l'' _ =>
            simp only [bitalignof_intsize, zOfInt_floor _ (Int.le_of_lt (storage_pos s)),
              zOfInt_add, of_nat_eight, zOfInt_div _ (by decide : (0 : Int) ≤ 8)] at l'' ⊢
            rw [ite_eq_right (Int.not_le.mpr (lt_iff.mp l''))]
            rfl

/-- At agreeing environments, the struct lookup `field_offset_rec` of a translated name in
translated members succeeds exactly when our `fieldOffsetFrom` does, with the translated offset
and designator, from every position. -/
theorem field_offset_rec (h : Agree env ce) (i : Clight.Ident) :
    ∀ ms (p : Int), ok (Ctypes.field_offset_rec ce (ident i) (ms.map member) (zOfInt p)) =
      offset (fieldOffsetFrom env i ms p)
  | [], _ => rfl
  | m :: ms, p => by
      simp only [List.map_cons, Ctypes.field_offset_rec, fieldOffsetFrom]
      split
      next e _ =>
        rw [name_member] at e
        rw [ite_eq_left (Values.ident_injective e)]
        exact layout_field h p m
      next e _ =>
        rw [name_member] at e
        rw [ite_eq_right (fun e' => e (congrArg ident e')), next_field h]
        exact field_offset_rec h i ms _

/-- At agreeing environments, `field_offset` of a translated name in translated members succeeds
exactly when our `fieldOffset` does, with the translated offset and designator. -/
theorem field_offset (h : Agree env ce) (i : Clight.Ident) (ms : List Clight.Member) :
    ok (Ctypes.field_offset ce (ident i) (ms.map member)) = offset (fieldOffset env i ms) :=
  field_offset_rec h i ms 0

/-- At agreeing environments, `union_field_offset` of a translated name in translated members
succeeds exactly when our `unionFieldOffset` does, with the translated offset and designator. -/
theorem union_field_offset (h : Agree env ce) (i : Clight.Ident) :
    ∀ ms, ok (Ctypes.union_field_offset ce (ident i) (ms.map member)) =
      offset (unionFieldOffset env i ms)
  | [] => rfl
  | m :: ms => by
      simp only [List.map_cons, Ctypes.union_field_offset, Concrete.unionFieldOffset]
      split
      next e _ =>
        rw [name_member] at e
        rw [ite_eq_left (Values.ident_injective e)]
        exact layout_field h 0 m
      next e _ =>
        rw [name_member] at e
        rw [ite_eq_right (fun e' => e (congrArg ident e'))]
        exact union_field_offset h i ms

/-- At agreeing environments, for every pair of member lookups `L` (ours) and `L'` (CompCert4Lean's)
that agree on translated names and members: whenever our lookup of field `f` in the composite `n`,
in the form of `FieldLayout`, gives offset `o` and designator `b`, CompCert4Lean's environment has a
composite `co` at `ident n` and `L'` of `ident f` in its members is `.OK` of an offset `δ` with
`o = Offset.ofInt δ` and the translated designator. -/
theorem lookup (h : Agree env ce)
    {L : Clight.Ident → List Clight.Member → Except LayoutError (Int × Bitfield)}
    {L' : positive → Ctypes.members → res (Z × Ctypes.bitfield)}
    (hl : ∀ f ms, ok (L' (ident f) (ms.map member)) = offset (L f ms))
    {n f : Clight.Ident} {o : Offset} {b : Bitfield}
    (e : (match env n with
      | some c =>
          match L f c.members with
          | .ok (δ, b) => some (Offset.ofInt δ, b)
          | .error _ => none
      | none => none) = some (o, b)) :
    ∃ co δ, PTree.get (ident n) ce = some co ∧
      L' (ident f) co.co_members = .OK (zOfInt δ, bitfield b) ∧ o = Offset.ofInt δ := by
  rcases h.get n with ⟨e1, -⟩ | ⟨c, co, e1, e2, r⟩
  · rw [e1] at e
    cases e
  · rw [e1] at e
    dsimp only at e
    have k := hl f c.members
    cases hf : L f c.members with
    | error => rw [hf] at e; cases e
    | ok x =>
        rw [hf] at e k
        cases e
        exact ⟨co, x.1, e2, r.members ▸ ok_eq k, rfl⟩

/-- At agreeing environments, whenever our struct field lookup (`eval_Efield_struct`) of field
`f` in the composite `n` gives offset `o` and designator `b`, CompCert4Lean's environment has a
composite `co` at `ident n` and `field_offset` of `ident f` in its members is `.OK` of an offset
`δ` with `o = Offset.ofInt δ` and the translated designator, for every name and field. -/
theorem struct_field (h : Agree env ce) {n f : Clight.Ident} {o : Offset} {b : Bitfield}
    (e : FieldLayout.structFieldOffset env n f = some (o, b)) :
    ∃ co δ, PTree.get (ident n) ce = some co ∧
      Ctypes.field_offset ce (ident f) co.co_members = .OK (zOfInt δ, bitfield b) ∧
        o = Offset.ofInt δ :=
  lookup h (L := fieldOffset env) (field_offset h) e

/-- At agreeing environments, whenever our union field lookup (`eval_Efield_union`) of field `f`
in the composite `n` gives offset `o` and designator `b`, CompCert4Lean's environment has a
composite `co` at `ident n` and `union_field_offset` of `ident f` in its members is `.OK` of an
offset `δ` with `o = Offset.ofInt δ` and the translated designator, for every name and field. -/
theorem union_field (h : Agree env ce) {n f : Clight.Ident} {o : Offset} {b : Bitfield}
    (e : FieldLayout.unionFieldOffset env n f = some (o, b)) :
    ∃ co δ, PTree.get (ident n) ce = some co ∧
      Ctypes.union_field_offset ce (ident f) co.co_members = .OK (zOfInt δ, bitfield b) ∧
        o = Offset.ofInt δ :=
  lookup h (L := Concrete.unionFieldOffset env) (union_field_offset h) e

/-! ## Access modes and block copies -/

/-- Access modes, constructor for constructor, chunks through `Translate.chunk`. -/
def mode : AccessMode → Ctypes.mode
  | .byValue c => .By_value (Translate.chunk c)
  | .byReference => .By_reference
  | .byCopy => .By_copy
  | .byNothing => .By_nothing

/-- The access mode of a translated type is the translation of ours, for every type. -/
theorem access_mode (t : Clight.CType) : Ctypes.access_mode (type t) = mode (accessMode t) := by
  rcases t with _ | ⟨_ | _ | _ | _, _ | _, _⟩ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> rfl

/-- At agreeing environments, the block-copy alignment of a translated type is ours, for every
type. -/
theorem alignof_blockcopy (h : Agree env ce) :
    ∀ t, Ctypes.alignof_blockcopy ce (type t) = zOfInt (alignOfBlockCopy env t)
  | .void | .int .i8 .. | .int .i16 .. | .int .i32 .. | .int .ibool .. | .long .. | .float .f32 ..
  | .float .f64 .. | .pointer .. | .function .. => rfl
  | .array e _ _ => alignof_blockcopy h e
  | .struct i _ | .union i _ => by
      rcases h.get i with ⟨e1, e2⟩ | ⟨c, co, e1, e2, r⟩
      · simp only [Translate.type, Ctypes.alignof_blockcopy, alignOfBlockCopy, e1, e2]
        rfl
      · simp only [Translate.type, Ctypes.alignof_blockcopy, alignOfBlockCopy, e1, e2,
          r.alignment]
        exact zOfInt_min 8 _

/-! ## Checks -/

/-- The members of `struct s { char c; int x; unsigned y : 3; }`: `c` is 3, `x` is 4, `y` is 5. -/
private def fields : List Clight.Member :=
  [.plain (.bit1 .one) (.int .i8 .signed {}), .plain (.bit0 (.bit0 .one)) (.int .i32 .signed {}),
    .bitfield (.bit1 (.bit0 .one)) .i32 .unsigned {} 3 false]

/-- A checked program with the composite `struct s { char c; int x; unsigned y : 3; }` (`s` is
2): size 12, alignment 4. -/
private def triple : CheckedProgram where
  input :=
    { compositeTypes := [{ name := .bit0 .one, kind := .struct, members := fields, attr := {} }]
      definitions := []
      publicNames := []
      main := .one }
  composites := CompositeEnvironment.empty.set (.bit0 .one)
    { kind := .struct, members := fields, attr := {}, size := 12, alignment := 4, rank := 0 }
  compositeCheck := rfl

/-- `sizes` and `alignments` at one program: the translation of `triple` has `struct s` of size 12
and alignment 4. -/
example : ∃ q, Translate.program triple.input = .OK q ∧
    Ctypes.sizeof q.prog_comp_env (type (.struct (.bit0 .one) {})) = zOfInt 12 ∧
    Ctypes.alignof q.prog_comp_env (type (.struct (.bit0 .one) {})) = zOfInt 4 :=
  let ⟨q, e, _⟩ := program triple
  ⟨q, e, sizes triple e _, alignments triple e _⟩

/-- `field_offset` at one program: in the translation of `triple`, `x` is at byte 4, and `y` is
the bits 0 to 2 of the word at byte 8. -/
example : ∃ q, Translate.program triple.input = .OK q ∧
    ok (Ctypes.field_offset q.prog_comp_env (ident (.bit0 (.bit0 .one))) (fields.map member)) =
      some (zOfInt 4, .Full) ∧
    ok (Ctypes.field_offset q.prog_comp_env (ident (.bit1 (.bit0 .one))) (fields.map member)) =
      some (zOfInt 8, .Bits .I32 .Unsigned (zOfInt 0) (zOfInt 3)) :=
  let ⟨q, e, a⟩ := program triple
  ⟨q, e, field_offset a _ _, field_offset a _ _⟩

/-- `type_member` at one member: the 3-bit `unsigned` bitfield `y` is read as a signed `int`. -/
example : Ctypes.type_member (member (.bitfield (.bit1 (.bit0 .one)) .i32 .unsigned {} 3 false)) =
    .Tint .I32 .Signed (Translate.attr {}) :=
  type_member _

end CertiLean.Composites
