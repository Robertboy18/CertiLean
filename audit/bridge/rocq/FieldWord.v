(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The field read of the field entry: [(uint32_t)( *a >> 1)] at the address [a] of a word
    of a Lean object, in CompCert 3.18's Clight.

    The C0 wrapper of a function whose result is a constructor holding a boxed [uint32_t]
    returns field 0 unboxed, with no external call:
    [t = f(x); return (uint32_t)( *(uint64_t * )((char * )t + 8) >> 1);].  lean.h stores a
    boxed scalar [n] as the word [2 n + 1] ([lean_box], [lean_box_uint32]); field [i] of a
    constructor is the word at byte offset [8 + 8 i] ([lean_ctor_obj_cptr(o) + i]).

    - [unbox_word a]: the read [(uint32_t)( *a >> 1)] of the [uint64_t] at [a].
    - [unbox_word_eval]: at every global and local environment, temporaries and memory, if
      [a] evaluates to a pointer whose [Mint64] cell holds [Vlong (2 n + 1)], then
      [unbox_word a] evaluates to [Vint n], for every [n].  This is the value relation the
      read needs: the cell holds the boxed scalar of [n] ([box_uint32_out] of
      audit/compcert/HelperBodies.v gives exactly [Vlong (Int64.repr (2 n + 1))]).
    - Two address forms of word [k] of the object a temporary [t] points to, at every
      pointer type of [t], block, offset and [k]: [word_addr t ty k] ([(uint64_t * )t + k],
      its Clight form) evaluates to the offset [8 * k] ([word_addr_eval]);
      [byte_addr t ty sg k] ([(uint64_t * )((char * )t + k)], the C text of the wrapper as
      CompCert's front end elaborates it, [char] of signedness [sg]) to the offset [k]
      ([byte_addr_eval]).
    - [field_word_eval], [field_byte_eval]: the two joined, the read of word [k] (offset
      [8 k]) or of byte offset [k] holding [Vlong (2 n + 1)] is [Vint n].

    Scope: every program, environment and memory (a CompCert lemma; the value in the cell is
    a premise).  What gives the premise at the entry: [lean_ctor_set] of the boxed scalar at
    field [i] of the object [lean_alloc_ctor] returned ([ctor_set_load], audit/compcert/
    HelperHeader.v, at [field_offset i = 8 * (1 + i)]; the pointer is Lean's next block by
    [alloc_ctor_state], audit/compcert/HelperAccess.v).  Needs only CompCert; compiled by audit/bridge/run.sh, which
    checks its Print Assumptions with check_assumptions.py. *)
From Stdlib Require Import ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Ctypes Cop Clight.

Local Abbreviation tulong := (Tlong Unsigned noattr).
Local Abbreviation pulong := (Tpointer (Tlong Unsigned noattr) noattr).
Local Abbreviation pchar sg := (Tpointer (Tint I8 sg noattr) noattr).
Local Abbreviation tint := (Tint I32 Signed noattr).

(** [(uint32_t)( *a >> 1)]. *)
Definition unbox_word (a : expr) : expr :=
  Ecast (Ebinop Oshr (Ederef a tulong) (Econst_int (Int.repr 1) tint) tulong) (Tint I32 Unsigned noattr).

(** [(uint64_t * )t + k]. *)
Definition word_addr (t : ident) (ty : type) (k : int) : expr :=
  Ebinop Oadd (Ecast (Etempvar t ty) pulong) (Econst_int k tint) pulong.

(** [(uint64_t * )((char * )t + k)], with [char] of either signedness (the target's). *)
Definition byte_addr (t : ident) (ty : type) (sg : signedness) (k : int) : expr :=
  Ecast (Ebinop Oadd (Ecast (Etempvar t ty) (pchar sg)) (Econst_int k tint) (pchar sg)) pulong.

Lemma unbox_uint32 (n : int) :
  Int.repr (Int64.unsigned (Int64.shru (Int64.repr (2 * Int.unsigned n + 1)) (Int64.repr (Int.unsigned (Int.repr 1))))) = n.
Proof.
  pose proof (Int.unsigned_range n) as R.
  assert (M: Int.modulus = 4294967296) by reflexivity.
  assert (M64: Int64.max_unsigned = 18446744073709551615) by reflexivity.
  unfold Int64.shru. change (Int.unsigned (Int.repr 1)) with 1.
  rewrite (Int64.unsigned_repr 1) by lia.
  rewrite (Int64.unsigned_repr (2 * Int.unsigned n + 1)) by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  replace ((2 * Int.unsigned n + 1) / 2) with (Int.unsigned n)
    by (rewrite Z.add_comm, Z.mul_comm, Z.div_add by lia; reflexivity).
  rewrite Int64.unsigned_repr by lia.
  apply Int.repr_unsigned.
Qed.

Theorem unbox_word_eval ge e le m a b o n :
  eval_expr ge e le m a (Vptr b o) ->
  Mem.loadv Mint64 m (Vptr b o) = Some (Vlong (Int64.repr (2 * Int.unsigned n + 1))) ->
  eval_expr ge e le m (unbox_word a) (Vint n).
Proof.
  intros A L. econstructor.
  - econstructor.
    + eapply eval_Elvalue; [econstructor; exact A | eapply deref_loc_value; [reflexivity | exact L]].
    + constructor.
    + reflexivity.
  - exact (f_equal (fun x => Some (Vint x)) (unbox_uint32 n)).
Qed.

Theorem word_addr_eval ge e le m t ty k b o :
  le ! t = Some (Vptr b o) -> classify_cast ty pulong = cast_case_pointer ->
  eval_expr ge e le m (word_addr t ty k) (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k)))).
Proof.
  intros T C. econstructor.
  - econstructor; [econstructor; exact T|]. unfold sem_cast. cbn [typeof]. rewrite C. reflexivity.
  - constructor.
  - reflexivity.
Qed.

Theorem byte_addr_eval ge e le m t ty sg k b o :
  le ! t = Some (Vptr b o) -> classify_cast ty (pchar sg) = cast_case_pointer ->
  eval_expr ge e le m (byte_addr t ty sg k) (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints k)))).
Proof.
  intros T C. econstructor; [econstructor|].
  - econstructor; [econstructor; exact T|]. unfold sem_cast. cbn [typeof]. rewrite C. reflexivity.
  - constructor.
  - reflexivity.
  - reflexivity.
Qed.

Corollary field_word_eval ge e le m t ty k b o n :
  le ! t = Some (Vptr b o) -> classify_cast ty pulong = cast_case_pointer ->
  Mem.loadv Mint64 m (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k)))) =
    Some (Vlong (Int64.repr (2 * Int.unsigned n + 1))) ->
  eval_expr ge e le m (unbox_word (word_addr t ty k)) (Vint n).
Proof. intros T C. apply unbox_word_eval. exact (word_addr_eval ge e le m t ty k b o T C). Qed.

Corollary field_byte_eval ge e le m t ty sg k b o n :
  le ! t = Some (Vptr b o) -> classify_cast ty (pchar sg) = cast_case_pointer ->
  Mem.loadv Mint64 m (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints k)))) =
    Some (Vlong (Int64.repr (2 * Int.unsigned n + 1))) ->
  eval_expr ge e le m (unbox_word (byte_addr t ty sg k)) (Vint n).
Proof. intros T C. apply unbox_word_eval. exact (byte_addr_eval ge e le m t ty sg k b o T C). Qed.
