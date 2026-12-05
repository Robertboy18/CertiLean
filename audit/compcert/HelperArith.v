(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1 instances: lean.h's unsigned arithmetic helpers, one family over widths and operations

  Lean 4.35's lean.h has 135 [static inline] helpers named [lean_uint8_*], [lean_uint16_*],
  [lean_uint32_*], [lean_uint64_*] and [lean_usize_*].  95 of them are one family: the 15
  operations [add], [sub], [mul], [div], [mod], [land], [lor], [xor], [shift_left],
  [shift_right], [complement], [neg], [dec_eq], [dec_lt] and [dec_le] at each of the five
  widths, and the 20 conversions [to_uint8], [to_uint16], [to_uint32], [to_uint64] and
  [to_usize] of each width to the four others.  ccomp 3.18 gives each of them a body of the
  same shape, which depends only on the width ([uwidth]) and the operation ([aop]; its
  [Ato w] also names the five conversions of a width to itself, which lean.h does not have)
  and on the identifiers ccomp chose for its parameters and its temporary.  This file states
  that body once, as the Rocq function [arith_fn] of the width, the operation and the
  identifiers (and of the debug wrapper [dbg] of audit/compcert/HelperBodies.v), and proves
  once, in [arith_meets], that it meets its contract at every width and operation of the
  family that has a contract in [LeanRuntimeContracts.uint_functions]: the 75 operations and
  the conversions [to_uint32] of [uint8], [uint16], [uint64] and [usize] (79 helpers).

  The other 40 helpers of those names are outside the family: [to_nat], [of_nat],
  [of_nat_mk], [log2] (a loop), [to_float], [to_float32] and [once] at each width,
  [lean_uint64_mix_hash], [lean_usize_add_would_overflow] and
  [lean_usize_mul_would_overflow], and [lean_usize_add_checked] and [lean_usize_mul_checked],
  whose bodies are HelperBodies.v's [add_checked_fn] and [mul_checked_fn].

  [arith_fn] is a Rocq function and not a generator of 95 definitions: a generator's output
  would be 95 bodies with 95 proofs, and its correctness (that each output is the shape the
  proof covers) would be a claim about the generator, which no theorem states.  As a
  function, the bodies are the values of one term, the proof is one proof over its
  arguments, and audit/compcert/helper_exports.sh checks, by [vm_compute], that
  [SimplLocals.transf_function] of each helper of the family with a contract in each export
  it checks is [arith_fn] at that helper's width, operation and identifiers
  (audit/compcert/helper_exports.py, [BODIES]).  The bodies are ccomp 3.18's output of the
  pinned lean.h (its Clight export, as helper_exports.sh runs it), not a transcription of
  CompCert's source.

  The contract of a helper is the Lean-side one: [arith_out w o f] is the outcome the oracle
  [LeanRuntimeContracts.contract_answer] computes at the helper's name and signature
  ([uint_function_result f]: no event, memory unchanged, the value of the operation), from
  arguments that have the C types of the parameters ([val_casted]; [exprlist_casted]: every
  Clight call of the function passes such arguments, by CompCert's [cast_val_is_casted], so
  the premise holds at every call; at the 32-bit and 64-bit widths [uint_function_result]
  computes no outcome from other arguments, at [uint8_t] and [uint16_t] the premise excludes
  the [int] arguments with high bits set, which no call passes).

  The proof is one proof over the width and the operation.  The entry step is one lemma
  ([arith_enter]) over the parameter list [arith_params w o a b]: [function_entry2] binds
  the one or two parameters over the undefined temporary of the divisions (no local is
  allocated) and [dbg]'s annotations run to the body.  Only the body after the entry (its
  [return], and the test of the divisor of the divisions) is taken width by width and
  operation by operation, by the one tactic [body_ok].

  Proved, for every width and operation with a contract, every choice of identifiers with
  the stated distinctness ([arith_distinct]), every argument and memory the contract allows
  and every caller continuation:
  - [arith_meets]: [body_meets function_entry2 (arith_out w o f) (arith_fn w o a b t)] for
    the debug wrapper [dbg] of every [debug_ok] (HelperBodies.v; the instance at
    [SimplLocals.add_debug_params] is HelperExports.v's [debug_ok_simpl]).
  - [arith_enter]: the entry step and the annotations, at every width and operation (with
    or without a contract), from one or two arguments of the width ([arg_ok]).
  - [arith_allows]: every semantics with the runtime contracts allows every outcome of
    [arith_out w o f] at the helper's name and signature (HelperAlloc.v's
    [contract_answer_allows]).
  - [exprlist_casted] and [arith_tys_params]: the premise on the arguments holds at every
    call of the function.

  The 16 conversions of the family without a contract ([lean_uint32_to_uint8] and the
  others of [Ato] that [uint_function_of] does not list) have a body in [arith_fn] and no
  theorem here other than [arith_enter]. *)

From Stdlib Require Import String ZArith Zquot Bool List.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import Bridge.Internalize Bridge.HelperBodies Bridge.HelperAlloc.
Require Bridge.LeanRuntimeContracts.

(** ** The family *)

(** The widths: [uint8_t], [uint16_t], [uint32_t], [uint64_t] and [size_t]. *)
Inductive uwidth : Type := U8 | U16 | U32 | U64 | Usize.

(** The operations: the ten binary ones, the two unary ones, the three comparisons and the
    conversion to a width. *)
Inductive aop : Type :=
  | Aadd | Asub | Amul | Adiv | Amod | Aand | Aor | Axor | Ashl | Ashr
  | Anot | Aneg | Aeq | Alt | Ale | Ato (w: uwidth).

Definition uwidth_name (w: uwidth) : string :=
  match w with
  | U8 => "uint8" | U16 => "uint16" | U32 => "uint32" | U64 => "uint64" | Usize => "usize"
  end%string.

Definition aop_name (o: aop) : string :=
  match o with
  | Aadd => "add" | Asub => "sub" | Amul => "mul" | Adiv => "div" | Amod => "mod"
  | Aand => "land" | Aor => "lor" | Axor => "xor"
  | Ashl => "shift_left" | Ashr => "shift_right"
  | Anot => "complement" | Aneg => "neg"
  | Aeq => "dec_eq" | Alt => "dec_lt" | Ale => "dec_le"
  | Ato w => "to_" ++ uwidth_name w
  end%string.

(** The lean.h name of the helper of width [w] and operation [o]. *)
Definition arith_name (w: uwidth) (o: aop) : string :=
  ("lean_" ++ uwidth_name w ++ "_" ++ aop_name o)%string.

(** The C type of a width (x86-64: [size_t] is [unsigned long]). *)
Definition wty (w: uwidth) : type :=
  match w with U8 => tuchar | U16 => tushort | U32 => tuint | U64 | Usize => tulong end.

(** The type of the operations: [int] at the widths that C promotes to [int]. *)
Definition pty (w: uwidth) : type := match w with U8 | U16 => tint | _ => wty w end.

(** The type of [1U * a1] in the multiplications: [unsigned int], or [uint64_t]. *)
Definition mty (w: uwidth) : type := match w with U64 | Usize => tulong | _ => tuint end.

Definition unary (o: aop) : bool := match o with Anot | Aneg | Ato _ => true | _ => false end.

(** The result type: [uint8_t] for the comparisons, the target of a conversion, else the
    width. *)
Definition aret (w: uwidth) (o: aop) : type :=
  match o with Aeq | Alt | Ale => tuchar | Ato w' => wty w' | _ => wty w end.

(** The parameters' types, the parameters [a] and [b] and the temporary [t] (of the
    divisions only). *)
Definition arith_tys (w: uwidth) (o: aop) : list type :=
  if unary o then wty w :: nil else wty w :: wty w :: nil.

Definition arith_params (w: uwidth) (o: aop) (a b: ident) : list (ident * type) :=
  (a, wty w) :: (if unary o then nil else (b, wty w) :: nil).

Definition arith_temps (w: uwidth) (o: aop) (t: ident) : list (ident * type) :=
  match o with Adiv | Amod => (t, pty w) :: nil | _ => nil end.

(** The width in bits that the shifts take the distance modulo: [8], [16], [32], [64] and
    [sizeof(size_t) * 8]. *)
Definition shift_bits (w: uwidth) : expr :=
  match w with
  | U8 => Econst_int (Int.repr 8) tint
  | U16 => Econst_int (Int.repr 16) tint
  | U32 => Econst_int (Int.repr 32) tint
  | U64 => Econst_int (Int.repr 64) tint
  | Usize => Ebinop Omul (Esizeof tulong tulong) (Econst_int (Int.repr 8) tint) tulong
  end.

(** The body after [SimplLocals] (the parameters are temporaries):
    [a1 + a2], [a1 - a2], [1U * a1 * a2] ([a1 * a2] for [size_t]),
    [a2 == 0 ? 0 : a1 / a2], [a2 == 0 ? a1 : a1 % a2], [a & b], [a | b], [a ^ b],
    [a << (b % bits)], [a >> (b % bits)], [~a], [-a], [a1 == a2], [a1 < a2], [a1 <= a2] and
    the cast [(t)a]. *)
Definition arith_stmt (w: uwidth) (o: aop) (a b t: ident) : statement :=
  let x := Etempvar a (wty w) in
  let y := Etempvar b (wty w) in
  let p := pty w in
  match o with
  | Aadd => Sreturn (Some (Ebinop Oadd x y p))
  | Asub => Sreturn (Some (Ebinop Osub x y p))
  | Amul => Sreturn (Some (match w with
      | Usize => Ebinop Omul x y tulong
      | _ => Ebinop Omul (Ebinop Omul (Econst_int (Int.repr 1) tuint) x (mty w)) y (mty w)
      end))
  | Adiv => Ssequence
      (Sifthenelse (Ebinop Oeq y (Econst_int (Int.repr 0) tint) tint)
        (Sset t (Ecast (Econst_int (Int.repr 0) tint) p))
        (Sset t (Ecast (Ebinop Odiv x y p) p)))
      (Sreturn (Some (Etempvar t p)))
  | Amod => Ssequence
      (Sifthenelse (Ebinop Oeq y (Econst_int (Int.repr 0) tint) tint)
        (Sset t (Ecast x p))
        (Sset t (Ecast (Ebinop Omod x y p) p)))
      (Sreturn (Some (Etempvar t p)))
  | Aand => Sreturn (Some (Ebinop Oand x y p))
  | Aor => Sreturn (Some (Ebinop Oor x y p))
  | Axor => Sreturn (Some (Ebinop Oxor x y p))
  | Ashl => Sreturn (Some (Ebinop Oshl x (Ebinop Omod y (shift_bits w) p) p))
  | Ashr => Sreturn (Some (Ebinop Oshr x (Ebinop Omod y (shift_bits w) p) p))
  | Anot => Sreturn (Some (Eunop Onotint x p))
  | Aneg => Sreturn (Some (Eunop Oneg x p))
  | Aeq => Sreturn (Some (Ebinop Oeq x y tint))
  | Alt => Sreturn (Some (Ebinop Olt x y tint))
  | Ale => Sreturn (Some (Ebinop Ole x y tint))
  | Ato w' => Sreturn (Some (Ecast x (wty w')))
  end.

(** The distinctness the proof needs: the two parameters, and the temporary from them. *)
Definition arith_distinct (o: aop) (a b t: ident) : Prop :=
  match o with
  | Adiv | Amod => a <> b /\ t <> a /\ t <> b
  | Anot | Aneg | Ato _ => True
  | _ => a <> b
  end.

(** The contract: from arguments of the parameters' types, the oracle's outcome. *)
Definition arith_out (w: uwidth) (o: aop) (f: LeanRuntimeContracts.uint_function) : contract :=
  under (fun vargs _ => list_forall2 val_casted vargs (arith_tys w o))
    (answer_out (LeanRuntimeContracts.answer_readonly (LeanRuntimeContracts.uint_function_result f))).

(** ** Facts on [int] and [int64] the bodies use *)

Local Open Scope Z_scope.

(** An argument of a width's type. *)
Definition arg_ok (w: uwidth) (v: val) : Prop :=
  match w with
  | U8 => exists x, v = Vint x /\ Int.zero_ext 8 x = x /\ Int.unsigned x < 65536
  | U16 => exists x, v = Vint x /\ Int.zero_ext 16 x = x /\ Int.unsigned x < 65536
  | U32 => exists x, v = Vint x
  | U64 | Usize => (exists x, v = Vlong x) \/ (exists b o, v = Vptr b o)
  end.

Lemma ze_bound: forall n x, 0 <= n <= 16 -> Int.zero_ext n x = x -> Int.unsigned x < 65536.
Proof.
  intros n x Hn E. rewrite <- E.
  assert (R: 0 <= Int.unsigned (Int.zero_ext n x) < two_p n)
    by (apply Int.zero_ext_range; change Int.zwordsize with 32; lia).
  assert (T: two_p n <= two_p 16) by (apply two_p_monotone; lia).
  change (two_p 16) with 65536 in T. lia.
Qed.

Lemma arg_casted: forall w v, val_casted v (wty w) -> arg_ok w v.
Proof.
  intros w v H; destruct w; cbv [wty tuchar tushort tuint tulong] in H; inversion H; subst; cbv [arg_ok];
    try (match goal with P: _ = false |- _ => solve [vm_compute in P; discriminate P] end); eauto;
    (eexists; split; [reflexivity | split; [eassumption | eapply ze_bound; [|eassumption]; lia]]).
Qed.

Lemma casted1: forall vs t1, list_forall2 val_casted vs (t1 :: nil) ->
  exists v1, vs = v1 :: nil /\ val_casted v1 t1.
Proof.
  intros vs t1 H. inversion H as [|v1 vs' ? ? C1 H']; subst.
  inversion H'; subst. eauto.
Qed.

Lemma casted2: forall vs t1 t2, list_forall2 val_casted vs (t1 :: t2 :: nil) ->
  exists v1 v2, vs = v1 :: v2 :: nil /\ val_casted v1 t1 /\ val_casted v2 t2.
Proof.
  intros vs t1 t2 H. inversion H as [|v1 vs' ? ? C1 H']; subst.
  inversion H' as [|v2 vs'' ? ? C2 H'']; subst. inversion H''; subst. eauto.
Qed.

(** The arguments [arith_out] allows: one or two (by [unary]), each [arg_ok] at the width. *)
Lemma arith_args: forall w o vs, list_forall2 val_casted vs (arith_tys w o) ->
  exists v1 v2, vs = v1 :: (if unary o then nil else v2 :: nil) /\ arg_ok w v1 /\
    (if unary o then True else arg_ok w v2).
Proof.
  intros w o vs C. unfold arith_tys in C. destruct (unary o).
  - destruct (casted1 _ _ C) as (v1 & -> & C1). exists v1, Vundef.
    split; [reflexivity | split; [apply arg_casted; exact C1 | exact I]].
  - destruct (casted2 _ _ _ C) as (v1 & v2 & -> & C1 & C2). exists v1, v2.
    split; [reflexivity | split; apply arg_casted; assumption].
Qed.

(** At most 16 bits: [signed] is [unsigned], and the signed operations C applies to the
    promoted arguments are the unsigned ones. *)
Lemma sm_signed: forall x, Int.unsigned x < 65536 -> Int.signed x = Int.unsigned x.
Proof. intros x B. apply Int.signed_eq_unsigned. change Int.max_signed with 2147483647. lia. Qed.

Lemma sm_lt: forall x y, Int.unsigned x < 65536 -> Int.unsigned y < 65536 ->
  Int.lt x y = Int.ltu x y.
Proof. intros x y Bx By. unfold Int.lt, Int.ltu. rewrite !sm_signed by assumption. reflexivity. Qed.

Lemma sm_divs: forall x y, Int.unsigned x < 65536 -> Int.unsigned y < 65536 ->
  Int.divs x y = Int.divu x y.
Proof.
  intros x y Bx By. unfold Int.divs, Int.divu. rewrite !sm_signed by assumption.
  f_equal. apply Zquot_Zdiv_pos; generalize (Int.unsigned_range x) (Int.unsigned_range y); lia.
Qed.

Lemma sm_mods: forall x y, Int.unsigned x < 65536 -> Int.unsigned y < 65536 ->
  Int.eq y Int.zero = false -> Int.mods x y = Int.modu x y.
Proof.
  intros x y Bx By E. unfold Int.mods, Int.modu. rewrite !sm_signed by assumption.
  assert (U: Int.unsigned y <> 0).
  { intro U. assert (Y: y = Int.zero) by (rewrite <- (Int.repr_unsigned y), U; reflexivity).
    subst y. rewrite Int.eq_true in E. discriminate E. }
  f_equal. apply Zrem_Zmod_pos; generalize (Int.unsigned_range x) (Int.unsigned_range y); lia.
Qed.

Lemma sm_not_min: forall x, Int.unsigned x < 65536 -> Int.eq x (Int.repr Int.min_signed) = false.
Proof.
  intros x B. apply Int.eq_false. intro E. subst x.
  change (Int.unsigned (Int.repr Int.min_signed)) with 2147483648 in B. lia.
Qed.

Lemma sm_shr: forall x n, Int.unsigned x < 65536 -> Int.shr x n = Int.shru x n.
Proof.
  intros x n B. apply Int.shr_shru_positive. rewrite sm_signed by assumption.
  generalize (Int.unsigned_range x); lia.
Qed.

(** The shift distance [b % bits] is below the word size. *)
Lemma modu_ltu32: forall y n, 0 < n <= 32 -> Int.ltu (Int.modu y (Int.repr n)) Int.iwordsize = true.
Proof.
  intros y n Hn. unfold Int.ltu, Int.modu.
  rewrite (Int.unsigned_repr n) by (change Int.max_unsigned with 4294967295; lia).
  assert (R: 0 <= Int.unsigned y mod n < n) by (apply Z.mod_pos_bound; lia).
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  change (Int.unsigned Int.iwordsize) with 32.
  destruct (zlt (Int.unsigned y mod n) 32); [reflexivity | lia].
Qed.

Lemma modu_ltu64: forall y n, 0 < n <= 64 ->
  Int64.ltu (Int64.modu y (Int64.repr n)) Int64.iwordsize = true.
Proof.
  intros y n Hn. unfold Int64.ltu, Int64.modu.
  rewrite (Int64.unsigned_repr n) by (change Int64.max_unsigned with 18446744073709551615; lia).
  assert (R: 0 <= Int64.unsigned y mod n < n) by (apply Z.mod_pos_bound; lia).
  rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
  change (Int64.unsigned Int64.iwordsize) with 64.
  destruct (zlt (Int64.unsigned y mod n) 64); [reflexivity | lia].
Qed.

(** [1U * a] is [a]. *)
Lemma one_mul32: forall x, Int.mul (Int.repr 1) x = x.
Proof. intros x. change (Int.repr 1) with Int.one. rewrite Int.mul_commut. apply Int.mul_one. Qed.

Lemma one_mul64: forall x, Int64.mul (Int64.repr (Int.unsigned (Int.repr 1))) x = x.
Proof.
  intros x. change (Int64.repr (Int.unsigned (Int.repr 1))) with Int64.one.
  rewrite Int64.mul_commut. apply Int64.mul_one.
Qed.

(** The operations at a zero divisor, which the bodies do not divide by. *)
Lemma divu_zero32: forall x, Int.divu x Int.zero = Int.zero.
Proof. intros x. unfold Int.divu. rewrite Int.unsigned_zero, Z.div_0_r. reflexivity. Qed.

Lemma modu_zero32: forall x, Int.modu x Int.zero = x.
Proof. intros x. unfold Int.modu. rewrite Int.unsigned_zero, Z.mod_0_r. apply Int.repr_unsigned. Qed.

Lemma divu_zero64: forall x, Int64.divu x Int64.zero = Int64.zero.
Proof. intros x. unfold Int64.divu. rewrite Int64.unsigned_zero, Z.div_0_r. reflexivity. Qed.

Lemma modu_zero64: forall x, Int64.modu x Int64.zero = x.
Proof. intros x. unfold Int64.modu. rewrite Int64.unsigned_zero, Z.mod_0_r. apply Int64.repr_unsigned. Qed.

(** A comparison's [int] result, converted to [uint8_t], and as an [if] condition. *)
Lemma ret_bool: forall c c' m, c = c' ->
  sem_cast (Val.of_bool c) tint tuchar m = Some (Vint (if c' then Int.one else Int.zero)).
Proof. intros c c' m <-. destruct c; reflexivity. Qed.

Lemma bool_of_bool: forall c c' m, c = c' -> bool_val (Val.of_bool c) tint m = Some c'.
Proof. intros c c' m <-. destruct c; reflexivity. Qed.

(** ** The steps of the proof *)

Ltac tmp_ok := try unfold set_opttemp; rewrite ?PTree.gso by congruence; apply PTree.gss.

(** An operation whose [Cop] result is stuck on a condition the context decides: the
    divisions at a divisor that is not zero ([E]), and the signed remainder of a promoted
    argument of at most 16 bits. *)
Ltac sem_ok :=
  first
  [ reflexivity
  | match goal with
    | E: Int.eq ?y Int.zero = false |- sem_binary_operation _ _ (Vint ?x) _ (Vint ?y) _ _ = Some _ =>
      first
      [ transitivity (if Int.eq y Int.zero then None else Some (Vint (Int.divu x y)));
        [reflexivity | rewrite E; reflexivity]
      | transitivity (if Int.eq y Int.zero then None else Some (Vint (Int.modu x y)));
        [reflexivity | rewrite E; reflexivity]
      | transitivity (if Int.eq y Int.zero || Int.eq x (Int.repr Int.min_signed) && Int.eq y Int.mone
                      then None else Some (Vint (Int.divs x y)));
        [reflexivity | rewrite E, (sm_not_min x), (sm_divs x y) by assumption; reflexivity]
      | transitivity (if Int.eq y Int.zero || Int.eq x (Int.repr Int.min_signed) && Int.eq y Int.mone
                      then None else Some (Vint (Int.mods x y)));
        [reflexivity | rewrite E, (sm_not_min x), (sm_mods x y) by assumption; reflexivity] ]
    | E: Int64.eq ?y Int64.zero = false |- sem_binary_operation _ _ (Vlong ?x) _ (Vlong ?y) _ _ = Some _ =>
      first
      [ transitivity (if Int64.eq y Int64.zero then None else Some (Vlong (Int64.divu x y)));
        [reflexivity | rewrite E; reflexivity]
      | transitivity (if Int64.eq y Int64.zero then None else Some (Vlong (Int64.modu x y)));
        [reflexivity | rewrite E; reflexivity] ]
    | |- sem_binary_operation _ Omod (Vint ?y) _ (Vint ?k) _ _ = Some _ =>
      transitivity (if Int.eq k Int.zero || Int.eq y (Int.repr Int.min_signed) && Int.eq k Int.mone
                    then None else Some (Vint (Int.mods y k)));
      [reflexivity
      | rewrite (sm_not_min y) by assumption;
        rewrite (sm_mods y k) by (first [assumption | exact eq_refl]); reflexivity]
    end ].

Ltac ev2 := repeat match goal with
  | |- eval_expr _ _ _ _ (Etempvar _ _) _ => eapply eval_Etempvar; tmp_ok
  | |- eval_expr _ _ _ _ (Ecast _ _) _ => eapply eval_Ecast
  | |- eval_expr _ _ _ _ (Ebinop _ _ _ _) _ => eapply eval_Ebinop
  | |- eval_expr _ _ _ _ (Eunop _ _ _) _ => eapply eval_Eunop
  | |- eval_expr _ _ _ _ (Econst_int _ _) _ => apply eval_Econst_int
  | |- eval_expr _ _ _ _ (Esizeof _ _) _ => apply eval_Esizeof
  | |- _ = Some _ => sem_ok
  end.

(** The shift at the distance [b % bits], which is below the word size. *)
Ltac shift_sem :=
  match goal with
  | |- sem_binary_operation _ _ (Vint ?x) _ (Vint ?s) _ _ = Some _ =>
    first
    [ transitivity (if Int.ltu s Int.iwordsize then Some (Vint (Int.shl x s)) else None); [reflexivity|]
    | transitivity (if Int.ltu s Int.iwordsize then Some (Vint (Int.shru x s)) else None); [reflexivity|]
    | transitivity (if Int.ltu s Int.iwordsize then Some (Vint (Int.shr x s)) else None);
      [reflexivity | rewrite sm_shr by assumption] ];
    rewrite modu_ltu32 by lia; reflexivity
  | |- sem_binary_operation _ _ (Vlong ?x) _ (Vlong ?s) _ _ = Some _ =>
    first
    [ transitivity (if Int64.ltu s Int64.iwordsize then Some (Vlong (Int64.shl x s)) else None); [reflexivity|]
    | transitivity (if Int64.ltu s Int64.iwordsize then Some (Vlong (Int64.shru x s)) else None); [reflexivity|] ];
    rewrite modu_ltu64 by lia; reflexivity
  end.

(** A comparison's boolean is the contract's: the unsigned one, or at the promoted widths
    the signed one, which is the same at most 16 bits. *)
Ltac cmp_eq :=
  first
  [ reflexivity
  | match goal with
    | |- _ = Int.ltu ?x ?y => transitivity (Int.lt x y); [reflexivity | apply sm_lt; assumption]
    | |- _ = negb (Int.ltu ?y ?x) =>
        transitivity (negb (Int.lt y x)); [reflexivity | rewrite sm_lt by assumption; reflexivity]
    end ].

(** ** The entry step *)

(** The temporaries after [function_entry2]: [a] (and [b] at the binary operations) bound to
    the arguments, over the temporary of the divisions, undefined. *)
Definition arith_le (w: uwidth) (o: aop) (a b t: ident) (v1 v2: val) : temp_env :=
  if unary o then PTree.set a v1 (create_undef_temps (arith_temps w o t))
  else PTree.set b v2 (PTree.set a v1 (create_undef_temps (arith_temps w o t))).

Lemma distinct_ab: forall o a b t, arith_distinct o a b t -> unary o = false -> a <> b.
Proof.
  intros o a b t N U. destruct o; cbv [arith_distinct unary] in N, U; try discriminate U; tauto.
Qed.

Lemma arith_bind: forall w o a b t v1 v2,
  bind_parameter_temps (arith_params w o a b) (v1 :: (if unary o then nil else v2 :: nil))
    (create_undef_temps (arith_temps w o t)) = Some (arith_le w o a b t v1 v2).
Proof. intros w o a b t v1 v2. unfold arith_params, arith_le. destruct (unary o); reflexivity. Qed.

Lemma arith_norepet: forall w o a b, (unary o = false -> a <> b) ->
  list_norepet (var_names (arith_params w o a b)).
Proof.
  intros w o a b. unfold arith_params. destruct (unary o); intros D; simpl.
  - constructor; [intros [] | constructor].
  - constructor; [intros [E|[]]; exact (D eq_refl (eq_sym E)) | constructor; [intros [] | constructor]].
Qed.

Lemma arith_disjoint: forall w o a b t, arith_distinct o a b t ->
  list_disjoint (var_names (arith_params w o a b)) (var_names (arith_temps w o t)).
Proof.
  intros w o a b t N x y X Y.
  destruct o; simpl in X, Y, N; try contradiction Y;
    destruct N as (_ & Ta & Tb); destruct Y as [<-|[]]; destruct X as [<-|[<-|[]]]; congruence.
Qed.

(** An argument of a width converts to the width's own promoted type. *)
Lemma arg_cast: forall w v m, arg_ok w v -> exists v', sem_cast v (wty w) (typeconv (wty w)) m = Some v'.
Proof.
  intros w v m A. destruct w; cbv [arg_ok] in A.
  - destruct A as (x & -> & _). eexists; reflexivity.
  - destruct A as (x & -> & _). eexists; reflexivity.
  - destruct A as (x & ->). eexists; reflexivity.
  - destruct A as [(x & ->) | (b & ofs & ->)]; eexists; reflexivity.
  - destruct A as [(x & ->) | (b & ofs & ->)]; eexists; reflexivity.
Qed.

(** Every parameter is set in [arith_le] to an argument of the width. *)
Lemma arith_params_set: forall w o a b t v1 v2 m,
  (unary o = false -> a <> b) -> arg_ok w v1 -> (if unary o then True else arg_ok w v2) ->
  params_set (arith_params w o a b) (arith_le w o a b t v1 v2) m.
Proof.
  intros w o a b t v1 v2 m. unfold arith_params, arith_le.
  destruct (unary o); intros D A1 A2 id ty IN.
  - destruct IN as [IN|[]]. injection IN as <- <-.
    destruct (arg_cast w v1 m A1) as [v' C]. exists v1, v'. split; [apply PTree.gss | exact C].
  - destruct IN as [IN|[IN|[]]]; injection IN as <- <-.
    + destruct (arg_cast w v1 m A1) as [v' C]. exists v1, v'. split; [|exact C].
      rewrite PTree.gso by exact (D eq_refl). apply PTree.gss.
    + destruct (arg_cast w v2 m A2) as [v' C]. exists v2, v'. split; [apply PTree.gss | exact C].
Qed.

Section ARITH.

Variable ge: genv.
Variable dbg: list (ident * type) -> statement -> statement.
Hypothesis DBG: debug_ok ge dbg.

Local Abbreviation return_star := (HelperBodies.return_star ge).

(** The body of the helper of width [w] and operation [o], at the parameters [a] and [b]
    and the temporary [t]. *)
Definition arith_fn (w: uwidth) (o: aop) (a b t: ident) : function := {|
  fn_return := aret w o; fn_callconv := cc_default; fn_params := arith_params w o a b;
  fn_vars := nil; fn_temps := arith_temps w o t;
  fn_body := dbg (arith_params w o a b) (arith_stmt w o a b t) |}.

Lemma step_then: forall s1 s2 s3,
  stepf function_entry2 ge s1 E0 s2 -> star (stepf function_entry2) ge s2 E0 s3 ->
  star (stepf function_entry2) ge s1 E0 s3.
Proof. intros s1 s2 s3 S T. eapply star_left; [exact S | exact T | reflexivity]. Qed.

Lemma star_then: forall s1 s2 s3,
  star (stepf function_entry2) ge s1 E0 s2 -> star (stepf function_entry2) ge s2 E0 s3 ->
  star (stepf function_entry2) ge s1 E0 s3.
Proof. intros s1 s2 s3 S T. eapply star_trans; [exact S | exact T | reflexivity]. Qed.

(** The entry step and [dbg]'s annotations, once for every width and operation: from one or
    two arguments of the width, the body [arith_stmt] in [arith_le]. *)
Lemma arith_enter: forall w o a b t v1 v2 k m,
  arith_distinct o a b t -> arg_ok w v1 -> (if unary o then True else arg_ok w v2) ->
  star (stepf function_entry2) ge
    (Callstate (Internal (arith_fn w o a b t)) (v1 :: (if unary o then nil else v2 :: nil)) k m) E0
    (State (arith_fn w o a b t) (arith_stmt w o a b t) k empty_env (arith_le w o a b t v1 v2) m).
Proof.
  intros w o a b t v1 v2 k m N A1 A2.
  assert (D: unary o = false -> a <> b) by exact (distinct_ab o a b t N).
  eapply step_then.
  - exact (HelperBodies.entry2 ge (arith_fn w o a b t) _ m _ k (arith_norepet w o a b D)
      (arith_disjoint w o a b t N) eq_refl (arith_bind w o a b t v1 v2)).
  - exact (DBG (arith_fn w o a b t) (arith_params w o a b) (arith_stmt w o a b t) k empty_env
      (arith_le w o a b t v1 v2) m (arith_params_set w o a b t v1 v2 m D A1 A2)).
Qed.

(** The integer divisions: the test of the divisor, the assignment of the temporary and its
    return. *)
Ltac divmod32 y :=
  let E := fresh "E" in
  eapply step_then; [apply step_seq |];
  destruct (Int.eq y Int.zero) eqn:E;
  [ eapply step_then; [eapply step_ifthenelse with (b := true); [ev2 | apply bool_of_bool; exact E] |];
    eapply step_then; [eapply step_set; ev2 |];
    eapply step_then; [apply step_skip_seq |];
    rewrite (Int.same_if_eq _ _ E);
    eapply return_star; [ev2 | rewrite ?divu_zero32, ?modu_zero32; reflexivity | assumption]
  | eapply step_then; [eapply step_ifthenelse with (b := false); [ev2 | apply bool_of_bool; exact E] |];
    eapply step_then; [eapply step_set; ev2 |];
    eapply step_then; [apply step_skip_seq |];
    eapply return_star; [ev2 | reflexivity | assumption] ].

Ltac divmod64 y :=
  let E := fresh "E" in
  eapply step_then; [apply step_seq |];
  destruct (Int64.eq y Int64.zero) eqn:E;
  [ eapply step_then; [eapply step_ifthenelse with (b := true); [ev2 | apply bool_of_bool; exact E] |];
    eapply step_then; [eapply step_set; ev2 |];
    eapply step_then; [apply step_skip_seq |];
    rewrite (Int64.same_if_eq _ _ E);
    eapply return_star; [ev2 | rewrite ?divu_zero64, ?modu_zero64; reflexivity | assumption]
  | eapply step_then; [eapply step_ifthenelse with (b := false); [ev2 | apply bool_of_bool; exact E] |];
    eapply step_then; [eapply step_set; ev2 |];
    eapply step_then; [apply step_skip_seq |];
    eapply return_star; [ev2 | reflexivity | assumption] ].

Ltac body_ok :=
  match goal with
  | |- star _ _ (State _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _) _ (Returnstate (Vint ?r) _ _) =>
      match r with
      | context [Int.divu _ ?y] => divmod32 y
      | context [Int.modu _ ?y] => divmod32 y
      end
  | |- star _ _ (State _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _) _ (Returnstate (Vlong ?r) _ _) =>
      match r with
      | Int64.divu _ ?y => divmod64 y
      | Int64.modu _ ?y => divmod64 y
      end
  | |- star _ _ (State _ (Sreturn (Some (Ebinop Omul (Ebinop Omul _ _ tuint) _ tuint))) _ _ _ _) _
          (Returnstate (Vint ?r) _ _) =>
      match r with context [Int.mul ?x ?y] =>
        eapply return_star with (v := Vint (Int.mul (Int.mul (Int.repr 1) x) y));
        [ev2 | rewrite one_mul32; reflexivity | assumption]
      end
  | |- star _ _ (State _ (Sreturn (Some (Ebinop Omul (Ebinop Omul _ _ tulong) _ tulong))) _ _ _ _) _
          (Returnstate (Vlong (Int64.mul ?x ?y)) _ _) =>
      eapply return_star with (v := Vlong (Int64.mul (Int64.mul (Int64.repr (Int.unsigned (Int.repr 1))) x) y));
      [ev2 | rewrite one_mul64; reflexivity | assumption]
  | |- star _ _ (State _ (Sreturn (Some (Ebinop _ _ (Ebinop Omod _ _ _) _))) _ _ _ _) _ (Returnstate ?V _ _) =>
      match V with
      | context [Int.modu ?y ?n] =>
          eapply return_star;
          [eapply eval_Ebinop with (v2 := Vint (Int.modu y n)); [ev2 | ev2 | shift_sem] | reflexivity | assumption]
      | context [Int64.modu ?y ?n] =>
          eapply return_star;
          [eapply eval_Ebinop with (v2 := Vlong (Int64.modu y n)); [ev2 | ev2 | shift_sem] | reflexivity | assumption]
      end
  | |- star _ _ (State _ (Sreturn (Some _)) _ _ _ _) _ _ =>
      eapply return_star; [ev2 | first [reflexivity | apply ret_bool; cmp_eq] | assumption]
  end.

(** One argument of [arith_args] split at its width. *)
Ltac arg_split A x zx Bx :=
  lazymatch type of A with
  | True => clear A
  | arg_ok ?w _ =>
      lazymatch w with
      | U8 => destruct A as (x & -> & zx & Bx)
      | U16 => destruct A as (x & -> & zx & Bx)
      | U32 => destruct A as (x & ->)
      | _ => destruct A as [(x & ->) | (? & ? & ->)]
      end
  end.

(** The family meets its contract: the body of every helper of [uint_functions], at every
    choice of the identifiers with [arith_distinct], from every argument and memory
    [arith_out] allows, runs to the oracle's outcome, for every caller continuation. *)
Theorem arith_meets: forall w o a b t f,
  LeanRuntimeContracts.uint_function_of (arith_name w o) = Some f ->
  arith_distinct o a b t ->
  body_meets function_entry2 (arith_out w o f) (arith_fn w o a b t) ge.
Proof.
  intros w o a b t f F N vargs m tr v m' k [C R] CC.
  revert R. unfold answer_out, LeanRuntimeContracts.answer_readonly.
  destruct (LeanRuntimeContracts.uint_function_result f vargs m) as [v0|] eqn:RES;
    intro R; [|discriminate R].
  injection R as <- <- <-.
  destruct (arith_args w o vargs C) as (v1 & v2 & -> & A1 & A2); clear C.
  eapply star_then; [exact (arith_enter w o a b t v1 v2 k m N A1 A2) |].
  destruct o as [| | | | | | | | | | | | | | |w']; destruct w; try destruct w'.
  all: cbv [arith_name uwidth_name aop_name LeanRuntimeContracts.uint_function_of
       LeanRuntimeContracts.uint_functions LeanRuntimeContracts.uint32_functions
       LeanRuntimeContracts.uint64_functions LeanRuntimeContracts.usize_functions
       LeanRuntimeContracts.uint8_functions LeanRuntimeContracts.uint16_functions
       find option_map String.eqb Ascii.eqb Bool.eqb andb fst snd app String.append] in F.
  all: try discriminate F.
  all: injection F as <-.
  all: cbv [arith_distinct] in N; repeat match goal with H: _ /\ _ |- _ => destruct H end.
  all: cbv [unary] in A2, RES |- *.
  all: let x := fresh "x" in let zx := fresh "zx" in let Bx := fresh "Bx" in
    let y := fresh "y" in let zy := fresh "zy" in let By := fresh "By" in
    arg_split A1 x zx Bx; arg_split A2 y zy By.
  all: cbv [LeanRuntimeContracts.uint_function_result LeanRuntimeContracts.uint32_binary_result
       LeanRuntimeContracts.uint32_unary_result LeanRuntimeContracts.uint32_compare_result
       LeanRuntimeContracts.uint64_binary_result LeanRuntimeContracts.uint64_unary_result
       LeanRuntimeContracts.uint64_compare_result LeanRuntimeContracts.uint64_narrow_result
       LeanRuntimeContracts.small_binary_result LeanRuntimeContracts.small_unary_result
       LeanRuntimeContracts.small_compare_result LeanRuntimeContracts.small_widen_result
       LeanRuntimeContracts.width_zext LeanRuntimeContracts.width_bits] in RES.
  all: try discriminate RES.
  all: try rewrite zx in RES; try rewrite zy in RES.
  all: injection RES as <-.
  all: cbv [arith_fn arith_stmt arith_params arith_temps arith_le create_undef_temps aret wty pty
       mty shift_bits unary].
  all: body_ok.
Qed.

End ARITH.

(** ** The premise and the oracle *)

(** The premise of [arith_out] holds at every call of the function: Clight's
    [eval_exprlist] converts each argument to its parameter's type
    ([cast_val_is_casted]). *)
Lemma exprlist_casted: forall ge e le m al tl vl, eval_exprlist ge e le m al tl vl ->
  forall ps, type_of_params ps = tl -> list_forall2 val_casted vl (map snd ps).
Proof.
  induction 1 as [|a bl ty tyl v1 v2 vl E1 C1 EL IH]; intros [|[id ty'] ps] T; simpl in T;
    try discriminate T.
  - constructor.
  - injection T as <- T. simpl. constructor;
      [eapply cast_val_is_casted; eassumption | apply IH; first [exact T | symmetry; exact T]].
Qed.

Lemma arith_tys_params: forall w o a b, arith_tys w o = map snd (arith_params w o a b).
Proof. intros w o a b. unfold arith_tys, arith_params. destruct (unary o); reflexivity. Qed.

(** The oracle at the helper's name and signature is its [uint_function_result]. *)
Lemma arith_answer: forall se inits w o f,
  LeanRuntimeContracts.uint_function_of (arith_name w o) = Some f ->
  LeanRuntimeContracts.contract_answer se inits (arith_name w o) (LeanRuntimeContracts.uint_function_sig f) =
  LeanRuntimeContracts.answer_readonly (LeanRuntimeContracts.uint_function_result f).
Proof.
  intros se inits w o f F. unfold LeanRuntimeContracts.contract_answer, LeanRuntimeContracts.uint_answer.
  rewrite F. cbv beta iota.
  destruct (signature_eq _ _) as [_|NE]; [reflexivity | exfalso; exact (NE eq_refl)].
Qed.

(** Every semantics with the runtime contracts allows each outcome of [arith_out] at the
    helper's name and signature. *)
Corollary arith_allows: forall inits sem,
  LeanRuntimeContracts.LeanRuntimeContracts sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits sem ->
  forall w o f, LeanRuntimeContracts.uint_function_of (arith_name w o) = Some f ->
  allows sem (arith_name w o) (LeanRuntimeContracts.uint_function_sig f) (fun _ => arith_out w o f).
Proof.
  intros inits sem RC MI w o f F se vargs m t v m' [_ K].
  apply (contract_answer_allows inits sem RC MI). rewrite arith_answer by exact F. exact K.
Qed.
