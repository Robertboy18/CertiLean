(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * A functional interpreter for CompCert 3.18 Clight, proved sound once

  This file defines an executable version of CompCert's [Clight.step1]
  (parameters as local variables, [function_entry1]) and proves, once and
  for all programs, that every step it accepts is a step of
  [Clight.step1], that every run it computes is a [Smallstep.star] of
  [Clight.step1], and that a run from the initial state of a program that
  ends in a final state is the behaviour [Terminates t r] of
  [Clight.semantics1 p].

  Later files run it by
  [vm_compute] on an exported program and transport the
  result to assembly through CompCert's [transf_clight_program_correct].

  Scope.  The interpreter is partial: it returns [None] (no claim) on the
  cases it does not implement, namely by-copy assignment of structs and
  unions, loads and stores of [By_nothing] types, and every external call
  the oracle does not answer.  Soundness is one way: an accepted step or run is a
  native Clight execution; a rejected step says nothing.

  External calls.  Both [Sbuiltin] statements and calls of [External]
  function definitions go to an explicit oracle keyed on the complete
  [external_function] (constructor, name and signature), the argument list
  and the input memory.  [OracleSound ge o] says that every answer of [o]
  is a member of CompCert's [Events.external_call] relation in the symbol
  environment [ge] of the program; it is a positive membership statement
  per answered call. *)

Require Import Coqlib Errors Maps Integers Floats Values AST Memory.
Require Import Events Globalenvs Smallstep Behaviors Ctypes Cop Clight.
Require Import Axioms.

(** ** External-call oracle *)

Definition oracle : Type :=
  external_function -> list val -> mem -> option (trace * val * mem).

(** Every answer of the oracle is a member of [external_call] in [ge]. *)
Definition OracleSound (ge: Senv.t) (o: oracle) : Prop :=
  forall ef args m t v m',
    o ef args m = Some (t, v, m') ->
    external_call ef ge args m t v m'.

(** A recorded external call: the complete external function, its
  arguments and input memory, and the answer (trace, result, output
  memory).  [CallSound ge c] is the positive membership statement of one
  call in CompCert's [external_call] relation. *)
Record call : Type := mkcall {
  c_ef: external_function;
  c_args: list val;
  c_m: mem;
  c_t: trace;
  c_v: val;
  c_m': mem
}.

Definition CallSound (ge: Senv.t) (c: call) : Prop :=
  external_call c.(c_ef) ge c.(c_args) c.(c_m) c.(c_t) c.(c_v) c.(c_m').

(** [c] is the oracle's answer to its own question. *)
Definition answered (o: oracle) (c: call) : Prop :=
  o c.(c_ef) c.(c_args) c.(c_m) = Some (c.(c_t), c.(c_v), c.(c_m')).

(** Case analysis on a computation that returned [Some]. *)
Ltac inv_some :=
  repeat match goal with
  | H: match ?x with _ => _ end = Some _ |- _ =>
      let E := fresh "E" in destruct x eqn:E; try discriminate H
  | H: Some _ = Some _ |- _ => inv H
  | H: None = Some _ |- _ => discriminate H
  end.

(** ** Executable memory operations

  [Mem.load], [Mem.store], [Mem.free] and [Mem.drop_perm] decide their
  permission checks with [Mem.range_perm_dec], which is defined by
  well-founded recursion on an opaque accessibility proof, so they do not
  compute by [vm_compute].  The [_x] versions below decide the same checks
  by structural recursion on the byte count and build the same memory
  records (with CompCert's own proof obligations); each is proved equal to
  its [Mem] counterpart.  The interpreter and [init_mem_exec] use them. *)

Local Transparent Mem.load Mem.store Mem.free Mem.drop_perm.

Fixpoint perm_range_nat (m: mem) (b: block) (lo: Z) (n: nat)
    (k: perm_kind) (p: permission) : bool :=
  match n with
  | O => true
  | S n' => if Mem.perm_dec m b lo k p then perm_range_nat m b (lo + 1) n' k p else false
  end.

Lemma perm_range_nat_spec:
  forall m b k p n lo,
  perm_range_nat m b lo n k p = true <->
  (forall ofs, lo <= ofs < lo + Z.of_nat n -> Mem.perm m b ofs k p).
Proof.
  induction n as [|n IH]; intros lo; simpl.
  - split; intros; [lia | reflexivity].
  - destruct (Mem.perm_dec m b lo k p) as [P|P].
    + rewrite IH. split; intros H ofs R.
      * destruct (zeq ofs lo). subst; auto. apply H. lia.
      * apply H. lia.
    + split; intros H. discriminate. elim P. apply H. lia.
Qed.

Definition range_perm_bool (m: mem) (b: block) (lo hi: Z)
    (k: perm_kind) (p: permission) : bool :=
  perm_range_nat m b lo (Z.to_nat (hi - lo)) k p.

Lemma range_perm_bool_spec:
  forall m b lo hi k p,
  range_perm_bool m b lo hi k p = true <-> Mem.range_perm m b lo hi k p.
Proof.
  intros. unfold range_perm_bool, Mem.range_perm. rewrite perm_range_nat_spec.
  split; intros H ofs R; apply H;
  (destruct (zle lo hi);
   [rewrite Z2Nat.id in * by lia | rewrite Z_to_nat_neg in * by lia; simpl in *]; lia).
Qed.

Definition range_perm_dec_x (m: mem) (b: block) (lo hi: Z)
    (k: perm_kind) (p: permission) :
    {Mem.range_perm m b lo hi k p} + {~ Mem.range_perm m b lo hi k p} :=
  match range_perm_bool m b lo hi k p as x
        return range_perm_bool m b lo hi k p = x -> _ with
  | true => fun E => left (proj1 (range_perm_bool_spec m b lo hi k p) E)
  | false => fun E => right (fun R =>
      diff_false_true (eq_trans (eq_sym E) (proj2 (range_perm_bool_spec m b lo hi k p) R)))
  end eq_refl.

Definition valid_access_dec_x (m: mem) (chunk: memory_chunk) (b: block)
    (ofs: Z) (p: permission) :
    {Mem.valid_access m chunk b ofs p} + {~ Mem.valid_access m chunk b ofs p}.
Proof.
  destruct (range_perm_dec_x m b ofs (ofs + size_chunk chunk) Cur p).
  destruct (Zdivide_dec (align_chunk chunk) ofs).
  left; constructor; auto.
  right; intros [A B]; contradiction.
  right; intros [A B]; contradiction.
Defined.

Definition load_x (chunk: memory_chunk) (m: mem) (b: block) (ofs: Z) : option val :=
  if valid_access_dec_x m chunk b ofs Readable
  then Some (decode_val chunk (Mem.getN (size_chunk_nat chunk) ofs (PMap.get b m.(Mem.mem_contents))))
  else None.

Lemma load_x_eq: forall chunk m b ofs, load_x chunk m b ofs = Mem.load chunk m b ofs.
Proof.
  intros. unfold load_x, Mem.load.
  destruct (valid_access_dec_x m chunk b ofs Readable);
  destruct (Mem.valid_access_dec m chunk b ofs Readable); auto; contradiction.
Qed.

(** CompCert 3.18's [Mem.loadv] and [Mem.storev] also require the accessed
  bytes to end at or below [Ptrofs.modulus]; the executable versions check
  the same bound so that [loadv_x_eq] and [storev_x_eq] keep their
  statements. *)
Definition loadv_x (chunk: memory_chunk) (m: mem) (addr: val) : option val :=
  match addr with
  | Vptr b ofs =>
      if zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus
      then load_x chunk m b (Ptrofs.unsigned ofs)
      else None
  | _ => None
  end.

Lemma loadv_x_eq: forall chunk m a, loadv_x chunk m a = Mem.loadv chunk m a.
Proof.
  intros; destruct a; simpl; auto.
  destruct (zle _ _); auto using load_x_eq.
Qed.

Definition store_x (chunk: memory_chunk) (m: mem) (b: block) (ofs: Z) (v: val) : option mem :=
  match valid_access_dec_x m chunk b ofs Writable with
  | left _ =>
      Some (Mem.mkmem
        (PMap.set b (Mem.setN (encode_val chunk v) ofs (PMap.get b m.(Mem.mem_contents)))
                    m.(Mem.mem_contents))
        m.(Mem.mem_access)
        m.(Mem.nextblock)
        (Memory.Mem.store_obligation_1 m)
        (Memory.Mem.store_obligation_2 m)
        (Memory.Mem.store_obligation_3 chunk m b ofs v))
  | right _ => None
  end.

Lemma store_x_eq: forall chunk m b ofs v, store_x chunk m b ofs v = Mem.store chunk m b ofs v.
Proof.
  intros. unfold store_x, Mem.store.
  destruct (valid_access_dec_x m chunk b ofs Writable);
  destruct (Mem.valid_access_dec m chunk b ofs Writable); auto; contradiction.
Qed.

Definition storev_x (chunk: memory_chunk) (m: mem) (addr v: val) : option mem :=
  match addr with
  | Vptr b ofs =>
      if zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus
      then store_x chunk m b (Ptrofs.unsigned ofs) v
      else None
  | _ => None
  end.

Lemma storev_x_eq: forall chunk m a v, storev_x chunk m a v = Mem.storev chunk m a v.
Proof.
  intros; destruct a; simpl; auto.
  destruct (zle _ _); auto using store_x_eq.
Qed.

Definition free_x (m: mem) (b: block) (lo hi: Z) : option mem :=
  if range_perm_dec_x m b lo hi Cur Freeable
  then Some (Mem.unchecked_free m b lo hi)
  else None.

Lemma free_x_eq: forall m b lo hi, free_x m b lo hi = Mem.free m b lo hi.
Proof.
  intros. unfold free_x, Mem.free.
  destruct (range_perm_dec_x m b lo hi Cur Freeable);
  destruct (Mem.range_perm_dec m b lo hi Cur Freeable); auto; contradiction.
Qed.

Fixpoint free_list_x (m: mem) (l: list (block * Z * Z)) {struct l} : option mem :=
  match l with
  | nil => Some m
  | (b, lo, hi) :: l' =>
      match free_x m b lo hi with
      | None => None
      | Some m' => free_list_x m' l'
      end
  end.

Lemma free_list_x_eq: forall l m, free_list_x m l = Mem.free_list m l.
Proof.
  induction l as [|[[b lo] hi] l IH]; intros; simpl; auto.
  rewrite free_x_eq. destruct (Mem.free m b lo hi); auto.
Qed.

Definition drop_perm_x (m: mem) (b: block) (lo hi: Z) (p: permission) : option mem :=
  match range_perm_dec_x m b lo hi Cur Freeable with
  | left R =>
      Some (Mem.mkmem
        m.(Mem.mem_contents)
        (PMap.set b
           (fun ofs k => if zle lo ofs && zlt ofs hi then Some p else PMap.get b m.(Mem.mem_access) ofs k)
           m.(Mem.mem_access))
        m.(Mem.nextblock)
        (Memory.Mem.drop_perm_obligation_1 m b lo hi p)
        (Memory.Mem.drop_perm_obligation_2 m b lo hi p R)
        (Memory.Mem.drop_perm_obligation_3 m))
  | right _ => None
  end.

Lemma drop_perm_x_eq: forall m b lo hi p, drop_perm_x m b lo hi p = Mem.drop_perm m b lo hi p.
Proof.
  intros. unfold drop_perm_x, Mem.drop_perm.
  destruct (range_perm_dec_x m b lo hi Cur Freeable) as [R|R];
  destruct (Mem.range_perm_dec m b lo hi Cur Freeable) as [R'|R']; auto; try contradiction.
  rewrite (proof_irr R R'). reflexivity.
Qed.

Definition store_init_data_x (F V: Type) (ge: Genv.t F V) (m: mem) (b: block) (p: Z)
    (id: init_data) : option mem :=
  match id with
  | Init_int8 n => store_x Mint8unsigned m b p (Vint n)
  | Init_int16 n => store_x Mint16unsigned m b p (Vint n)
  | Init_int32 n => store_x Mint32 m b p (Vint n)
  | Init_int64 n => store_x Mint64 m b p (Vlong n)
  | Init_float32 n => store_x Mfloat32 m b p (Vsingle n)
  | Init_float64 n => store_x Mfloat64 m b p (Vfloat n)
  | Init_addrof symb ofs =>
      match Genv.find_symbol ge symb with
      | None => None
      | Some b' => store_x Mptr m b p (Vptr b' ofs)
      end
  | Init_space n => Some m
  end.

Lemma store_init_data_x_eq: forall F V ge m b p id,
  @store_init_data_x F V ge m b p id = Genv.store_init_data ge m b p id.
Proof.
  intros. destruct id; simpl; rewrite ?store_x_eq; auto.
  destruct (Genv.find_symbol ge i); auto using store_x_eq.
Qed.

Fixpoint store_init_data_list_x (F V: Type) (ge: Genv.t F V) (m: mem) (b: block) (p: Z)
    (idl: list init_data) {struct idl} : option mem :=
  match idl with
  | nil => Some m
  | id :: idl' =>
      match store_init_data_x F V ge m b p id with
      | None => None
      | Some m' => store_init_data_list_x F V ge m' b (p + init_data_size id) idl'
      end
  end.

Lemma store_init_data_list_x_eq: forall F V ge idl m b p,
  @store_init_data_list_x F V ge m b p idl = Genv.store_init_data_list ge m b p idl.
Proof.
  induction idl as [|id idl IH]; intros; simpl; auto.
  rewrite store_init_data_x_eq. destruct (Genv.store_init_data ge m b p id); auto.
Qed.

Local Opaque Mem.load Mem.store Mem.free Mem.drop_perm.
Local Opaque load_x store_x free_x drop_perm_x.

Section EXEC.

Variable ge: genv.

(** ** Loads and stores *)

(** ** Bitfield loads and stores ([Cop.load_bitfield], [Cop.store_bitfield]) *)

Definition bitfield_ok (ty: type) (sz: intsize) (sg: signedness) (pos width: Z) : bool :=
  match ty with
  | Tint sz1 sg1 _ =>
      proj_sumbool (intsize_eq sz1 sz)
      && proj_sumbool (zle 0 pos) && proj_sumbool (zlt 0 width)
      && proj_sumbool (zle width (bitsize_intsize sz))
      && proj_sumbool (zle (pos + width) (bitsize_carrier sz))
      && proj_sumbool (signedness_eq sg1 (if zlt width (bitsize_intsize sz) then Signed else sg))
  | _ => false
  end.

Lemma bitfield_ok_sound:
  forall ty sz sg pos width,
  bitfield_ok ty sz sg pos width = true ->
  exists attr, ty = Tint sz (if zlt width (bitsize_intsize sz) then Signed else sg) attr
  /\ 0 <= pos /\ (0 < width <= bitsize_intsize sz) /\ pos + width <= bitsize_carrier sz.
Proof.
  unfold bitfield_ok; intros ty sz sg pos width H. destruct ty; try discriminate.
  repeat rewrite andb_true_iff in H. destruct H as [[[[[A B] C] D] E] F].
  destruct (intsize_eq i sz); try discriminate. destruct (zle 0 pos); try discriminate.
  destruct (zlt 0 width); try discriminate.
  destruct (zle width (bitsize_intsize sz)); try discriminate.
  destruct (zle (pos + width) (bitsize_carrier sz)); try discriminate.
  destruct (signedness_eq s (if zlt width (bitsize_intsize sz) then Signed else sg));
    try discriminate.
  subst. exists a. repeat split; lia.
Qed.

Definition load_bitfield_exec (ty: type) (sz: intsize) (sg: signedness) (pos width: Z)
    (m: mem) (addr: val) : option val :=
  if bitfield_ok ty sz sg pos width then
    match loadv_x (chunk_for_carrier sz) m addr with
    | Some (Vint c) => Some (Vint (bitfield_extract sz sg pos width c))
    | _ => None
    end
  else None.

Lemma load_bitfield_exec_sound:
  forall ty sz sg pos width m addr v,
  load_bitfield_exec ty sz sg pos width m addr = Some v ->
  load_bitfield ty sz sg pos width m addr v.
Proof.
  unfold load_bitfield_exec; intros ty sz sg pos width m addr v H.
  destruct (bitfield_ok ty sz sg pos width) eqn:OK; try discriminate.
  apply bitfield_ok_sound in OK. destruct OK as (attr & T & A & B & C). subst ty.
  destruct (loadv_x (chunk_for_carrier sz) m addr) as [[]|] eqn:L; try discriminate.
  inv H. rewrite loadv_x_eq in L. econstructor; eauto.
Qed.

Definition store_bitfield_exec (ty: type) (sz: intsize) (sg: signedness) (pos width: Z)
    (m: mem) (addr: val) (v: val) : option mem :=
  if bitfield_ok ty sz sg pos width then
    match v, loadv_x (chunk_for_carrier sz) m addr with
    | Vint n, Some (Vint c) =>
        storev_x (chunk_for_carrier sz) m addr
          (Vint (Int.bitfield_insert (first_bit sz pos width) width c n))
    | _, _ => None
    end
  else None.

Lemma store_bitfield_exec_sound:
  forall ty sz sg pos width m addr v m',
  store_bitfield_exec ty sz sg pos width m addr v = Some m' ->
  exists v', store_bitfield ty sz sg pos width m addr v m' v'.
Proof.
  unfold store_bitfield_exec; intros ty sz sg pos width m addr v m' H.
  destruct (bitfield_ok ty sz sg pos width) eqn:OK; try discriminate.
  apply bitfield_ok_sound in OK. destruct OK as (attr & T & A & B & C). subst ty.
  destruct v; try discriminate.
  destruct (loadv_x (chunk_for_carrier sz) m addr) as [[]|] eqn:L; try discriminate.
  rewrite loadv_x_eq in L. rewrite storev_x_eq in H.
  eexists. econstructor; eauto.
Qed.


(** [deref_loc] for full and bitfield designations (no [By_nothing]). *)
Definition deref_loc_exec (ty: type) (m: mem) (b: block) (ofs: ptrofs)
    (bf: bitfield) : option val :=
  match bf with
  | Full =>
      match access_mode ty with
      | By_value chunk => loadv_x chunk m (Vptr b ofs)
      | By_reference => Some (Vptr b ofs)
      | By_copy => Some (Vptr b ofs)
      | By_nothing => None
      end
  | Bits sz sg pos width => load_bitfield_exec ty sz sg pos width m (Vptr b ofs)
  end.

Lemma deref_loc_exec_sound:
  forall ty m b ofs bf v,
  deref_loc_exec ty m b ofs bf = Some v -> deref_loc ty m b ofs bf v.
Proof.
  unfold deref_loc_exec; intros ty m b ofs bf v H.
  destruct bf as [|sz sg pos width];
    [| apply deref_loc_bitfield; apply load_bitfield_exec_sound; exact H].
  destruct (access_mode ty) eqn:A; try discriminate.
  - rewrite loadv_x_eq in H. eapply deref_loc_value; eauto.
  - inv H. apply deref_loc_reference; auto.
  - inv H. apply deref_loc_copy; auto.
Qed.

(** [assign_loc] for by-value stores to full designations and for bitfields. *)
Definition assign_loc_exec (ty: type) (m: mem) (b: block) (ofs: ptrofs)
    (bf: bitfield) (v: val) : option mem :=
  match bf with
  | Full =>
      match access_mode ty with
      | By_value chunk => storev_x chunk m (Vptr b ofs) v
      | _ => None
      end
  | Bits sz sg pos width => store_bitfield_exec ty sz sg pos width m (Vptr b ofs) v
  end.

Lemma assign_loc_exec_sound:
  forall ty m b ofs bf v m',
  assign_loc_exec ty m b ofs bf v = Some m' -> assign_loc ge ty m b ofs bf v m'.
Proof.
  unfold assign_loc_exec; intros ty m b ofs bf v m' H.
  destruct bf as [|sz sg pos width];
    [| destruct (store_bitfield_exec_sound _ _ _ _ _ _ _ _ _ H) as [v' S];
       eapply assign_loc_bitfield; eauto].
  destruct (access_mode ty) eqn:A; try discriminate.
  rewrite storev_x_eq in H. eapply assign_loc_value; eauto.
Qed.

(** ** Expressions *)

Section EXPR.

Variable e: env.
Variable le: temp_env.
Variable m: mem.

Definition lvalue_var (id: ident) (ty: type) : option (block * ptrofs * bitfield) :=
  match e!id with
  | Some (l, ty') => if type_eq ty ty' then Some (l, Ptrofs.zero, Full) else None
  | None =>
      match Genv.find_symbol ge id with
      | Some l => Some (l, Ptrofs.zero, Full)
      | None => None
      end
  end.

Definition lvalue_deref (v: val) : option (block * ptrofs * bitfield) :=
  match v with
  | Vptr l ofs => Some (l, ofs, Full)
  | _ => None
  end.

Definition lvalue_field (v: val) (ty: type) (i: ident)
    : option (block * ptrofs * bitfield) :=
  match v with
  | Vptr l ofs =>
      match ty with
      | Tstruct id att =>
          match ge.(genv_cenv)!id with
          | Some co =>
              match field_offset ge i (co_members co) with
              | OK (delta, bf) => Some (l, Ptrofs.add ofs (Ptrofs.repr delta), bf)
              | Error _ => None
              end
          | None => None
          end
      | Tunion id att =>
          match ge.(genv_cenv)!id with
          | Some co =>
              match union_field_offset ge i (co_members co) with
              | OK (delta, bf) => Some (l, Ptrofs.add ofs (Ptrofs.repr delta), bf)
              | Error _ => None
              end
          | None => None
          end
      | _ => None
      end
  | _ => None
  end.

Definition deref_at (ty: type) (loc: option (block * ptrofs * bitfield)) : option val :=
  match loc with
  | Some (b, ofs, bf) => deref_loc_exec ty m b ofs bf
  | None => None
  end.

Fixpoint eval_expr_exec (a: expr) : option val :=
  match a with
  | Econst_int i _ => Some (Vint i)
  | Econst_float f _ => Some (Vfloat f)
  | Econst_single f _ => Some (Vsingle f)
  | Econst_long i _ => Some (Vlong i)
  | Etempvar id _ => le!id
  | Eaddrof a1 _ =>
      match eval_lvalue_exec a1 with
      | Some (b, ofs, Full) => Some (Vptr b ofs)
      | _ => None
      end
  | Eunop op a1 _ =>
      match eval_expr_exec a1 with
      | Some v1 => sem_unary_operation op v1 (typeof a1) m
      | None => None
      end
  | Ebinop op a1 a2 _ =>
      match eval_expr_exec a1, eval_expr_exec a2 with
      | Some v1, Some v2 => sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m
      | _, _ => None
      end
  | Ecast a1 ty =>
      match eval_expr_exec a1 with
      | Some v1 => sem_cast v1 (typeof a1) ty m
      | None => None
      end
  | Esizeof ty1 _ => Some (Vptrofs (Ptrofs.repr (sizeof ge ty1)))
  | Ealignof ty1 _ => Some (Vptrofs (Ptrofs.repr (alignof ge ty1)))
  | Evar id ty => deref_at ty (lvalue_var id ty)
  | Ederef a1 ty =>
      match eval_expr_exec a1 with
      | Some v1 => deref_at ty (lvalue_deref v1)
      | None => None
      end
  | Efield a1 i ty =>
      match eval_expr_exec a1 with
      | Some v1 => deref_at ty (lvalue_field v1 (typeof a1) i)
      | None => None
      end
  end

with eval_lvalue_exec (a: expr) : option (block * ptrofs * bitfield) :=
  match a with
  | Evar id ty => lvalue_var id ty
  | Ederef a1 ty =>
      match eval_expr_exec a1 with
      | Some v1 => lvalue_deref v1
      | None => None
      end
  | Efield a1 i ty =>
      match eval_expr_exec a1 with
      | Some v1 => lvalue_field v1 (typeof a1) i
      | None => None
      end
  | _ => None
  end.

Fixpoint eval_exprlist_exec (al: list expr) (tyl: list type) : option (list val) :=
  match al, tyl with
  | nil, nil => Some nil
  | a :: bl, ty :: tyl' =>
      match eval_expr_exec a with
      | Some v1 =>
          match sem_cast v1 (typeof a) ty m with
          | Some v2 =>
              match eval_exprlist_exec bl tyl' with
              | Some vl => Some (v2 :: vl)
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | _, _ => None
  end.

Lemma lvalue_var_sound:
  forall id ty b ofs bf,
  lvalue_var id ty = Some (b, ofs, bf) ->
  eval_lvalue ge e le m (Evar id ty) b ofs bf.
Proof.
  unfold lvalue_var; intros id ty b ofs bf H.
  destruct (e!id) as [[l ty']|] eqn:E.
  - destruct (type_eq ty ty'); inv H. apply eval_Evar_local; auto.
  - destruct (Genv.find_symbol ge id) eqn:S; inv H.
    apply eval_Evar_global; auto.
Qed.

Lemma lvalue_deref_sound:
  forall a ty v1 b ofs bf,
  eval_expr ge e le m a v1 ->
  lvalue_deref v1 = Some (b, ofs, bf) ->
  eval_lvalue ge e le m (Ederef a ty) b ofs bf.
Proof.
  unfold lvalue_deref; intros a ty v1 b ofs bf EV H.
  destruct v1; inv H. apply eval_Ederef; auto.
Qed.

Lemma lvalue_field_sound:
  forall a i ty v1 b ofs bf,
  eval_expr ge e le m a v1 ->
  lvalue_field v1 (typeof a) i = Some (b, ofs, bf) ->
  eval_lvalue ge e le m (Efield a i ty) b ofs bf.
Proof.
  unfold lvalue_field; intros a i ty v1 b ofs bf EV H.
  destruct v1; try discriminate.
  destruct (typeof a) eqn:T; try discriminate;
  match type of H with
  | match ?x with _ => _ end = _ => destruct x as [co|] eqn:C; try discriminate
  end;
  match type of H with
  | match ?x with _ => _ end = _ => destruct x as [[delta bf']|] eqn:F; inv H
  end.
  - eapply eval_Efield_struct; eauto.
  - eapply eval_Efield_union; eauto.
Qed.

Lemma deref_at_sound:
  forall a loc v,
  (forall b ofs bf, loc = Some (b, ofs, bf) -> eval_lvalue ge e le m a b ofs bf) ->
  deref_at (typeof a) loc = Some v ->
  eval_expr ge e le m a v.
Proof.
  unfold deref_at; intros a loc v LV H.
  destruct loc as [[[b ofs] bf]|]; try discriminate.
  eapply eval_Elvalue; eauto. apply deref_loc_exec_sound; auto.
Qed.

Lemma eval_exec_sound:
  forall a,
  (forall v, eval_expr_exec a = Some v -> eval_expr ge e le m a v) /\
  (forall b ofs bf, eval_lvalue_exec a = Some (b, ofs, bf) ->
     eval_lvalue ge e le m a b ofs bf).
Proof.
  induction a; simpl; split; intros; try discriminate.
  - inv H. constructor.
  - inv H. constructor.
  - inv H. constructor.
  - inv H. constructor.
  - (* Evar, rvalue *)
    apply (deref_at_sound (Evar i t) (lvalue_var i t)); auto.
    intros. subst. apply lvalue_var_sound; auto.
  - apply lvalue_var_sound; auto.
  - constructor; auto.
  - (* Ederef, rvalue *)
    destruct (eval_expr_exec a) as [v1|] eqn:E1; try discriminate.
    apply (deref_at_sound (Ederef a t) (lvalue_deref v1)); auto.
    intros. eapply lvalue_deref_sound; eauto. apply (proj1 IHa); auto.
  - destruct (eval_expr_exec a) as [v1|] eqn:E1; try discriminate.
    eapply lvalue_deref_sound; eauto. apply (proj1 IHa); auto.
  - (* Eaddrof *)
    destruct (eval_lvalue_exec a) as [[[b ofs] bf]|] eqn:E1; try discriminate.
    destruct bf; inv H. apply eval_Eaddrof. apply (proj2 IHa); auto.
  - destruct (eval_expr_exec a) as [v1|] eqn:E1; try discriminate.
    eapply eval_Eunop; eauto. apply (proj1 IHa); auto.
  - destruct (eval_expr_exec a1) as [v1|] eqn:E1; try discriminate.
    destruct (eval_expr_exec a2) as [v2|] eqn:E2; try discriminate.
    eapply eval_Ebinop; eauto. apply (proj1 IHa1); auto. apply (proj1 IHa2); auto.
  - destruct (eval_expr_exec a) as [v1|] eqn:E1; try discriminate.
    eapply eval_Ecast; eauto. apply (proj1 IHa); auto.
  - (* Efield, rvalue *)
    destruct (eval_expr_exec a) as [v1|] eqn:E1; try discriminate.
    apply (deref_at_sound (Efield a i t) (lvalue_field v1 (typeof a) i)); auto.
    intros. eapply lvalue_field_sound; eauto. apply (proj1 IHa); auto.
  - destruct (eval_expr_exec a) as [v1|] eqn:E1; try discriminate.
    eapply lvalue_field_sound; eauto. apply (proj1 IHa); auto.
  - inv H. constructor.
  - inv H. constructor.
Qed.

Theorem eval_expr_exec_sound:
  forall a v, eval_expr_exec a = Some v -> eval_expr ge e le m a v.
Proof. intros. apply (proj1 (eval_exec_sound a)); auto. Qed.

Theorem eval_lvalue_exec_sound:
  forall a b ofs bf, eval_lvalue_exec a = Some (b, ofs, bf) ->
  eval_lvalue ge e le m a b ofs bf.
Proof. intros. apply (proj2 (eval_exec_sound a)); auto. Qed.

Theorem eval_exprlist_exec_sound:
  forall al tyl vl, eval_exprlist_exec al tyl = Some vl ->
  eval_exprlist ge e le m al tyl vl.
Proof.
  induction al as [|a bl IH]; destruct tyl as [|ty tyl]; simpl; intros vl H;
    try discriminate.
  - inv H. constructor.
  - destruct (eval_expr_exec a) as [v1|] eqn:E1; try discriminate.
    destruct (sem_cast v1 (typeof a) ty m) as [v2|] eqn:C; try discriminate.
    destruct (eval_exprlist_exec bl tyl) as [vl'|] eqn:E2; inv H.
    econstructor; eauto. apply eval_expr_exec_sound; auto.
Qed.

End EXPR.

(** ** Function entry ([function_entry1]) *)

Fixpoint alloc_variables_exec (e: env) (m: mem) (vars: list (ident * type)) : env * mem :=
  match vars with
  | nil => (e, m)
  | (id, ty) :: vars' =>
      let (m1, b1) := Mem.alloc m 0 (sizeof ge ty) in
      alloc_variables_exec (PTree.set id (b1, ty) e) m1 vars'
  end.

Lemma alloc_variables_exec_sound:
  forall vars e m e' m',
  alloc_variables_exec e m vars = (e', m') -> alloc_variables ge e m vars e' m'.
Proof.
  induction vars as [|[id ty] vars IH]; simpl; intros e m e' m' H.
  - inv H. constructor.
  - destruct (Mem.alloc m 0 (sizeof ge ty)) as [m1 b1] eqn:A.
    econstructor; eauto.
Qed.

Fixpoint bind_parameters_exec (e: env) (m: mem) (params: list (ident * type))
    (args: list val) : option mem :=
  match params, args with
  | nil, nil => Some m
  | (id, ty) :: params', v1 :: vl =>
      match e!id with
      | Some (b, ty') =>
          if type_eq ty ty' then
            match assign_loc_exec ty m b Ptrofs.zero Full v1 with
            | Some m1 => bind_parameters_exec e m1 params' vl
            | None => None
            end
          else None
      | None => None
      end
  | _, _ => None
  end.

Lemma bind_parameters_exec_sound:
  forall e params args m m',
  bind_parameters_exec e m params args = Some m' -> bind_parameters ge e m params args m'.
Proof.
  induction params as [|[id ty] params IH]; destruct args as [|v1 vl];
    cbn [bind_parameters_exec]; intros m m' H; try discriminate.
  - inv H. constructor.
  - inv_some. subst. eapply bind_parameters_cons.
    + eassumption.
    + apply assign_loc_exec_sound; eassumption.
    + apply IH; assumption.
Qed.

Definition function_entry1_exec (f: function) (vargs: list val) (m: mem)
    : option (env * temp_env * mem) :=
  if list_norepet_dec ident_eq (var_names f.(fn_params) ++ var_names f.(fn_vars)) then
    let (e, m1) := alloc_variables_exec empty_env m (f.(fn_params) ++ f.(fn_vars)) in
    match bind_parameters_exec e m1 f.(fn_params) vargs with
    | Some m' => Some (e, create_undef_temps f.(fn_temps), m')
    | None => None
    end
  else None.

Lemma function_entry1_exec_sound:
  forall f vargs m e le m',
  function_entry1_exec f vargs m = Some (e, le, m') -> function_entry1 ge f vargs m e le m'.
Proof.
  unfold function_entry1_exec; intros f vargs m e le m' H. inv_some.
  econstructor; eauto.
  - apply alloc_variables_exec_sound; eauto.
  - apply bind_parameters_exec_sound; auto.
Qed.

(** ** Transitions ([Clight.step1]) *)

Variable o: oracle.

(** Free the local blocks of [e] and return [v] to [k]. *)
Definition return_exec (v: val) (k: cont) (e: env) (m: mem) : option (trace * state) :=
  match free_list_x m (blocks_of_env ge e) with
  | Some m' => Some (E0, Returnstate v k m')
  | None => None
  end.

Definition step1_exec (s: state) : option (trace * state) :=
  match s with
  | State f st k e le m =>
      match st with
      | Sskip =>
          match k with
          | Kseq s2 k' => Some (E0, State f s2 k' e le m)
          | Kloop1 s1 s2 k' => Some (E0, State f s2 (Kloop2 s1 s2 k') e le m)
          | Kloop2 s1 s2 k' => Some (E0, State f (Sloop s1 s2) k' e le m)
          | Kswitch k' => Some (E0, State f Sskip k' e le m)
          | Kstop => return_exec Vundef k e m
          | Kcall _ _ _ _ _ => return_exec Vundef k e m
          end
      | Sassign a1 a2 =>
          match eval_lvalue_exec e le m a1, eval_expr_exec e le m a2 with
          | Some (loc, ofs, bf), Some v2 =>
              match sem_cast v2 (typeof a2) (typeof a1) m with
              | Some v =>
                  match assign_loc_exec (typeof a1) m loc ofs bf v with
                  | Some m' => Some (E0, State f Sskip k e le m')
                  | None => None
                  end
              | None => None
              end
          | _, _ => None
          end
      | Sset id a =>
          match eval_expr_exec e le m a with
          | Some v => Some (E0, State f Sskip k e (PTree.set id v le) m)
          | None => None
          end
      | Scall optid a al =>
          match classify_fun (typeof a) with
          | fun_case_f tyargs tyres cconv =>
              match eval_expr_exec e le m a, eval_exprlist_exec e le m al tyargs with
              | Some vf, Some vargs =>
                  match Genv.find_funct ge vf with
                  | Some fd =>
                      if type_eq (type_of_fundef fd) (Tfunction tyargs tyres cconv)
                      then Some (E0, Callstate fd vargs (Kcall optid f e le k) m)
                      else None
                  | None => None
                  end
              | _, _ => None
              end
          | fun_default => None
          end
      | Sbuiltin optid ef tyargs al =>
          match eval_exprlist_exec e le m al tyargs with
          | Some vargs =>
              match o ef vargs m with
              | Some (t, vres, m') =>
                  Some (t, State f Sskip k e (set_opttemp optid vres le) m')
              | None => None
              end
          | None => None
          end
      | Ssequence s1 s2 => Some (E0, State f s1 (Kseq s2 k) e le m)
      | Sifthenelse a s1 s2 =>
          match eval_expr_exec e le m a with
          | Some v1 =>
              match bool_val v1 (typeof a) m with
              | Some b => Some (E0, State f (if b then s1 else s2) k e le m)
              | None => None
              end
          | None => None
          end
      | Sloop s1 s2 => Some (E0, State f s1 (Kloop1 s1 s2 k) e le m)
      | Sbreak =>
          match k with
          | Kseq _ k' => Some (E0, State f Sbreak k' e le m)
          | Kloop1 _ _ k' => Some (E0, State f Sskip k' e le m)
          | Kloop2 _ _ k' => Some (E0, State f Sskip k' e le m)
          | Kswitch k' => Some (E0, State f Sskip k' e le m)
          | _ => None
          end
      | Scontinue =>
          match k with
          | Kseq _ k' => Some (E0, State f Scontinue k' e le m)
          | Kloop1 s1 s2 k' => Some (E0, State f s2 (Kloop2 s1 s2 k') e le m)
          | Kswitch k' => Some (E0, State f Scontinue k' e le m)
          | _ => None
          end
      | Sreturn None => return_exec Vundef (call_cont k) e m
      | Sreturn (Some a) =>
          match eval_expr_exec e le m a with
          | Some v =>
              match sem_cast v (typeof a) f.(fn_return) m with
              | Some v' => return_exec v' (call_cont k) e m
              | None => None
              end
          | None => None
          end
      | Sswitch a sl =>
          match eval_expr_exec e le m a with
          | Some v =>
              match sem_switch_arg v (typeof a) with
              | Some n =>
                  Some (E0, State f (seq_of_labeled_statement (select_switch n sl))
                                  (Kswitch k) e le m)
              | None => None
              end
          | None => None
          end
      | Slabel lbl s1 => Some (E0, State f s1 k e le m)
      | Sgoto lbl =>
          match find_label lbl f.(fn_body) (call_cont k) with
          | Some (s', k') => Some (E0, State f s' k' e le m)
          | None => None
          end
      end
  | Callstate (Internal f) vargs k m =>
      match function_entry1_exec f vargs m with
      | Some (e, le, m1) => Some (E0, State f f.(fn_body) k e le m1)
      | None => None
      end
  | Callstate (External ef targs tres cconv) vargs k m =>
      match o ef vargs m with
      | Some (t, vres, m') => Some (t, Returnstate vres k m')
      | None => None
      end
  | Returnstate v (Kcall optid f e le k) m =>
      Some (E0, State f Sskip k e (set_opttemp optid v le) m)
  | Returnstate _ _ _ => None
  end.

(** The external call that [step1_exec] makes at [s], if any. *)
Definition answer (ef: external_function) (args: list val) (m: mem) : option call :=
  match o ef args m with
  | Some (t, v, m') => Some (mkcall ef args m t v m')
  | None => None
  end.

Definition step1_call (s: state) : option call :=
  match s with
  | State f (Sbuiltin optid ef tyargs al) k e le m =>
      match eval_exprlist_exec e le m al tyargs with
      | Some vargs => answer ef vargs m
      | None => None
      end
  | Callstate (External ef targs tres cconv) vargs k m => answer ef vargs m
  | _ => None
  end.

Lemma step1_call_answered:
  forall s c, step1_call s = Some c -> answered o c.
Proof.
  intros s c H. unfold step1_call, answer in H.
  destruct s as [f st k e le m | fd vargs k m | v k m]; try discriminate.
  - destruct st; try discriminate. inv_some. unfold answered; cbn. assumption.
  - destruct fd; try discriminate. inv_some. unfold answered; cbn. assumption.
Qed.

Lemma return_exec_free:
  forall v k e m t s,
  return_exec v k e m = Some (t, s) ->
  exists m', Mem.free_list m (blocks_of_env ge e) = Some m' /\
             t = E0 /\ s = Returnstate v k m'.
Proof.
  unfold return_exec; intros. rewrite free_list_x_eq in H. inv_some. eauto.
Qed.

Create HintDb clightexec.

Local Hint Resolve eval_expr_exec_sound eval_lvalue_exec_sound eval_exprlist_exec_sound
  assign_loc_exec_sound function_entry1_exec_sound : clightexec.

(** Soundness of one step, assuming only that the external call made at
  this step (if any) is a member of [external_call]. *)
Theorem step1_exec_sound_at:
  forall s t s', step1_exec s = Some (t, s') ->
  (forall c, step1_call s = Some c -> CallSound ge c) ->
  step1 ge s t s'.
Proof.
  intros s t s' H HC. unfold step1_exec in H.
  destruct s as [f st k e le m | fd vargs k m | v k m].
  - destruct st; try (destruct k); inv_some;
    try (match goal with
         | H: return_exec _ _ _ _ = Some _ |- _ =>
             destruct (return_exec_free _ _ _ _ _ _ H) as (m' & FREE & -> & ->)
         end);
    try (match goal with
         | Ho: o ?ef ?args ?m = Some (?t, ?v, ?m') |- _ =>
             assert (external_call ef ge args m t v m') by
               (apply (HC (mkcall ef args m t v m')); cbn [step1_call]; unfold answer;
                repeat match goal with Hx: _ = Some _ |- _ => rewrite Hx end; reflexivity)
         end);
    try solve [econstructor; eauto with clightexec
              | eapply step_skip_call; [exact I | eauto]].
  - destruct fd; inv_some.
    + econstructor; eauto with clightexec.
    + match goal with
      | Ho: o ?ef ?args ?m = Some (?t, ?v, ?m') |- _ =>
          assert (external_call ef ge args m t v m') by
            (apply (HC (mkcall ef args m t v m')); cbn [step1_call]; unfold answer;
             rewrite Ho; reflexivity)
      end.
      econstructor; eauto.
  - destruct k; inv_some. econstructor.
Qed.

Hypothesis o_sound: OracleSound ge o.

Lemma step1_call_sound:
  forall s c, step1_call s = Some c -> CallSound ge c.
Proof.
  intros s c H. unfold step1_call, answer in H.
  destruct s as [f st k e le m | fd vargs k m | v k m]; try discriminate.
  - destruct st; try discriminate. inv_some. apply o_sound; auto.
  - destruct fd; try discriminate. inv_some. apply o_sound; auto.
Qed.

Theorem step1_exec_sound:
  forall s t s', step1_exec s = Some (t, s') -> step1 ge s t s'.
Proof.
  intros. apply step1_exec_sound_at; auto. apply step1_call_sound.
Qed.

(** ** Runs with fuel *)

(** [run fuel s] takes at most [fuel] accepted steps from [s] and stops at
  the first state where [step1_exec] returns [None] (final states, stuck
  states and unsupported cases alike). *)
Fixpoint run (fuel: nat) (s: state) : trace * state :=
  match fuel with
  | O => (E0, s)
  | S n =>
      match step1_exec s with
      | Some (t1, s1) => let (t2, s2) := run n s1 in (t1 ** t2, s2)
      | None => (E0, s)
      end
  end.

Theorem run_sound:
  forall fuel s t s', run fuel s = (t, s') -> star step1 ge s t s'.
Proof.
  induction fuel as [|fuel IH]; simpl; intros s t s' H.
  - inv H. apply star_refl.
  - destruct (step1_exec s) as [[t1 s1]|] eqn:E.
    + destruct (run fuel s1) as [t2 s2] eqn:R. inv H.
      eapply star_step; eauto. apply step1_exec_sound; auto.
    + inv H. apply star_refl.
Qed.

(** [run_rec] is [run] that also returns the external calls of the run,
  in order. *)
Fixpoint run_rec (fuel: nat) (s: state) : trace * state * list call :=
  match fuel with
  | O => (E0, s, nil)
  | S n =>
      match step1_exec s with
      | Some (t1, s1) =>
          let '(t2, s2, cs) := run_rec n s1 in
          (t1 ** t2, s2, match step1_call s with Some c => c :: cs | None => cs end)
      | None => (E0, s, nil)
      end
  end.

(** Soundness of a recorded run, assuming only that each recorded call is
  a member of [external_call]; no assumption on the oracle. *)
Theorem run_rec_sound:
  forall fuel s t s' calls, run_rec fuel s = (t, s', calls) ->
  Forall (CallSound ge) calls -> star step1 ge s t s'.
Proof.
  induction fuel as [|fuel IH]; simpl; intros s t s' calls H F.
  - inv H. apply star_refl.
  - destruct (step1_exec s) as [[t1 s1]|] eqn:E.
    + destruct (run_rec fuel s1) as [[t2 s2] cs] eqn:R. inv H.
      revert F. destruct (step1_call s) as [c|] eqn:C; intros F.
      * inv F. eapply star_step.
        -- apply step1_exec_sound_at; [exact E|]. intros c' C'.
           rewrite C in C'. inv C'. assumption.
        -- eapply IH; eauto.
        -- reflexivity.
      * eapply star_step.
        -- apply step1_exec_sound_at; [exact E|]. intros c' C'.
           rewrite C in C'. discriminate.
        -- eapply IH; eauto.
        -- reflexivity.
    + inv H. apply star_refl.
Qed.

(** Every recorded call is an oracle answer. *)
Lemma run_rec_answered:
  forall fuel s t s' calls, run_rec fuel s = (t, s', calls) ->
  Forall (answered o) calls.
Proof.
  induction fuel as [|fuel IH]; simpl; intros s t s' calls H.
  - inv H. constructor.
  - destruct (step1_exec s) as [[t1 s1]|] eqn:E.
    + destruct (run_rec fuel s1) as [[t2 s2] cs] eqn:R. inv H.
      destruct (step1_call s) as [c|] eqn:C.
      * constructor; [eapply step1_call_answered; eauto | eapply IH; eauto].
      * eapply IH; eauto.
    + inv H. constructor.
Qed.

End EXEC.

(** ** Executable initial memory

  [Genv.init_mem] does not compute by [vm_compute]: [store_zeros] is
  defined by well-founded recursion on an opaque accessibility proof.
  [init_mem_exec] is the same function with [store_zeros] replaced by a
  structural recursion on the byte count, and [init_mem_exec_eq] proves the
  two equal for every program. *)

Fixpoint store_zeros_nat (m: mem) (b: block) (p: Z) (k: nat) : option mem :=
  match k with
  | O => Some m
  | S k' =>
      match store_x Mint8unsigned m b p Vzero with
      | Some m' => store_zeros_nat m' b (p + 1) k'
      | None => None
      end
  end.

Lemma store_zeros_nat_eq:
  forall k m b p, store_zeros_nat m b p k = store_zeros m b p (Z.of_nat k).
Proof.
  induction k as [|k IH]; intros m b p; rewrite store_zeros_equation.
  - destruct (zle (Z.of_nat 0) 0) as [H|H]; [reflexivity|lia].
  - cbn [store_zeros_nat].
    destruct (zle (Z.of_nat (S k)) 0) as [H|H]; [lia|].
    rewrite store_x_eq. destruct (Mem.store Mint8unsigned m b p Vzero) as [m'|]; [|reflexivity].
    rewrite IH. f_equal. lia.
Qed.

Lemma store_zeros_to_nat:
  forall m b p n, store_zeros m b p n = store_zeros_nat m b p (Z.to_nat n).
Proof.
  intros m b p n. destruct (zle n 0) as [H|H].
  - rewrite store_zeros_equation. destruct (zle n 0); [|lia].
    replace (Z.to_nat n) with O by lia. reflexivity.
  - rewrite store_zeros_nat_eq. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Section INITMEM.

Context {F V: Type}.
Variable ge: Genv.t F V.

Definition alloc_global_exec (m: mem) (idg: ident * globdef F V) : option mem :=
  match idg with
  | (id, Gfun f) =>
      let (m1, b) := Mem.alloc m 0 1 in
      drop_perm_x m1 b 0 1 Nonempty
  | (id, Gvar v) =>
      let init := v.(gvar_init) in
      let sz := init_data_list_size init in
      let (m1, b) := Mem.alloc m 0 sz in
      match store_zeros_nat m1 b 0 (Z.to_nat sz) with
      | None => None
      | Some m2 =>
          match store_init_data_list_x F V ge m2 b 0 init with
          | None => None
          | Some m3 => drop_perm_x m3 b 0 sz (Genv.perm_globvar v)
          end
      end
  end.

Lemma alloc_global_exec_eq:
  forall m idg, alloc_global_exec m idg = Genv.alloc_global ge m idg.
Proof.
  intros m [id [f|v]]; unfold alloc_global_exec, Genv.alloc_global.
  - destruct (Mem.alloc m 0 1) as [m1 b]. apply drop_perm_x_eq.
  - destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))) as [m1 b].
    rewrite store_zeros_to_nat.
    destruct (store_zeros_nat m1 b 0 _); auto.
    rewrite store_init_data_list_x_eq.
    destruct (Genv.store_init_data_list ge _ b 0 (gvar_init v)); auto.
    apply drop_perm_x_eq.
Qed.

Fixpoint alloc_globals_exec (m: mem) (gl: list (ident * globdef F V)) : option mem :=
  match gl with
  | nil => Some m
  | g :: gl' =>
      match alloc_global_exec m g with
      | None => None
      | Some m' => alloc_globals_exec m' gl'
      end
  end.

Lemma alloc_globals_exec_eq:
  forall gl m, alloc_globals_exec m gl = Genv.alloc_globals ge m gl.
Proof.
  induction gl as [|g gl IH]; intros m; simpl; auto.
  rewrite alloc_global_exec_eq. destruct (Genv.alloc_global ge m g); auto.
Qed.

End INITMEM.

Definition init_mem_exec {F V: Type} (p: AST.program F V) : option mem :=
  alloc_globals_exec (Genv.globalenv p) Mem.empty (AST.prog_defs p).

Theorem init_mem_exec_eq:
  forall {F V: Type} (p: AST.program F V), init_mem_exec p = Genv.init_mem p.
Proof.
  intros. unfold init_mem_exec, Genv.init_mem. apply alloc_globals_exec_eq.
Qed.

(** ** Whole programs *)

(** The initial state of [Clight.initial_state] once [Genv.init_mem p] is
  known to be [Some m0]. *)
Definition initial_state_exec (p: program) (m0: mem) : option state :=
  match Genv.find_symbol (globalenv p) p.(prog_main) with
  | Some b =>
      match Genv.find_funct_ptr (globalenv p) b with
      | Some f =>
          if type_eq (type_of_fundef f) (Tfunction nil type_int32s cc_default)
          then Some (Callstate f nil Kstop m0)
          else None
      | None => None
      end
  | None => None
  end.

Lemma initial_state_exec_sound:
  forall (p: program) m0 s0,
  Genv.init_mem p = Some m0 ->
  initial_state_exec p m0 = Some s0 ->
  initial_state p s0.
Proof.
  unfold initial_state_exec; intros. inv_some. econstructor; eauto.
Qed.

(** The exit code of a final state of [Clight.final_state]. *)
Definition final_result (s: state) : option int :=
  match s with
  | Returnstate (Vint r) Kstop _ => Some r
  | _ => None
  end.

Lemma final_result_sound:
  forall s r, final_result s = Some r -> final_state s r.
Proof.
  unfold final_result; intros s r H.
  destruct s; try discriminate. destruct res; try discriminate.
  destruct k; inv H. constructor.
Qed.

(** A run of the interpreter from the initial state of [p] that ends in a
  final state with exit code [r] is the behaviour [Terminates t r] of
  CompCert's [Clight.semantics1 p], provided every oracle answer is an
  [external_call] of the program's symbol environment. *)
Theorem run_terminates:
  forall (p: program) o m0 s0 fuel t s r,
  OracleSound (globalenv p) o ->
  Genv.init_mem p = Some m0 ->
  initial_state_exec p m0 = Some s0 ->
  run (globalenv p) o fuel s0 = (t, s) ->
  final_result s = Some r ->
  program_behaves (semantics1 p) (Terminates t r).
Proof.
  intros p o m0 s0 fuel t s r OS INIT S0 RUN FIN.
  apply program_runs with s0.
  - eapply initial_state_exec_sound; eauto.
  - apply state_terminates with s.
    + exact (run_sound (globalenv p) o OS fuel s0 t s RUN).
    + apply final_result_sound; auto.
Qed.

(** The whole check: initial memory, initial state, a run of at most [fuel]
  steps, and the exit code of the state it ends in. *)
Definition run_program (p: program) (o: oracle) (fuel: nat) : option (trace * int) :=
  match init_mem_exec p with
  | Some m0 =>
      match initial_state_exec p m0 with
      | Some s0 =>
          let (t, s) := run (globalenv p) o fuel s0 in
          match final_result s with
          | Some r => Some (t, r)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

(** If the whole check returns [Some (t, r)], then [Terminates t r] is a
  behaviour of CompCert's [Clight.semantics1 p], provided every oracle
  answer is an [external_call] of the program's symbol environment. *)
Theorem run_program_terminates:
  forall (p: program) o fuel t r,
  OracleSound (globalenv p) o ->
  run_program p o fuel = Some (t, r) ->
  program_behaves (semantics1 p) (Terminates t r).
Proof.
  unfold run_program; intros p o fuel t r OS H.
  destruct (init_mem_exec p) as [m0|] eqn:M; try discriminate.
  destruct (initial_state_exec p m0) as [s0|] eqn:S0; try discriminate.
  destruct (run (globalenv p) o fuel s0) as [t' s] eqn:R.
  destruct (final_result s) as [r'|] eqn:F; inv H.
  eapply run_terminates; eauto.
  rewrite <- init_mem_exec_eq. exact M.
Qed.

(** The whole check with recorded calls. *)
Definition run_program_rec (p: program) (o: oracle) (fuel: nat)
    : option (trace * int * list call) :=
  match init_mem_exec p with
  | Some m0 =>
      match initial_state_exec p m0 with
      | Some s0 =>
          let '(t, s, calls) := run_rec (globalenv p) o fuel s0 in
          match final_result s with
          | Some r => Some (t, r, calls)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

(** If the whole check returns [Some (t, r, calls)] and every recorded
  call is a member of [external_call] in the program's symbol
  environment, then [Terminates t r] is a behaviour of CompCert's
  [Clight.semantics1 p].  Nothing is assumed of the oracle: it only
  proposes the answers, the premise is about the calls the run used. *)
Theorem run_program_rec_terminates:
  forall (p: program) o fuel t r calls,
  run_program_rec p o fuel = Some (t, r, calls) ->
  Forall (CallSound (globalenv p)) calls ->
  program_behaves (semantics1 p) (Terminates t r).
Proof.
  unfold run_program_rec; intros p o fuel t r calls H F.
  destruct (init_mem_exec p) as [m0|] eqn:M; try discriminate.
  destruct (initial_state_exec p m0) as [s0|] eqn:S0; try discriminate.
  destruct (run_rec (globalenv p) o fuel s0) as [[t' s] cs] eqn:R.
  destruct (final_result s) as [r'|] eqn:FIN; inv H.
  apply program_runs with s0.
  - eapply initial_state_exec_sound; eauto. rewrite <- init_mem_exec_eq. exact M.
  - apply state_terminates with s.
    + exact (run_rec_sound (globalenv p) o fuel s0 t s calls R F).
    + apply final_result_sound; auto.
Qed.

Lemma run_program_rec_answered:
  forall (p: program) o fuel t r calls,
  run_program_rec p o fuel = Some (t, r, calls) ->
  Forall (answered o) calls.
Proof.
  unfold run_program_rec; intros p o fuel t r calls H.
  destruct (init_mem_exec p) as [m0|]; try discriminate.
  destruct (initial_state_exec p m0) as [s0|]; try discriminate.
  destruct (run_rec (globalenv p) o fuel s0) as [[t' s] cs] eqn:R.
  destruct (final_result s); inv H.
  eapply run_rec_answered; eauto.
Qed.
