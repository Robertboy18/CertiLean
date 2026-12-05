(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * External calls at zero-offset injections

  PermAsm.v (two assembly programs that differ only in the order of their
  definitions simulate each other) keeps every offset of its memory injection zero, because
  [Pfreeframe] frees the range [0, sz) of the block in [RSP] on both sides.  Its builtin and
  external-call steps need the premise [extcall_zero_delta]: CompCert's [external_call], at every
  external function, maps injected arguments and memories under a zero-offset injection [f] to an
  injected result under a zero-offset injection [f'] (the form of Events.v's [ec_mem_inject] with
  [zero_delta f] as a premise and [zero_delta f'] as a conclusion).  This file:
  - states [zero_delta] and [extcall_zero_delta] (the premise of PermAsm.v), the same fact at
    one semantics ([ext_zero]), and at the families of external functions and inline assembly
    ([ext_zero_over ES IA], the per-family form of AllocLink.v's [ext_inject_over]);
  - [extcall_zero_delta_of_over]: [ext_zero_over external_functions_sem inline_assembly_sem]
    gives [extcall_zero_delta], and [ext_zero_over_use] adds the converse.  Every other kind of
    external function (volatile load and store, [malloc], [free], [memcpy], annotations, debug
    and the known builtins) meets [ext_zero] by proof: each adds no block ([ext_zero_no_alloc],
    from its Events.v properties), or adds one block mapped at offset 0 ([ext_zero_malloc]);
  - NON-VACUITY [ext_zero_satisfiable]: families [ES] and [IA] with Events.v's
    [extcall_properties] at every name and signature (the statement of CompCert's
    [external_functions_properties] and [inline_assembly_properties]) and [ext_zero_over ES IA],
    where [ES] is [malloc_family] ([malloc] at [malloc]'s signature, at every name), [IA] [no_call].
  Events.v's properties of the two Parameter families as a named
  premise, so that the Perm proofs need not assume Events.v's two axioms:
  - [ext_props_over ES IA]: [extcall_properties] at every member of the families [ES] and [IA];
    at CompCert's families it is the statement of Events.v's [external_functions_properties] and
    [inline_assembly_properties], so it stays OPEN there;
  - [external_call_props]: Events.v's [external_call_spec] (every external function's
    [extcall_properties]) from [ext_props_over external_functions_sem inline_assembly_sem], and
    [external_call_nextblock_of_props], Events.v's [external_call_nextblock] from it;
  - NON-VACUITY [ext_props_satisfiable]: [ext_zero_satisfiable]'s families meet [ext_props_over]
    and [ext_zero_over] together.
  No premise beyond those stated; no axiom of Events.v ([external_functions_properties],
  [inline_assembly_properties]) is used. *)
From Stdlib Require Import String.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Builtins Events.

(** Every offset of [j] is zero. *)
Definition zero_delta (j : meminj) : Prop := forall b b' d, j b = Some (b', d) -> d = 0.

(** [ec_mem_inject] of [external_call] at a zero-offset injection, with a zero-offset result
    injection. *)
Definition extcall_zero_delta : Prop :=
  forall ef (ge1 ge2 : Senv.t) vargs m1 t vres m1' f m2 vargs',
  symbols_inject f ge1 ge2 -> external_call ef ge1 vargs m1 t vres m1' ->
  Mem.inject f m1 m2 -> Val.inject_list f vargs vargs' -> zero_delta f ->
  exists f' vres' m2', external_call ef ge2 vargs' m2 t vres' m2' /\
    Val.inject f' vres vres' /\ Mem.inject f' m1' m2' /\
    inject_incr f f' /\ inject_separated f f' m1 m2 /\ zero_delta f'.

(** The same fact at one semantics [sem]. *)
Definition ext_zero (sem : extcall_sem) : Prop :=
  forall (ge1 ge2 : Senv.t) vargs m1 t vres m1' f m2 vargs',
  symbols_inject f ge1 ge2 -> sem ge1 vargs m1 t vres m1' ->
  Mem.inject f m1 m2 -> Val.inject_list f vargs vargs' -> zero_delta f ->
  exists f' vres' m2', sem ge2 vargs' m2 t vres' m2' /\
    Val.inject f' vres vres' /\ Mem.inject f' m1' m2' /\
    inject_incr f f' /\ inject_separated f f' m1 m2 /\ zero_delta f'.

(** [ext_zero] at every external function of the family [ES] and every inline assembly of the
    family [IA] (at CompCert's: [ext_zero_over external_functions_sem inline_assembly_sem]). *)
Definition ext_zero_over (ES IA : string -> signature -> extcall_sem) : Prop :=
  (forall name sg, ext_zero (ES name sg)) /\ (forall txt sg, ext_zero (IA txt sg)).

(** An injection that grows a zero-offset one by [inject_separated], into a memory whose valid
    blocks were valid before, has zero offsets. *)
Lemma zero_delta_keep f f' m1 m2 m1' m2' :
  zero_delta f -> inject_incr f f' -> inject_separated f f' m1 m2 -> Mem.inject f' m1' m2' ->
  (forall b, Mem.valid_block m1' b -> Mem.valid_block m1 b) -> zero_delta f'.
Proof.
  intros Z INC SEP INJ V b b' d J'.
  destruct (f b) as [[b0 d0]|] eqn:J.
  - rewrite (INC _ _ _ J) in J'. inv J'. exact (Z _ _ _ J).
  - exfalso. destruct (SEP _ _ _ J J') as [N _]. apply N. apply V.
    exact (Mem.valid_block_inject_1 _ _ _ _ _ _ J' INJ).
Qed.

(** Every semantics with Events.v's [extcall_properties] (at some signature) whose calls add no
    block meets [ext_zero]. *)
Lemma ext_zero_no_alloc (sem : extcall_sem) sg :
  extcall_properties sem sg ->
  (forall ge vargs m t vres m' b, sem ge vargs m t vres m' ->
     Mem.valid_block m' b -> Mem.valid_block m b) ->
  ext_zero sem.
Proof.
  intros P V ge1 ge2 vargs m1 t vres m1' f m2 vargs' S H INJ VI Z.
  destruct (@ec_mem_inject sem sg P ge1 ge2 vargs m1 t vres m1' f m2 vargs' S H INJ VI)
    as (f' & vres' & m2' & H' & RI & INJ' & _ & _ & INC & SEP).
  exists f', vres', m2'.
  split; [exact H'|]. split; [exact RI|]. split; [exact INJ'|].
  split; [exact INC|]. split; [exact SEP|].
  apply (zero_delta_keep f f' m1 m2 m1' m2' Z INC SEP INJ').
  intros b. exact (V ge1 vargs m1 t vres m1' b H).
Qed.

Lemma ext_zero_vload chunk : ext_zero (volatile_load_sem chunk).
Proof.
  apply (ext_zero_no_alloc _ _ (volatile_load_ok chunk)).
  intros ge vargs m t vres m' b H VB. inv H. exact VB.
Qed.

Lemma ext_zero_vstore chunk : ext_zero (volatile_store_sem chunk).
Proof.
  apply (ext_zero_no_alloc _ _ (volatile_store_ok chunk)).
  intros ge vargs m t vres m' b H VB. inv H.
  match goal with W : volatile_store _ _ _ _ _ _ _ _ |- _ => inv W end.
  - exact VB.
  - match goal with W : Mem.storev _ _ _ _ = Some _ |- _ => apply Mem.storev_store in W end.
    eapply Mem.store_valid_block_2; eauto.
Qed.

Lemma ext_zero_free : ext_zero extcall_free_sem.
Proof.
  apply (ext_zero_no_alloc _ _ extcall_free_ok).
  intros ge vargs m t vres m' b H VB. inv H.
  - eapply Mem.valid_block_free_2; eauto.
  - exact VB.
Qed.

Lemma ext_zero_memcpy sz al : ext_zero (extcall_memcpy_sem sz al).
Proof.
  apply (ext_zero_no_alloc _ _ (extcall_memcpy_ok sz al)).
  intros ge vargs m t vres m' b H VB. inv H.
  eapply Mem.storebytes_valid_block_2; eauto.
Qed.

Lemma ext_zero_annot txt targs : ext_zero (extcall_annot_sem txt targs).
Proof.
  apply (ext_zero_no_alloc _ _ (extcall_annot_ok txt targs)).
  intros ge vargs m t vres m' b H VB. inv H. exact VB.
Qed.

Lemma ext_zero_annot_val txt targ : ext_zero (extcall_annot_val_sem txt targ).
Proof.
  apply (ext_zero_no_alloc _ _ (extcall_annot_val_ok txt targ)).
  intros ge vargs m t vres m' b H VB. inv H. exact VB.
Qed.

Lemma ext_zero_debug : ext_zero extcall_debug_sem.
Proof.
  apply (ext_zero_no_alloc _ _ (extcall_debug_ok nil)).
  intros ge vargs m t vres m' b H VB. inv H. exact VB.
Qed.

Lemma ext_zero_known bf : ext_zero (known_builtin_sem bf).
Proof.
  apply (ext_zero_no_alloc _ _ (known_builtin_ok bf)).
  intros ge vargs m t vres m' b H VB. inv H. exact VB.
Qed.

(** One [malloc] step through a zero-offset injection: Memory.v's [Mem.alloc_parallel_inject]
    maps the new block at offset 0. *)
Lemma malloc_zero_step (ge2 : Senv.t) f m1 m2 sz m1a b m1b v :
  Mem.alloc m1 (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m1a, b) ->
  Mem.store Mptr m1a b (- size_chunk Mptr) (Vptrofs sz) = Some m1b ->
  Mem.inject f m1 m2 -> Val.inject f (Vptrofs sz) v -> zero_delta f ->
  exists f' vres' m2', extcall_malloc_sem ge2 (v :: nil) m2 E0 vres' m2' /\
    Val.inject f' (Vptr b Ptrofs.zero) vres' /\ Mem.inject f' m1b m2' /\
    inject_incr f f' /\ inject_separated f f' m1 m2 /\ zero_delta f'.
Proof.
  intros ALLOC STORE INJ VH Z.
  assert (SZ : v = Vptrofs sz) by (unfold Vptrofs in *; destruct Archi.ptr64; inv VH; reflexivity).
  subst v.
  destruct (Mem.alloc_parallel_inject f m1 m2 _ _ m1a b _ _ INJ ALLOC (Z.le_refl _) (Z.le_refl _))
    as (f' & m2a & b' & ALLOC' & INJ' & INC & J & OTH).
  assert (VINJ : Val.inject f' (Vptrofs sz) (Vptrofs sz))
    by (unfold Vptrofs; destruct Archi.ptr64; constructor).
  destruct (Mem.store_mapped_inject f' Mptr m1a b _ (Vptrofs sz) m1b m2a b' 0 (Vptrofs sz)
              INJ' STORE J VINJ) as (m2b & STORE' & INJ'').
  rewrite Z.add_0_r in STORE'.
  exists f', (Vptr b' Ptrofs.zero), m2b.
  split; [eapply extcall_malloc_sem_intro; [exact ALLOC' | exact STORE']|].
  split; [econstructor; [exact J | symmetry; apply Ptrofs.add_zero]|].
  split; [exact INJ''|]. split; [exact INC|]. split.
  - intros b0 b0' d0 N J0. destruct (eq_block b0 b) as [E|E].
    + subst b0. rewrite J in J0. inv J0.
      split; [exact (Mem.fresh_block_alloc _ _ _ _ _ ALLOC)
             | exact (Mem.fresh_block_alloc _ _ _ _ _ ALLOC')].
    + rewrite (OTH b0 E) in J0. congruence.
  - intros b0 b0' d0 J0. destruct (eq_block b0 b) as [E|E].
    + subst b0. rewrite J in J0. inv J0. reflexivity.
    + rewrite (OTH b0 E) in J0. exact (Z _ _ _ J0).
Qed.

(** [malloc] adds one block, mapped at offset 0. *)
Lemma ext_zero_malloc : ext_zero extcall_malloc_sem.
Proof.
  intros ge1 ge2 vargs m1 t vres m1' f m2 vargs' S H INJ VI Z.
  inversion H; subst.
  inversion VI; subst.
  match goal with VT : Val.inject_list _ nil _ |- _ => inversion VT; subst end.
  eapply malloc_zero_step; eauto.
Qed.

(** [ext_zero_over external_functions_sem inline_assembly_sem] gives PermAsm.v's premise
    [extcall_zero_delta]: every other kind of external function meets [ext_zero] by proof. *)
Theorem extcall_zero_delta_of_over :
  ext_zero_over external_functions_sem inline_assembly_sem -> extcall_zero_delta.
Proof.
  intros [ES IA] ef. change (ext_zero (external_call ef)).
  destruct ef as [name sg|name sg|name sg|chunk|chunk| | |sz al|kind txt targs|kind txt targ
                  |txt sg clb|kind txt targs]; cbn [external_call].
  - exact (ES name sg).
  - unfold builtin_or_external_sem. destruct (lookup_builtin_function name sg) as [bf|];
      [exact (ext_zero_known bf) | exact (ES name sg)].
  - unfold builtin_or_external_sem. destruct (lookup_builtin_function name sg) as [bf|];
      [exact (ext_zero_known bf) | exact (ES name sg)].
  - apply ext_zero_vload.
  - apply ext_zero_vstore.
  - exact ext_zero_malloc.
  - exact ext_zero_free.
  - apply ext_zero_memcpy.
  - apply ext_zero_annot.
  - apply ext_zero_annot_val.
  - exact (IA txt sg).
  - exact ext_zero_debug.
Qed.

(** ** Events.v's properties of the two families as a premise *)

(** Events.v's [extcall_properties] at every external function of the family [ES] and every
    inline assembly of the family [IA].  At CompCert's families,
    [ext_props_over external_functions_sem inline_assembly_sem] is the statement of Events.v's
    axioms [external_functions_properties] and [inline_assembly_properties]. *)
Definition ext_props_over (ES IA : string -> signature -> extcall_sem) : Prop :=
  (forall name sg, extcall_properties (ES name sg) sg) /\
  (forall txt sg, extcall_properties (IA txt sg) sg).

(** Events.v's [builtin_or_external_sem_ok] from the properties of [external_functions_sem]. *)
Lemma builtin_or_external_props :
  (forall name sg, extcall_properties (external_functions_sem name sg) sg) ->
  forall name sg, extcall_properties (builtin_or_external_sem name sg) sg.
Proof.
  intros ES name sg. unfold builtin_or_external_sem.
  destruct (lookup_builtin_function name sg) as [bf|] eqn:L.
  - exploit lookup_builtin_function_sig; eauto. intros EQ; subst sg.
    apply known_builtin_ok.
  - apply ES.
Qed.

(** Events.v's [external_call_spec] from [ext_props_over] at CompCert's families, without
    Events.v's two axioms. *)
Theorem external_call_props :
  ext_props_over external_functions_sem inline_assembly_sem ->
  forall ef, extcall_properties (external_call ef) (ef_sig ef).
Proof.
  intros [ES IA] ef. unfold external_call, ef_sig.
  destruct ef as [name sg|name sg|name sg|chunk|chunk| | |sz al|kind txt targs|kind txt targ
                  |txt sg clb|kind txt targs].
  - apply ES.
  - apply builtin_or_external_props. exact ES.
  - apply builtin_or_external_props. exact ES.
  - apply volatile_load_ok.
  - apply volatile_store_ok.
  - apply extcall_malloc_ok.
  - apply extcall_free_ok.
  - apply extcall_memcpy_ok.
  - apply extcall_annot_ok.
  - apply extcall_annot_val_ok.
  - apply IA.
  - apply extcall_debug_ok.
Qed.

(** Events.v's [external_call_nextblock] from [ext_props_over] at CompCert's families. *)
Lemma external_call_nextblock_of_props
    (P : ext_props_over external_functions_sem inline_assembly_sem) ef ge vargs m1 t vres m2 :
  external_call ef ge vargs m1 t vres m2 -> Ple (Mem.nextblock m1) (Mem.nextblock m2).
Proof.
  intros EC. destruct (plt (Mem.nextblock m2) (Mem.nextblock m1)) as [L|L].
  - exploit (ec_valid_block (external_call_props P ef)); eauto. intros V.
    eelim Plt_strict; eauto.
  - unfold Plt, Ple in *; zify; lia.
Qed.

(** ** NON-VACUITY *)

(** The semantics with no call. *)
Definition no_call : extcall_sem := fun _ _ _ _ _ _ => False.

Lemma no_call_ok sg : extcall_properties no_call sg.
Proof. constructor; unfold no_call; intros; contradiction. Qed.

Lemma ext_zero_no_call : ext_zero no_call.
Proof. intros ge1 ge2 vargs m1 t vres m1' f m2 vargs' _ H. exact (False_ind _ H). Qed.

(** [malloc] at [malloc]'s signature, no call at every other signature. *)
Definition malloc_family (name : string) (sg : signature) : extcall_sem :=
  if signature_eq sg (ef_sig EF_malloc) then extcall_malloc_sem else no_call.

Lemma malloc_family_ok name sg : extcall_properties (malloc_family name sg) sg.
Proof.
  unfold malloc_family. destruct (signature_eq sg (ef_sig EF_malloc)) as [E|E].
  - subst sg. exact extcall_malloc_ok.
  - apply no_call_ok.
Qed.

Lemma ext_zero_malloc_family name sg : ext_zero (malloc_family name sg).
Proof.
  unfold malloc_family. destruct (signature_eq sg (ef_sig EF_malloc)).
  - exact ext_zero_malloc.
  - exact ext_zero_no_call.
Qed.

(** NON-VACUITY of [ext_zero_over]: families with [extcall_properties] at every name and
    signature (CompCert's [external_functions_properties] and [inline_assembly_properties]), and
    [ext_zero_over]; the external functions run [malloc] (a call that adds a block) at [malloc]'s
    signature at every name ([malloc_family]), and inline assembly makes no call ([no_call]). *)
Theorem ext_zero_satisfiable : exists ES IA : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\
  (forall txt sg, extcall_properties (IA txt sg) sg) /\
  ext_zero_over ES IA /\
  (forall name, ES name (ef_sig EF_malloc) = extcall_malloc_sem).
Proof.
  exists malloc_family, (fun _ _ => no_call).
  split; [exact malloc_family_ok|]. split; [intros txt sg; apply no_call_ok|].
  split; [split; [exact ext_zero_malloc_family | intros txt sg; exact ext_zero_no_call]|].
  intros name. unfold malloc_family.
  destruct (signature_eq (ef_sig EF_malloc) (ef_sig EF_malloc)) as [_|N]; [reflexivity|].
  exfalso. apply N. reflexivity.
Qed.

(** NON-VACUITY of [ext_props_over]: [ext_zero_satisfiable]'s families meet it and
    [ext_zero_over] together, the two external-call premises of the Perm proofs. *)
Theorem ext_props_satisfiable : exists ES IA : string -> signature -> extcall_sem,
  ext_props_over ES IA /\ ext_zero_over ES IA.
Proof.
  destruct ext_zero_satisfiable as (ES & IA & P & Q & Z & _).
  exists ES, IA. split; [split; [exact P | exact Q] | exact Z].
Qed.

(** ** The [_use] lemma of [ext_zero_over] (K62) *)

(** At CompCert's families, [ext_zero_over] is equivalent to PermAsm.v's premise
    [extcall_zero_delta]: the forward direction is [extcall_zero_delta_of_over], the converse
    specializes [extcall_zero_delta] to [EF_external name sg] and [EF_inline_asm txt sg nil].  So
    [ext_zero_satisfiable] is a satisfiability instance of the premise's per-family form, at its own
    families [malloc_family] and [no_call]; it proves nothing at CompCert's families. *)
Theorem ext_zero_over_use :
  ext_zero_over external_functions_sem inline_assembly_sem <-> extcall_zero_delta.
Proof.
  split; [exact extcall_zero_delta_of_over|].
  intros D. split.
  - intros name sg. exact (D (EF_external name sg)).
  - intros txt sg. exact (D (EF_inline_asm txt sg nil)).
Qed.
