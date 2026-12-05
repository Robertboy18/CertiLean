(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The nine store setters under [function_entry1]: parameters in memory

  HelperSetters.v proves the nine store setters of lean.h ([lean_setters]) under
  [function_entry2], on their bodies after SimplLocals, where the parameters are temporaries
  and the setter's memory is exactly the memory of its Clight assignment.  ccomp's own
  semantics before SimplLocals ([Clight.step1], [function_entry1]) puts each parameter in a
  fresh block of memory: the entry allocates one block per parameter and stores the argument
  there, the body reads the parameters from memory, and the return frees the blocks.  The
  memory at the return is then not the memory of the assignment: it has the freed blocks
  besides.  This file states what it is.

  [setter1_runs], ONE theorem for the nine: for every setter [s] of [lean_setters], its body
  before SimplLocals ([setter1_fn s], computed from the record, with the parameters as
  variables [Evar]) runs under [function_entry1] from the call on the
  arguments [set_args s (Vptr b o) i x] to [Returnstate Vundef] with no event, at every value
  [x] of the setter's parameter type ([val_casted]), into a memory [m''] that agrees with the
  memory [m'] of the Clight assignment of [x] at the setter's l-value on every block of the
  memory [m] at the call ([Mem.unchanged_on (fun b _ => Mem.valid_block m b) m' m'']: the same
  permissions and contents there, and at least the blocks of [m']).  The parameter blocks are
  the new blocks of [m''], freed.  [setter1_inject]: every injection [j] of a memory [m0] into
  [m'] is an injection of [m0] into [m''] ([inject_kept]); with [j] the identity on the blocks
  of [m] ([Mem.flat_inj (Mem.nextblock m)]) and [m0 = m'] it is the injection of [m'] into
  [m''] by the identity on [m]'s blocks, whenever [m'] injects into itself by it.

  The proof is direct, by the steps of [function_entry1]: [entry1_frame] (the entry allocates
  and stores the parameters: [alloc_frame], [bind_new]), the body's steps at a memory that
  agrees with [m] on [m]'s blocks ([store_kept], [assign_loc_kept]), and the return
  ([blocks_of_env_new]: the free of the parameter blocks keeps [m]'s blocks).  CompCert's
  SimplLocalsproof relates [function_entry1] to [function_entry2] in the other direction (a
  run of the source before SimplLocals gives a run of its output), so it does not give a run
  under [function_entry1] from one under [function_entry2].

  The callees [lean_ctor_obj_cptr], [lean_to_ctor] and [lean_to_closure] are stated the same
  way ([runs1], [callee1]; [to_ctor1_runs], [obj_cptr1_runs]), and [setters_run1] is
  [setter1_runs] with the callees at their symbols of a global environment, with no premise
  about their runs.  Every global environment, every choice of identifiers with the stated
  distinctness.

  [setters1_ok] checks the bodies that [setters_run1] assumes at a program before
  SimplLocals, as one boolean: the function at each setter's symbol is [setter1_fn s], the
  functions at the callees' symbols are [to_ctor1_fn] and [obj_cptr1_fn], the composites are
  lean.h's and the identifiers are distinct as [setters_run1] asks; [setters1_ok_runs] is
  [setters_run1] at [globalenv p] wherever it is [true].  compose/run.sh evaluates it to [true]
  at ccomp-cert's Clight export of Setters.c (the program before SimplLocals, at
  helper_exports.sh's pinned flags, without [-g]) in the generated CheckSetters1.v. *)

From Stdlib Require Import String ZArith.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
From compcert Require SimplLocalsproof.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.HelperSetters.
Require Bridge.LeanRuntimeContracts.

(** * Memory: a store at a memory that agrees on the old blocks *)

Lemma setN_agree: forall vl p c1 c2 q,
  ZMap.get q c1 = ZMap.get q c2 -> ZMap.get q (Mem.setN vl p c1) = ZMap.get q (Mem.setN vl p c2).
Proof.
  induction vl as [|a vl IH]; intros p c1 c2 q H; cbn [Mem.setN]; [exact H|].
  apply IH. rewrite !ZMap.gsspec. destruct (ZIndexed.eq q p); [reflexivity | exact H].
Qed.

Lemma store_valid: forall chunk m b ofs v m',
  Mem.store chunk m b ofs v = Some m' -> Mem.valid_block m b.
Proof.
  intros chunk m b ofs v m' S. eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies; [eapply Mem.store_valid_access_3; exact S | constructor].
Qed.

(** CompCert 3.18's [Mem.loadv] and [Mem.storev] at a pointer: the access ends within
    [Ptrofs.modulus] ([Mem.loadv], [Mem.storev] in Memory.v). *)
Lemma loadv_ptr: forall chunk m b ofs v,
  Mem.loadv chunk m (Vptr b ofs) = Some v ->
  Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus /\ Mem.load chunk m b (Ptrofs.unsigned ofs) = Some v.
Proof.
  intros chunk m b ofs v L. simpl in L.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [Z|Z]; [exact (conj Z L) | discriminate L].
Qed.

Lemma loadv_ptr_intro: forall chunk m b ofs v,
  Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus -> Mem.load chunk m b (Ptrofs.unsigned ofs) = Some v ->
  Mem.loadv chunk m (Vptr b ofs) = Some v.
Proof.
  intros chunk m b ofs v Z L. simpl.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [_|Z']; [exact L | lia].
Qed.

Lemma storev_ptr: forall chunk m b ofs v m',
  Mem.storev chunk m (Vptr b ofs) v = Some m' ->
  Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus /\ Mem.store chunk m b (Ptrofs.unsigned ofs) v = Some m'.
Proof.
  intros chunk m b ofs v m' S. simpl in S.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [Z|Z]; [exact (conj Z S) | discriminate S].
Qed.

Lemma storev_ptr_intro: forall chunk m b ofs v m',
  Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus -> Mem.store chunk m b (Ptrofs.unsigned ofs) v = Some m' ->
  Mem.storev chunk m (Vptr b ofs) v = Some m'.
Proof.
  intros chunk m b ofs v m' Z S. simpl.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [_|Z']; [exact S | lia].
Qed.

Lemma chunk_le_modulus: forall chunk, 0 + size_chunk chunk <= Ptrofs.modulus.
Proof.
  intros chunk. assert (PMod: Ptrofs.modulus = 18446744073709551616) by reflexivity.
  rewrite PMod. destruct chunk; simpl; lia.
Qed.

(** A store at [m] is a store at every [m2] that agrees with [m] on [m]'s blocks; the two
    results agree on the blocks of the first, and the second keeps the other blocks of [m2]. *)
Lemma store_kept: forall chunk m m2 b ofs v m',
  Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m2 ->
  Mem.store chunk m b ofs v = Some m' ->
  exists m2', Mem.store chunk m2 b ofs v = Some m2' /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m' b) m' m2' /\
    Mem.unchanged_on (fun b _ => ~ Mem.valid_block m b) m2 m2'.
Proof.
  intros chunk m m2 b ofs v m' U S.
  assert (VB: Mem.valid_block m b) by (eapply store_valid; exact S).
  assert (VA: Mem.valid_access m2 chunk b ofs Writable).
  { destruct (Mem.store_valid_access_3 _ _ _ _ _ _ S) as [R AL]. split; [|exact AL].
    intros o RO. eapply Mem.perm_unchanged_on; [exact U | exact VB | exact (R o RO)]. }
  destruct (Mem.valid_access_store _ _ _ _ v VA) as [m2' S2].
  exists m2'. split; [exact S2|]. split.
  - constructor.
    + rewrite (Mem.nextblock_store _ _ _ _ _ _ S), (Mem.nextblock_store _ _ _ _ _ _ S2).
      exact (Mem.unchanged_on_nextblock _ _ _ U).
    + intros b0 o k p _ V0'.
      assert (V0: Mem.valid_block m b0) by exact (Mem.store_valid_block_2 _ _ _ _ _ _ S _ V0').
      split; intros PM.
      * apply (Mem.perm_store_1 _ _ _ _ _ _ S2).
        eapply Mem.perm_unchanged_on; [exact U | exact V0 | exact (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ PM)].
      * apply (Mem.perm_store_1 _ _ _ _ _ _ S).
        eapply Mem.perm_unchanged_on_2; [exact U | exact V0 | exact V0 |
          exact (Mem.perm_store_2 _ _ _ _ _ _ S2 _ _ _ _ PM)].
    + intros b0 o V0' PM.
      assert (V0: Mem.valid_block m b0) by exact (Mem.store_valid_block_2 _ _ _ _ _ _ S _ V0').
      assert (PM0: Mem.perm m b0 o Cur Readable) by exact (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ PM).
      rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), (Mem.store_mem_contents _ _ _ _ _ _ S2).
      rewrite !PMap.gsspec. destruct (peq b0 b) as [->|NE].
      * apply setN_agree. exact (Mem.unchanged_on_contents _ _ _ U _ _ VB PM0).
      * exact (Mem.unchanged_on_contents _ _ _ U _ _ V0 PM0).
  - eapply Mem.store_unchanged_on; [exact S2 |]. intros i _ NV. exact (NV VB).
Qed.

(** The same for a Clight assignment at a type that is not copied. *)
Lemma assign_loc_kept: forall ce ty m m2 b ofs bf x m',
  access_mode ty <> By_copy ->
  Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m2 ->
  assign_loc ce ty m b ofs bf x m' ->
  exists m2', assign_loc ce ty m2 b ofs bf x m2' /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m' b) m' m2' /\
    Mem.unchanged_on (fun b _ => ~ Mem.valid_block m b) m2 m2'.
Proof.
  intros ce ty m m2 b ofs bf x m' NC U AL.
  destruct AL as [v0 chunk m0 A ST | b' ofs' bytes m0 A AL1 AL2 D LB SB | sz sg pos width v0 m0 v' SB].
  - destruct (storev_ptr _ _ _ _ _ _ ST) as [Z ST0].
    destruct (store_kept _ _ _ _ _ _ _ U ST0) as (m2' & S2 & U1 & U2).
    exists m2'. split; [eapply assign_loc_value; [exact A | exact (storev_ptr_intro _ _ _ _ _ _ Z S2)] |
      split; assumption].
  - exfalso. exact (NC A).
  - inversion SB; subst.
    match goal with LD: Mem.loadv _ _ _ = Some _, ST: Mem.storev _ _ _ _ = Some _ |- _ =>
      destruct (loadv_ptr _ _ _ _ _ LD) as [ZL LD0];
      destruct (storev_ptr _ _ _ _ _ _ ST) as [ZS ST0];
      pose proof (store_valid _ _ _ _ _ _ ST0) as VB;
      pose proof (loadv_ptr_intro _ _ _ _ _ ZL (Mem.load_unchanged_on _ _ _ _ _ _ _ U (fun _ _ => VB) LD0)) as LD2;
      destruct (store_kept _ _ _ _ _ _ _ U ST0) as (m2' & S2 & U1 & U2);
      pose proof (storev_ptr_intro _ _ _ _ _ _ ZS S2) as ST2
    end.
    exists m2'. split; [|split; assumption].
    eapply assign_loc_bitfield. econstructor; try eassumption; try reflexivity.
Qed.

(** An injection into [m] is an injection into every memory that agrees with [m] on [m]'s
    blocks. *)
Lemma inject_kept: forall j m0 m m2, Mem.inject j m0 m ->
  Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m2 -> Mem.inject j m0 m2.
Proof.
  intros j m0 m m2 J U. destruct J as [[P A V] F M N R I MD].
  assert (VM: forall b1 b2 d, j b1 = Some (b2, d) -> Mem.valid_block m b2) by exact M.
  constructor.
  - constructor.
    + intros b1 b2 d o k p JB PM.
      eapply Mem.perm_unchanged_on; [exact U | exact (VM _ _ _ JB) | exact (P _ _ _ _ _ _ JB PM)].
    + exact A.
    + intros b1 o b2 d JB PM.
      rewrite (Mem.unchanged_on_contents _ _ _ U _ _ (VM _ _ _ JB) (P _ _ _ _ _ _ JB PM)).
      exact (V _ _ _ _ JB PM).
  - exact F.
  - intros b b' d JB. exact (Mem.valid_block_unchanged_on _ _ _ _ U (VM _ _ _ JB)).
  - exact N.
  - exact R.
  - intros b1 o b2 d k p JB PM. apply (I b1 o b2 d k p JB).
    eapply Mem.perm_unchanged_on_2; [exact U | exact (VM _ _ _ JB) | exact (VM _ _ _ JB) | exact PM].
  - exact MD.
Qed.

(** A value of a type is unchanged by a load at the type's chunk. *)
Lemma casted_load_result: forall v ty chunk,
  val_casted v ty -> access_mode ty = By_value chunk -> Val.load_result chunk v = v.
Proof.
  intros v ty chunk VC A. destruct VC;
  repeat match goal with
    | X: intsize |- _ => destruct X
    | X: signedness |- _ => destruct X end;
  simpl in A; try discriminate A; injection A as <-; simpl in *;
  try reflexivity; try congruence;
  try (match goal with H: Archi.ptr64 = false |- _ => discriminate H end);
  match goal with H: (if Int.eq ?n Int.zero then _ else _) = ?n |- _ =>
    destruct (Int.eq n Int.zero); subst n; reflexivity end.
Qed.

Lemma by_value_size: forall ce ty chunk, access_mode ty = By_value chunk -> size_chunk chunk = sizeof ce ty.
Proof.
  intros ce ty chunk A.
  destruct ty; try discriminate A;
  repeat match goal with
    | X: intsize |- _ => destruct X
    | X: signedness |- _ => destruct X
    | X: floatsize |- _ => destruct X end;
  simpl in A; try discriminate A; injection A as <-; reflexivity.
Qed.

Lemma forall2_cons_inv: forall (A B: Type) (P: A -> B -> Prop) a al b bl,
  list_forall2 P (a :: al) (b :: bl) -> P a b /\ list_forall2 P al bl.
Proof. intros A B P a al b bl H. inv H. split; assumption. Qed.

Lemma ptr_val_casted: forall x t a t' a', val_casted x (Tpointer t a) -> val_casted x (Tpointer t' a').
Proof. intros x t a t' a' VC. inv VC; econstructor; eauto. Qed.

Lemma in_var_names: forall x ty (ps: list (ident * type)), In (x, ty) ps -> In x (var_names ps).
Proof. intros x ty ps IN. unfold var_names. change x with (fst (x, ty)). apply in_map. exact IN. Qed.

(** * The bodies before SimplLocals (the parameters in memory) *)

(** [lean_to_ctor] and [lean_to_closure]: [return (T * )o]. *)
Definition to_ctor1_fn (o obj cobj: ident) : function := {|
  fn_return := tptr (Tstruct cobj noattr); fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Sreturn (Some (Ecast (Evar o (tobj obj)) (tptr (Tstruct cobj noattr)))) |}.

(** [lean_ctor_obj_cptr]: [return lean_to_ctor(o)->m_objs]. *)
Definition obj_cptr1_fn (o t1 obj cobj objs tc: ident) : function := {|
  fn_return := tptr (tobj obj); fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (Tstruct cobj noattr)) :: nil;
  fn_body := Ssequence
      (Scall (Some t1) (Evar tc (Tfunction (tobj obj :: nil) (tptr (Tstruct cobj noattr)) cc_default))
        (Evar o (tobj obj) :: nil))
      (Sreturn (Some (Efield (Ederef (Etempvar t1 (tptr (Tstruct cobj noattr))) (Tstruct cobj noattr))
        objs (tarray (tobj obj) 0)))) |}.

(** The six scalar setters: [*((T * )((uint8_t * )(lean_ctor_obj_cptr(o)) + offset)) = v]. *)
Definition set_scalar1_fn (o off v t1 obj cptr: ident) (ty: type) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (off, tuint) :: (v, ty) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Evar o (tobj obj) :: nil))
      (Sassign (Ederef (Ecast (Ebinop Oadd (Ecast (Etempvar t1 (tptr (tobj obj))) (tptr tuchar))
          (Evar off tuint) (tptr tuchar)) (tptr ty)) ty)
        (Evar v ty)) |}.

(** [lean_ctor_set_usize]: [*(size_t * )(lean_ctor_obj_cptr(o) + i) = v]. *)
Definition usize_set1_fn (o i v t1 obj cptr: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (i, tuint) :: (v, tulong) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Evar o (tobj obj) :: nil))
      (Sassign (Ederef (Ecast (Ebinop Oadd (Etempvar t1 (tptr (tobj obj))) (Evar i tuint)
          (tptr (tobj obj))) (tptr tulong)) tulong)
        (Evar v tulong)) |}.

(** [lean_ctor_set_tag]: [o->m_tag = new_tag]. *)
Definition set_tag1_fn (o nt obj tag: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (nt, tuchar) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Sassign (Efield (Ederef (Evar o (tobj obj)) (Tstruct obj noattr)) tag tint)
      (Evar nt tuchar) |}.

(** [lean_closure_set]: [lean_to_closure(o)->m_objs[i] = a]. *)
Definition closure_set1_fn (o i a t1 obj clo objs tc: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (i, tuint) :: (a, tobj obj) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (Tstruct clo noattr)) :: nil;
  fn_body := Ssequence
      (Scall (Some t1) (Evar tc (Tfunction (tobj obj :: nil) (tptr (Tstruct clo noattr)) cc_default))
        (Evar o (tobj obj) :: nil))
      (Sassign (Ederef (Ebinop Oadd
          (Efield (Ederef (Etempvar t1 (tptr (Tstruct clo noattr))) (Tstruct clo noattr))
            objs (tarray (tobj obj) 0))
          (Evar i tuint) (tptr (tobj obj))) (tobj obj))
        (Evar a (tobj obj))) |}.

(** THE BODY OF A SETTER BEFORE SimplLocals, from its record: the same choice as [setter_fn]
    (HelperSetters.v), on the bodies above. *)
Definition setter1_fn (s: setter) (o i v t1 obj cptr tc clo objs tag: ident) : function :=
  match set_bf s with
  | Bits _ _ _ _ => set_tag1_fn o v obj tag
  | Full =>
    if String.eqb (set_name s) "lean_closure_set"%string then closure_set1_fn o i v t1 obj clo objs tc
    else if String.eqb (set_name s) "lean_ctor_set_usize"%string then usize_set1_fn o i v t1 obj cptr
    else set_scalar1_fn o i v t1 obj cptr (set_type s)
  end.

(** The callees' outcomes: the pointer argument back, and the address of [m_objs]. *)
Definition same1 (vargs: list val) (v: val) : Prop :=
  exists b ofs, vargs = Vptr b ofs :: nil /\ v = Vptr b ofs.

Definition objs1 (vargs: list val) (v: val) : Prop :=
  exists b ofs, vargs = Vptr b ofs :: nil /\
    v = Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset)).

Section ENTRY1.

Variable ge: genv.

(** * The frame of the parameters *)

(** Every block of [e] is new over [m], valid and freeable in [mc] over the size of its type,
    and bound to one name. *)
Definition env_new (m: mem) (e: env) (mc: mem) : Prop :=
  forall x b ty, e ! x = Some (b, ty) ->
  ~ Mem.valid_block m b /\ Mem.valid_block mc b /\
  Mem.range_perm mc b 0 (sizeof ge ty) Cur Freeable /\
  (forall x' ty', e ! x' = Some (b, ty') -> x' = x).

Lemma env_new_unchanged: forall (P: block -> Z -> Prop) m e mc mc',
  env_new m e mc -> Mem.unchanged_on P mc mc' ->
  (forall x b ty o, e ! x = Some (b, ty) -> P b o) -> env_new m e mc'.
Proof.
  intros P m e mc mc' N U HP x b ty E. destruct (N x b ty E) as (NV & V & R & INJ).
  split; [exact NV|]. split; [exact (Mem.valid_block_unchanged_on _ _ _ _ U V)|].
  split; [|exact INJ].
  intros o RO. eapply Mem.perm_unchanged_on; [exact U | exact (HP x b ty o E) | exact (R o RO)].
Qed.

Lemma env_new_store: forall m e mc chunk b ofs v mc',
  env_new m e mc -> Mem.store chunk mc b ofs v = Some mc' -> env_new m e mc'.
Proof.
  intros m e mc chunk b ofs v mc' N S x b0 ty E. destruct (N x b0 ty E) as (NV & V & R & INJ).
  split; [exact NV|]. split; [exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ V)|].
  split; [|exact INJ].
  intros o RO. exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _ (R o RO)).
Qed.

Lemma env_new_alloc: forall mo e m x ty m1 b1,
  env_new mo e m -> Ple (Mem.nextblock mo) (Mem.nextblock m) ->
  Mem.alloc m 0 (sizeof ge ty) = (m1, b1) ->
  env_new mo (PTree.set x (b1, ty) e) m1.
Proof.
  intros mo e m x ty m1 b1 N P A y b t E.
  assert (FR: ~ Mem.valid_block m b1) by exact (Mem.fresh_block_alloc _ _ _ _ _ A).
  destruct (peq y x) as [->|NE]; [rewrite PTree.gss in E | rewrite PTree.gso in E by exact NE].
  - injection E as <- <-. split; [|split; [|split]].
    + rewrite (Mem.alloc_result _ _ _ _ _ A). unfold Mem.valid_block. extlia.
    + exact (Mem.valid_new_block _ _ _ _ _ A).
    + intros o RO. exact (Mem.perm_alloc_2 _ _ _ _ _ A o Cur RO).
    + intros y' t' E'. destruct (peq y' x) as [->|NE']; [reflexivity|].
      rewrite PTree.gso in E' by exact NE'.
      destruct (N _ _ _ E') as (_ & V & _). contradiction.
  - destruct (N _ _ _ E) as (NV & V & RP & INJ). split; [exact NV|].
    split; [exact (Mem.valid_block_alloc _ _ _ _ _ A _ V)|]. split.
    + intros o RO. exact (Mem.perm_alloc_1 _ _ _ _ _ A _ _ _ _ (RP o RO)).
    + intros y' t' E'. destruct (peq y' x) as [->|NE'].
      * rewrite PTree.gss in E'. injection E' as E1 _. subst b. contradiction.
      * rewrite PTree.gso in E' by exact NE'. exact (INJ _ _ E').
Qed.

(** The entry's allocation: one new block per parameter. *)
Lemma alloc_frame: forall mo ps e m,
  env_new mo e m -> Mem.unchanged_on (fun b _ => Mem.valid_block mo b) mo m ->
  (forall x, In x (var_names ps) -> e ! x = None) -> list_norepet (var_names ps) ->
  exists e' m', alloc_variables ge e m ps e' m' /\ env_new mo e' m' /\
    Mem.unchanged_on (fun b _ => Mem.valid_block mo b) mo m' /\
    (forall x, ~ In x (var_names ps) -> e' ! x = e ! x) /\
    (forall x ty, In (x, ty) ps -> exists b, e' ! x = Some (b, ty)).
Proof.
  intros mo ps. induction ps as [|[x ty] ps IH]; intros e m N U NO NR.
  - exists e, m. split; [constructor|]. split; [exact N|]. split; [exact U|].
    split; [intros; reflexivity | intros x ty []].
  - change (list_norepet (x :: var_names ps)) in NR.
    assert (NI: ~ In x (var_names ps)) by (inversion NR; assumption).
    assert (NR0: list_norepet (var_names ps)) by (inversion NR; assumption).
    destruct (Mem.alloc m 0 (sizeof ge ty)) as [m1 b1] eqn:A.
    assert (U1: Mem.unchanged_on (fun b _ => Mem.valid_block mo b) mo m1).
    { eapply Mem.unchanged_on_trans; [exact U | eapply Mem.alloc_unchanged_on; exact A]. }
    assert (N1: env_new mo (PTree.set x (b1, ty) e) m1)
      by (eapply env_new_alloc; [exact N | exact (Mem.unchanged_on_nextblock _ _ _ U) | exact A]).
    assert (NO1: forall y, In y (var_names ps) -> (PTree.set x (b1, ty) e) ! y = None).
    { intros y Y. rewrite PTree.gso by (intros ->; exact (NI Y)). apply NO. right. exact Y. }
    destruct (IH _ _ N1 U1 NO1 NR0) as (e' & m' & AV & N' & U' & OUT & IN').
    exists e', m'. split; [econstructor; [exact A | exact AV]|]. split; [exact N'|].
    split; [exact U'|]. split.
    + intros y Y. rewrite OUT by (intros Y'; apply Y; right; exact Y').
      rewrite PTree.gso; [reflexivity|]. intros ->. apply Y. left. reflexivity.
    + intros y t [E|E].
      * injection E as <- <-. exists b1. rewrite OUT by exact NI. apply PTree.gss.
      * exact (IN' y t E).
Qed.

(** The entry's stores: each argument, normalized at its parameter's type, in its block. *)
Lemma bind_new: forall mo e ps vargs mc,
  env_new mo e mc -> list_norepet (var_names ps) ->
  (forall x ty, In (x, ty) ps -> exists b, e ! x = Some (b, ty)) ->
  list_forall2 (fun p v => val_casted v (snd p) /\ exists chunk, access_mode (snd p) = By_value chunk)
    ps vargs ->
  exists mc', bind_parameters ge e mc ps vargs mc' /\ env_new mo e mc' /\
    Mem.unchanged_on (fun b _ => forall x ty, In (x, ty) ps -> e ! x <> Some (b, ty)) mc mc' /\
    list_forall2 (fun p v => exists b, e ! (fst p) = Some (b, snd p) /\
      forall chunk, access_mode (snd p) = By_value chunk -> Mem.load chunk mc' b 0 = Some v) ps vargs.
Proof.
  intros mo e ps. induction ps as [|[x ty] ps IH]; intros vargs mc N NR IN C.
  - inv C. exists mc. split; [constructor|]. split; [exact N|].
    split; [apply Mem.unchanged_on_refl | constructor].
  - destruct vargs as [|v vl]; [inv C|]. apply forall2_cons_inv in C. destruct C as [(VC & chunk & A) C].
    cbn [snd] in VC, A.
    change (list_norepet (x :: var_names ps)) in NR.
    assert (NI: ~ In x (var_names ps)) by (inversion NR; assumption).
    assert (NR0: list_norepet (var_names ps)) by (inversion NR; assumption).
    destruct (IN x ty (or_introl eq_refl)) as (b & E).
    destruct (N x b ty E) as (NV & V & RP & INJ).
    assert (VA: Mem.valid_access mc chunk b 0 Writable).
    { split.
      - intros o RO. eapply Mem.perm_implies; [apply RP | constructor].
        rewrite <- (by_value_size ge ty chunk A). lia.
      - apply Z.divide_0_r. }
    destruct (Mem.valid_access_store _ _ _ _ v VA) as [mc1 S].
    destruct (IH vl mc1 (env_new_store _ _ _ _ _ _ _ _ N S) NR0 (fun y t I => IN y t (or_intror I)) C)
      as (mc' & BP & N' & U' & L').
    exists mc'. split; [|split; [exact N'|split]].
    + econstructor; [exact E | eapply assign_loc_value; [exact A |] | exact BP].
      apply storev_ptr_intro; rewrite Ptrofs.unsigned_zero; [apply chunk_le_modulus | exact S].
    + eapply Mem.unchanged_on_trans.
      * eapply Mem.store_unchanged_on; [exact S|]. intros i _ Q. exact (Q x ty (or_introl eq_refl) E).
      * eapply Mem.unchanged_on_implies; [exact U'|]. intros b0 o Q _ y t I. exact (Q y t (or_intror I)).
    + constructor; [|exact L'].
      exists b. split; [exact E|]. intros chunk' A'. cbn [snd] in A'. rewrite A in A'. injection A' as <-.
      eapply Mem.load_unchanged_on; [exact U' | |].
      * intros i _ y t I EY. apply NI.
        rewrite (INJ y t EY) in I. exact (in_var_names _ _ _ I).
      * rewrite (Mem.load_store_same _ _ _ _ _ _ S).
           rewrite (casted_load_result _ _ _ VC A). reflexivity.
Qed.

(** The parameters' blocks in the memory [mc] at a point of the body: the frame [env_new], no
    other variable, and each parameter's block holds its argument. *)
Definition frame (m: mem) (e: env) (ps: list (ident * type)) (vargs: list val) (mc: mem) : Prop :=
  env_new m e mc /\ (forall x, ~ In x (var_names ps) -> e ! x = None) /\
  list_forall2 (fun p v => exists b, e ! (fst p) = Some (b, snd p) /\
    forall chunk, access_mode (snd p) = By_value chunk -> Mem.load chunk mc b 0 = Some v) ps vargs.

(** A call keeps the frame: it keeps the blocks valid before it. *)
Lemma frame_call: forall m e ps vargs mc mc',
  frame m e ps vargs mc -> Mem.unchanged_on (fun b _ => Mem.valid_block mc b) mc mc' ->
  frame m e ps vargs mc'.
Proof.
  intros m e ps vargs mc mc' (N & NO & L) U.
  assert (HP: forall x b ty (o: Z), e ! x = Some (b, ty) -> Mem.valid_block mc b)
    by (intros x b ty o E; exact (proj1 (proj2 (N x b ty E)))).
  split; [exact (env_new_unchanged _ _ _ _ _ N U HP)|]. split; [exact NO|].
  eapply list_forall2_imply; [exact L|]. intros p v _ _ (b & E & LD). exists b. split; [exact E|].
  intros chunk A. eapply Mem.load_unchanged_on; [exact U | | exact (LD chunk A)].
  intros i _. exact (HP _ _ _ i E).
Qed.

Lemma entry1_frame: forall f vargs m, fn_vars f = nil -> list_norepet (var_names (fn_params f)) ->
  list_forall2 (fun p v => val_casted v (snd p) /\ exists chunk, access_mode (snd p) = By_value chunk)
    (fn_params f) vargs ->
  exists e m1, function_entry1 ge f vargs m e (create_undef_temps (fn_temps f)) m1 /\
    frame m e (fn_params f) vargs m1 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m1.
Proof.
  intros f vargs m V NR C.
  assert (N0: env_new m empty_env m).
  { intros x b ty E. unfold empty_env in E. rewrite PTree.gempty in E. discriminate. }
  assert (NO0: forall x, In x (var_names (fn_params f)) -> empty_env ! x = None).
  { intros x _. unfold empty_env. apply PTree.gempty. }
  destruct (alloc_frame m (fn_params f) empty_env m N0 (Mem.unchanged_on_refl _ m) NO0 NR)
    as (e & m0 & AV & N & U & OUT & IN).
  destruct (bind_new m e (fn_params f) vargs m0 N NR IN C) as (m1 & BP & N1 & U1 & L).
  exists e, m1. split; [|split].
  - econstructor.
    + rewrite V. change (var_names nil) with (@nil ident). rewrite app_nil_r. exact NR.
    + rewrite V, app_nil_r. exact AV.
    + exact BP.
    + reflexivity.
  - split; [exact N1|]. split; [|exact L].
    intros x NI. rewrite (OUT x NI). unfold empty_env. apply PTree.gempty.
  - eapply Mem.unchanged_on_trans; [exact U|].
    eapply Mem.unchanged_on_implies; [exact U1|].
    intros b o VB _ x ty _ E. exact (proj1 (N x b ty E) VB).
Qed.

(** A blockfree of the frame keeps the blocks of [m]. *)
Lemma free_bindings: forall m l mc,
  (forall x b ty, In (x, (b, ty)) l -> ~ Mem.valid_block m b /\ Mem.range_perm mc b 0 (sizeof ge ty) Cur Freeable) ->
  list_norepet (map fst l) ->
  (forall x b ty x' ty', In (x, (b, ty)) l -> In (x', (b, ty')) l -> x' = x) ->
  exists mc', Mem.free_list mc (map (block_of_binding ge) l) = Some mc' /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) mc mc'.
Proof.
  intros m l. induction l as [|[x [b ty]] l IH]; intros mc H NR INJ.
  - exists mc. split; [reflexivity | apply Mem.unchanged_on_refl].
  - cbn [map fst] in NR.
    assert (NI: ~ In x (map fst l)) by (inversion NR; assumption).
    assert (NR0: list_norepet (map fst l)) by (inversion NR; assumption).
    destruct (H x b ty (or_introl eq_refl)) as (NV & RP).
    destruct (Mem.range_perm_free _ _ _ _ RP) as [m1 F1].
    assert (H1: forall x' b' ty', In (x', (b', ty')) l ->
      ~ Mem.valid_block m b' /\ Mem.range_perm m1 b' 0 (sizeof ge ty') Cur Freeable).
    { intros x' b' ty' I. destruct (H x' b' ty' (or_intror I)) as (NV' & RP'). split; [exact NV'|].
      intros o RO. eapply Mem.perm_free_1; [exact F1 | | exact (RP' o RO)].
      left. intros EB. subst b'. apply NI.
      pose proof (INJ x b ty x' ty' (or_introl eq_refl) (or_intror I)) as EQ. subst x'.
      change x with (fst (x, (b, ty'))). apply in_map. exact I. }
    destruct (IH m1 H1 NR0 (fun x1 b1 t1 x2 t2 I1 I2 => INJ x1 b1 t1 x2 t2 (or_intror I1) (or_intror I2)))
      as (mc' & FL & U).
    exists mc'. split.
    + cbn [map block_of_binding Mem.free_list]. rewrite F1. exact FL.
    + eapply Mem.unchanged_on_trans; [|exact U].
      eapply Mem.free_unchanged_on; [exact F1|]. intros i _ VB. exact (NV VB).
Qed.

Lemma blocks_of_env_new: forall m e mc, env_new m e mc ->
  exists mc', Mem.free_list mc (blocks_of_env ge e) = Some mc' /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) mc mc'.
Proof.
  intros m e mc N. unfold blocks_of_env. apply free_bindings.
  - intros x b ty I. destruct (N x b ty (PTree.elements_complete _ _ _ I)) as (NV & _ & RP & _).
    split; assumption.
  - apply PTree.elements_keys_norepet.
  - intros x b ty x' ty' I1 I2.
    destruct (N x b ty (PTree.elements_complete _ _ _ I1)) as (_ & _ & _ & INJ).
    exact (INJ x' ty' (PTree.elements_complete _ _ _ I2)).
Qed.

(** * Runs under [function_entry1] *)

(** A function without variables runs from its call to [Returnstate v] when its body runs, at
    the frame of its parameters, to a statement that returns [v] after the free of the frame;
    the memory at the return agrees with [X] on the blocks of the memory at the call when the
    memory at that statement does. *)
Lemma entry1_run: forall f vargs k m v X,
  fn_vars f = nil -> list_norepet (var_names (fn_params f)) ->
  list_forall2 (fun p v => val_casted v (snd p) /\ exists chunk, access_mode (snd p) = By_value chunk)
    (fn_params f) vargs ->
  (forall e m1, frame m e (fn_params f) vargs m1 -> Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m1 ->
    exists s le m3, star (stepf function_entry1) ge
      (State f (fn_body f) k e (create_undef_temps (fn_temps f)) m1) E0 (State f s k e le m3) /\
      env_new m e m3 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) X m3 /\
      forall m4, Mem.free_list m3 (blocks_of_env ge e) = Some m4 ->
        stepf function_entry1 ge (State f s k e le m3) E0 (Returnstate v k m4)) ->
  exists m4, star (stepf function_entry1) ge (Callstate (Internal f) vargs k m) E0 (Returnstate v k m4) /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) X m4.
Proof.
  intros f vargs k m v X V NR C RUN.
  destruct (entry1_frame f vargs m V NR C) as (e & m1 & FE & FR & U1).
  destruct (RUN e m1 FR U1) as (s & le & m3 & ST & N3 & U3 & FIN).
  destruct (blocks_of_env_new m e m3 N3) as (m4 & FL & U4).
  exists m4. split.
  - eapply star_left. { eapply step_internal_function. exact FE. }
    eapply star_right. { exact ST. } { exact (FIN m4 FL). }
    all: traceEq.
  - eapply Mem.unchanged_on_trans; [exact U3 | exact U4].
Qed.

Lemma return1_step: forall f a k e le m v v' m',
  is_call_cont k -> eval_expr ge e le m a v -> sem_cast v (typeof a) (fn_return f) m = Some v' ->
  Mem.free_list m (blocks_of_env ge e) = Some m' ->
  stepf function_entry1 ge (State f (Sreturn (Some a)) k e le m) E0 (Returnstate v' k m').
Proof.
  intros f a k e le m v v' m' CC E C FL.
  assert (CK: call_cont k = k) by (destruct k; simpl in CC; tauto).
  rewrite <- CK at 2. eapply step_return_1; eauto.
Qed.

(** [h] runs from every call on arguments [vargs] to [Returnstate v] when [R vargs v], with no
    event, and keeps the blocks valid at the call. *)
Definition runs1 (h: function) (R: list val -> val -> Prop) : Prop :=
  forall vargs v k m, R vargs v -> is_call_cont k ->
  exists m', star (stepf function_entry1) ge (Callstate (Internal h) vargs k m) E0 (Returnstate v k m') /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m'.

(** The internal function at [g] has type [tyf] and runs as [R]. *)
Definition callee1 (g: ident) (tyf: type) (R: list val -> val -> Prop) : Prop :=
  exists b h, Genv.find_symbol ge g = Some b /\ Genv.find_funct_ptr ge b = Some (Internal h) /\
    type_of_function h = tyf /\ runs1 h R.

Lemma call1_star: forall f optid g tyf targs tres cc args e le m b h vargs v m' k,
  Genv.find_symbol ge g = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  tyf = type_of_function h -> classify_fun tyf = fun_case_f targs tres cc -> e ! g = None ->
  eval_exprlist ge e le m args targs vargs ->
  star (stepf function_entry1) ge (Callstate (Internal h) vargs (Kcall optid f e le k) m) E0
    (Returnstate v (Kcall optid f e le k) m') ->
  star (stepf function_entry1) ge (State f (Scall optid (Evar g tyf) args) k e le m) E0
    (State f Sskip k e (set_opttemp optid v le) m').
Proof.
  intros until k. intros S F T C EN A RUN.
  eapply star_left.
  { eapply step_call.
    - exact C.
    - eapply eval_Elvalue. { apply eval_Evar_global; [exact EN | exact S]. }
      apply deref_loc_reference. subst tyf. reflexivity.
    - exact A.
    - simpl. rewrite F. reflexivity.
    - simpl. subst tyf. unfold type_of_function in *. simpl in C. congruence. }
  eapply star_trans. { exact RUN. }
  apply star_one. apply step_returnstate.
  all: traceEq.
Qed.

Lemma call1_run: forall f optid g tyf targs tres cc args e le m vargs v k R,
  callee1 g tyf R -> classify_fun tyf = fun_case_f targs tres cc -> e ! g = None ->
  eval_exprlist ge e le m args targs vargs -> R vargs v ->
  exists m', star (stepf function_entry1) ge (State f (Scall optid (Evar g tyf) args) k e le m) E0
    (State f Sskip k e (set_opttemp optid v le) m') /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m'.
Proof.
  intros until R. intros (b & h & S & F & T & RN) C EN A RV.
  destruct (RN vargs v (Kcall optid f e le k) m RV I) as (m' & ST & U).
  exists m'. split; [|exact U].
  eapply call1_star; [exact S | exact F | symmetry; exact T | exact C | exact EN | exact A | exact ST].
Qed.

Lemma eval_param: forall e le mc x ty b chunk v,
  e ! x = Some (b, ty) -> access_mode ty = By_value chunk -> Mem.load chunk mc b 0 = Some v ->
  eval_expr ge e le mc (Evar x ty) v.
Proof.
  intros e le mc x ty b chunk v E A L. eapply eval_Elvalue; [apply eval_Evar_local; exact E|].
  eapply deref_loc_value; [exact A |].
  apply loadv_ptr_intro; rewrite Ptrofs.unsigned_zero; [apply chunk_le_modulus | exact L].
Qed.

(** The last assignment of a setter body at a memory [mc] that agrees with [m] on [m]'s
    blocks, where [assign_loc] at [m] gives [m']. *)
Lemma assign1_end: forall f a rhs k e le mc m b ofs bf x m',
  env_new m e mc -> Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mc ->
  is_call_cont k -> access_mode (typeof a) <> By_copy ->
  eval_lvalue ge e le mc a b ofs bf -> eval_expr ge e le mc rhs x ->
  sem_cast x (typeof rhs) (typeof a) mc = Some x ->
  assign_loc ge (typeof a) m b ofs bf x m' ->
  exists le' m3, star (stepf function_entry1) ge (State f (Sassign a rhs) k e le mc) E0
      (State f Sskip k e le' m3) /\
    env_new m e m3 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m' m3 /\
    forall m4, Mem.free_list m3 (blocks_of_env ge e) = Some m4 ->
      stepf function_entry1 ge (State f Sskip k e le' m3) E0 (Returnstate Vundef k m4).
Proof.
  intros until m'. intros N U CC NC LV E C AL.
  destruct (assign_loc_kept _ _ _ _ _ _ _ _ _ NC U AL) as (m3 & AL3 & U1 & U2).
  exists le, m3. split; [|split; [|split]].
  - apply star_one. eapply step_assign; eauto.
  - eapply env_new_unchanged; [exact N | exact U2 |].
    intros y b0 ty o EB. exact (proj1 (N y b0 ty EB)).
  - eapply Mem.unchanged_on_implies; [exact U1 |]. intros b0 o _ V0. exact V0.
  - intros m4 FL. apply step_skip_call; assumption.
Qed.

(** A call then the last assignment. *)
Lemma seq_call_assign1: forall f optid g tyf targs tres cc args a rhs k e le m mc vargs vr R x m',
  callee1 g tyf R -> classify_fun tyf = fun_case_f targs tres cc -> e ! g = None ->
  eval_exprlist ge e le mc args targs vargs -> R vargs vr ->
  env_new m e mc -> Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mc ->
  is_call_cont k -> access_mode (typeof a) <> By_copy ->
  (forall mc', Mem.unchanged_on (fun b _ => Mem.valid_block mc b) mc mc' ->
    exists b ofs bf, eval_lvalue ge e (set_opttemp optid vr le) mc' a b ofs bf /\
      eval_expr ge e (set_opttemp optid vr le) mc' rhs x /\
      sem_cast x (typeof rhs) (typeof a) mc' = Some x /\ assign_loc ge (typeof a) m b ofs bf x m') ->
  exists le' m3, star (stepf function_entry1) ge
      (State f (Ssequence (Scall optid (Evar g tyf) args) (Sassign a rhs)) k e le mc) E0
      (State f Sskip k e le' m3) /\
    env_new m e m3 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m' m3 /\
    forall m4, Mem.free_list m3 (blocks_of_env ge e) = Some m4 ->
      stepf function_entry1 ge (State f Sskip k e le' m3) E0 (Returnstate Vundef k m4).
Proof.
  intros until m'. intros CE C EN A RV N U CC NC AFTER.
  destruct (call1_run f optid g tyf targs tres cc args e le mc vargs vr (Kseq (Sassign a rhs) k) R
    CE C EN A RV) as (mc' & ST & U').
  destruct (AFTER mc' U') as (b & ofs & bf & LV & E & C' & AL).
  assert (N': env_new m e mc').
  { eapply env_new_unchanged; [exact N | exact U' |].
    intros y b0 ty o EB. exact (proj1 (proj2 (N y b0 ty EB))). }
  assert (U'': Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mc').
  { eapply Mem.unchanged_on_trans; [exact U |]. eapply Mem.unchanged_on_implies; [exact U' |].
    intros b0 o _ V0. exact V0. }
  destruct (assign1_end f a rhs k e (set_opttemp optid vr le) mc' m b ofs bf x m' N' U'' CC NC LV E C' AL)
    as (le' & m3 & ST' & N3 & U3 & FIN).
  exists le', m3. split; [|split; [exact N3 | split; [exact U3 | exact FIN]]].
  eapply star_left. { apply step_seq. }
  eapply star_trans. { exact ST. }
  eapply star_left. { apply step_skip_seq. }
  exact ST'.
  all: traceEq.
Qed.

(** A call then a return. *)
Lemma seq_call_return1: forall f optid g tyf targs tres cc args a k e le m mc vargs vr R v v',
  callee1 g tyf R -> classify_fun tyf = fun_case_f targs tres cc -> e ! g = None ->
  eval_exprlist ge e le mc args targs vargs -> R vargs vr ->
  env_new m e mc -> Mem.unchanged_on (fun b _ => Mem.valid_block m b) m mc -> is_call_cont k ->
  (forall mc', Mem.unchanged_on (fun b _ => Mem.valid_block mc b) mc mc' ->
    eval_expr ge e (set_opttemp optid vr le) mc' a v /\ sem_cast v (typeof a) (fn_return f) mc' = Some v') ->
  exists s le' m3, star (stepf function_entry1) ge
      (State f (Ssequence (Scall optid (Evar g tyf) args) (Sreturn (Some a))) k e le mc) E0
      (State f s k e le' m3) /\
    env_new m e m3 /\ Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m3 /\
    forall m4, Mem.free_list m3 (blocks_of_env ge e) = Some m4 ->
      stepf function_entry1 ge (State f s k e le' m3) E0 (Returnstate v' k m4).
Proof.
  intros until v'. intros CE C EN A RV N U CC AFTER.
  destruct (call1_run f optid g tyf targs tres cc args e le mc vargs vr (Kseq (Sreturn (Some a)) k) R
    CE C EN A RV) as (mc' & ST & U').
  destruct (AFTER mc' U') as (E & C').
  exists (Sreturn (Some a)), (set_opttemp optid vr le), mc'. split; [|split; [|split]].
  - eapply star_left. { apply step_seq. } eapply star_trans. { exact ST. }
    apply star_one. apply step_skip_seq. all: traceEq.
  - eapply env_new_unchanged; [exact N | exact U' |].
    intros y b0 ty o EB. exact (proj1 (proj2 (N y b0 ty EB))).
  - eapply Mem.unchanged_on_trans; [exact U |]. eapply Mem.unchanged_on_implies; [exact U' |].
    intros b0 o _ V0. exact V0.
  - intros m4 FL. eapply return1_step; [exact CC | exact E | exact C' | exact FL].
Qed.

(** The parameters' values at a point of the body, from the frame. *)
Ltac params F :=
  let L := fresh "L" in
  pose proof F as (_ & _ & L);
  repeat (let P := fresh "P" in apply forall2_cons_inv in L; destruct L as [P L];
          destruct P as (? & ? & ?));
  cbn [fst snd] in *.

Ltac ld := match goal with
  H: forall chunk, access_mode _ = By_value chunk -> Mem.load chunk ?M ?B 0 = Some _
  |- Mem.load _ ?M ?B 0 = Some _ => apply H; first [reflexivity | eassumption] end.

Ltac ev1 := repeat match goal with
  | |- eval_expr _ _ _ _ (Evar _ _) _ => eapply eval_param; [eassumption | first [reflexivity | eassumption] | ld]
  | |- eval_expr _ _ _ _ (Etempvar _ _) _ => eapply eval_Etempvar; tmp
  | |- eval_expr _ _ _ _ (Ecast _ _) _ => eapply eval_Ecast
  | |- eval_expr _ _ _ _ (Ebinop _ _ _ _) _ => eapply eval_Ebinop
  | |- eval_exprlist _ _ _ _ nil _ _ => constructor
  | |- eval_exprlist _ _ _ _ (_ :: _) _ _ => eapply eval_Econs
  | |- _ = Some _ => reflexivity
  end.

Ltac norepet := simpl; repeat constructor; simpl; intuition congruence.

(** * The callees *)

Theorem to_ctor1_runs: forall o obj cobj, runs1 (to_ctor1_fn o obj cobj) same1.
Proof.
  intros o obj cobj vargs v k m (b & ofs & -> & ->) CC.
  apply (entry1_run (to_ctor1_fn o obj cobj) _ k m _ m).
  - reflexivity.
  - norepet.
  - simpl. constructor; [split; [constructor | eexists; reflexivity] | constructor].
  - intros e m1 F U1. pose proof F as (N & _ & _).
    exists (fn_body (to_ctor1_fn o obj cobj)), (create_undef_temps (fn_temps (to_ctor1_fn o obj cobj))), m1.
    split; [apply star_refl|]. split; [exact N|]. split; [exact U1|].
    intros m4 FL. params F. eapply return1_step; [exact CC | | | exact FL].
    + ev1.
    + reflexivity.
Qed.

Theorem obj_cptr1_runs: forall o t1 obj cobj hdr objs tc,
  tc <> o -> objs <> hdr -> ctor_layout ge obj cobj hdr objs ->
  callee1 tc (Tfunction (tobj obj :: nil) (tptr (Tstruct cobj noattr)) cc_default) same1 ->
  runs1 (obj_cptr1_fn o t1 obj cobj objs tc) objs1.
Proof.
  intros o t1 obj cobj hdr objs tc D NH (co & cco & CO & SZ & CCO & MS) TC vargs v k m
    (bb & ofs & -> & ->) CC.
  apply (entry1_run (obj_cptr1_fn o t1 obj cobj objs tc) _ k m _ m).
  - reflexivity.
  - norepet.
  - simpl. constructor; [split; [constructor | eexists; reflexivity] | constructor].
  - intros e m1 F U1. pose proof F as (N & NO & _).
    eapply seq_call_return1 with (R := same1) (vr := Vptr bb ofs).
    + exact TC.
    + reflexivity.
    + apply NO. simpl. intuition congruence.
    + params F. ev1.
    + exists bb, ofs. split; reflexivity.
    + exact N.
    + exact U1.
    + exact CC.
    + intros mc' U'. split.
      * eapply eval_Elvalue.
        -- eapply eval_Efield_struct.
           ++ eapply eval_Elvalue. { apply eval_Ederef. eapply eval_Etempvar. apply PTree.gss. }
              apply deref_loc_copy. reflexivity.
           ++ reflexivity.
           ++ exact CCO.
           ++ rewrite MS. eapply objs_offset; eauto.
        -- apply deref_loc_reference. reflexivity.
      * reflexivity.
Qed.

(** * The nine setters *)

(** THE SETTER RUN UNDER [function_entry1]: on [set_args s (Vptr b o) i x] with [x] a value of
    the setter's parameter type, where the Clight assignment of [x] at [set_type s],
    [set_bf s] and [o + set_ofs s i] in [m] gives [m'], [f] runs from the call to
    [Returnstate Vundef] with no event, into a memory [m''] that agrees with [m'] on the
    blocks of [m]. *)
Definition setter_runs1 (s: setter) (f: function) : Prop :=
  forall b ofs n x k m m', val_casted x (set_vty s) ->
  assign_loc (genv_cenv ge) (set_type s) m b (Ptrofs.add ofs (set_ofs s n)) (set_bf s) x m' ->
  is_call_cont k ->
  exists m'', star (stepf function_entry1) ge (Callstate (Internal f) (set_args s (Vptr b ofs) n x) k m)
      E0 (Returnstate Vundef k m'') /\
    Mem.unchanged_on (fun b' _ => Mem.valid_block m b') m' m''.

(** THE GENERIC SETTER THEOREM UNDER [function_entry1] (step 2): for every setter [s] of
    [lean_setters], its body before SimplLocals [setter1_fn s] runs as [setter_runs1 s], given
    lean.h's composites and the callees [lean_ctor_obj_cptr] and [lean_to_closure] as
    [callee1].  One theorem for the nine: the six scalar setters at their type, then
    [lean_ctor_set_usize], [lean_ctor_set_tag] and [lean_closure_set]; each is [entry1_run]
    with the body's last assignment at [assign1_end]. *)
Theorem setter1_runs: forall s, In s lean_setters ->
  forall o i v t1 obj cptr tc clo objs tag rc cs other hdr fn ar nf,
  o <> i -> o <> v -> i <> v -> cptr <> o -> cptr <> i -> cptr <> v -> tc <> o -> tc <> i -> tc <> v ->
  tag <> rc -> tag <> cs -> tag <> other -> obj_layout ge obj rc cs other tag ->
  objs <> hdr -> objs <> fn -> objs <> ar -> objs <> nf -> closure_layout ge obj clo hdr fn ar nf objs ->
  callee1 cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default) objs1 ->
  callee1 tc (Tfunction (tobj obj :: nil) (tptr (Tstruct clo noattr)) cc_default) same1 ->
  setter_runs1 s (setter1_fn s o i v t1 obj cptr tc clo objs tag).
Proof.
  intros s IN o i v t1 obj cptr tc clo objs tag rc cs other hdr fn ar nf D1 D2 D3 P1 P2 P3 C1 C2 C3
    T1 T2 T3 OL O1 O2 O3 O4 CL CP CT.
  (* The six scalar setters, at their type. *)
  assert (SCALAR: forall name ty chunk, access_mode ty = By_value chunk ->
    setter_runs1 (scalar_setter name ty) (set_scalar1_fn o i v t1 obj cptr ty)).
  { intros name ty chunk A bb ofs n x k m m' VC AL CC.
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last
      scalar_setter index_setter] in VC, AL |- *.
    apply (entry1_run (set_scalar1_fn o i v t1 obj cptr ty) _ k m Vundef m').
    - reflexivity.
    - norepet.
    - simpl. constructor; [split; [constructor | eexists; reflexivity] |].
      constructor; [split; [constructor; reflexivity | eexists; reflexivity] |].
      constructor; [split; [exact VC | eexists; exact A] | constructor].
    - intros e m1 F U1. pose proof F as (N & NO & _). exists Sskip.
      eapply seq_call_assign1 with (R := objs1)
        (vr := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))) (x := x).
      + exact CP.
      + reflexivity.
      + apply NO. simpl. intuition congruence.
      + params F. ev1.
      + exists bb, ofs. split; reflexivity.
      + exact N.
      + exact U1.
      + exact CC.
      + cbn [typeof]. rewrite A. discriminate.
      + intros mc' U'. params (frame_call _ _ _ _ _ _ F U').
        do 3 eexists. split; [|split; [|split]].
        * apply eval_Ederef. ev1.
        * ev1.
        * apply cast_val_casted. exact VC.
        * match goal with |- assign_loc _ _ _ _ ?a _ _ _ =>
            replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
              (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
          rewrite elem_addr, Z.mul_1_l. exact AL. }
  cbn [lean_setters In] in IN.
  destruct IN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]].
  1-6: eapply SCALAR; reflexivity.
  - (* lean_ctor_set_usize *)
    change (setter1_fn _ o i v t1 obj cptr tc clo objs tag) with (usize_set1_fn o i v t1 obj cptr).
    intros bb ofs n x k m m' VC AL CC.
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last index_setter]
      in VC, AL |- *.
    apply (entry1_run (usize_set1_fn o i v t1 obj cptr) _ k m Vundef m').
    + reflexivity.
    + norepet.
    + simpl. constructor; [split; [constructor | eexists; reflexivity] |].
      constructor; [split; [constructor; reflexivity | eexists; reflexivity] |].
      constructor; [split; [exact VC | eexists; reflexivity] | constructor].
    + intros e m1 F U1. pose proof F as (N & NO & _). exists Sskip.
      eapply seq_call_assign1 with (R := objs1)
        (vr := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))) (x := x).
      * exact CP.
      * reflexivity.
      * apply NO. simpl. intuition congruence.
      * params F. ev1.
      * exists bb, ofs. split; reflexivity.
      * exact N.
      * exact U1.
      * exact CC.
      * discriminate.
      * intros mc' U'. params (frame_call _ _ _ _ _ _ F U').
        do 3 eexists. split; [|split; [|split]].
        -- apply eval_Ederef. ev1.
        -- ev1.
        -- apply cast_val_casted. exact VC.
        -- match goal with |- assign_loc _ _ _ _ ?a _ _ _ =>
             replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
               (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
           rewrite elem_addr. exact AL.
  - (* lean_ctor_set_tag *)
    change (setter1_fn _ o i v t1 obj cptr tc clo objs tag) with (set_tag1_fn o v obj tag).
    intros bb ofs n x k m m' VC AL CC.
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last] in VC, AL |- *.
    destruct OL as (co & CO & MS).
    apply (entry1_run (set_tag1_fn o v obj tag) _ k m Vundef m').
    + reflexivity.
    + norepet.
    + simpl. constructor; [split; [constructor | eexists; reflexivity] |].
      constructor; [split; [exact VC | eexists; reflexivity] | constructor].
    + intros e m1 F U1. pose proof F as (N & _ & _). exists Sskip.
      params F.
      eapply assign1_end; [exact N | exact U1 | exact CC | discriminate | | | | exact AL].
      * eapply eval_Efield_struct.
        -- eapply eval_Elvalue. { apply eval_Ederef. ev1. }
           apply deref_loc_copy. reflexivity.
        -- reflexivity.
        -- exact CO.
        -- rewrite MS. apply tag_offset; assumption.
      * ev1.
      * inv VC. reflexivity.
  - (* lean_closure_set *)
    change (setter1_fn _ o i v t1 obj cptr tc clo objs tag) with (closure_set1_fn o i v t1 obj clo objs tc).
    intros bb ofs n x k m m' VC AL CC.
    cbv beta iota delta [set_args set_vty set_params set_type set_bf set_ofs last index_setter]
      in VC, AL |- *.
    destruct CL as (co & cco & CO & SZ & CCO & MS).
    apply (entry1_run (closure_set1_fn o i v t1 obj clo objs tc) _ k m Vundef m').
    + reflexivity.
    + norepet.
    + simpl. constructor; [split; [constructor | eexists; reflexivity] |].
      constructor; [split; [constructor; reflexivity | eexists; reflexivity] |].
      constructor; [split; [exact (ptr_val_casted _ _ _ _ _ VC) | eexists; reflexivity] | constructor].
    + intros e m1 F U1. pose proof F as (N & NO & _). exists Sskip.
      eapply seq_call_assign1 with (R := same1) (vr := Vptr bb ofs) (x := x).
      * exact CT.
      * reflexivity.
      * apply NO. simpl. intuition congruence.
      * params F. ev1.
      * exists bb, ofs. split; reflexivity.
      * exact N.
      * exact U1.
      * exact CC.
      * discriminate.
      * intros mc' U'. params (frame_call _ _ _ _ _ _ F U').
        do 3 eexists. split; [|split; [|split]].
        -- apply eval_Ederef. eapply eval_Ebinop.
           ++ eapply eval_Elvalue.
              ** eapply eval_Efield_struct.
                 { eapply eval_Elvalue. { apply eval_Ederef. eapply eval_Etempvar. apply PTree.gss. }
                   apply deref_loc_copy. reflexivity. }
                 { reflexivity. }
                 { exact CCO. }
                 { rewrite MS. eapply clo_objs_offset; eauto. }
              ** apply deref_loc_reference. reflexivity.
           ++ ev1.
           ++ reflexivity.
        -- ev1.
        -- apply cast_val_casted. exact (ptr_val_casted _ _ _ _ _ VC).
        -- match goal with |- assign_loc _ _ _ _ ?a _ _ _ =>
             replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_closure_object_m_objs_offset))
               (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
           rewrite elem_addr. eapply (assign_loc_retype _ _ (Tpointer Tvoid noattr));
             [reflexivity | discriminate | intros; discriminate | exact AL].
Qed.

(** THE INJECTION FORM: every injection [j] of a memory [m0] into the assignment's memory
    [m'] is one into the setter's memory [m''] ([inject_kept]).  At [j] the identity on the
    blocks of [m] ([Mem.flat_inj (Mem.nextblock m)], [m0 = m']) it is the injection of [m']
    into [m''] by the identity on [m]'s blocks, whenever [m'] injects into itself by it
    ([Mem.neutral_inject]: when every pointer stored in [m'] is to a block of [m]). *)
Corollary setter1_inject: forall s f, setter_runs1 s f ->
  forall b ofs n x k m m' j m0, val_casted x (set_vty s) ->
  assign_loc (genv_cenv ge) (set_type s) m b (Ptrofs.add ofs (set_ofs s n)) (set_bf s) x m' ->
  is_call_cont k -> Mem.inject j m0 m' ->
  exists m'', star (stepf function_entry1) ge (Callstate (Internal f) (set_args s (Vptr b ofs) n x) k m)
      E0 (Returnstate Vundef k m'') /\
    Mem.unchanged_on (fun b' _ => Mem.valid_block m b') m' m'' /\ Mem.inject j m0 m''.
Proof.
  intros s f R b ofs n x k m m' j m0 VC AL CC J.
  destruct (R b ofs n x k m m' VC AL CC) as (m'' & ST & U).
  exists m''. split; [exact ST|]. split; [exact U|].
  eapply inject_kept; [exact J|]. eapply Mem.unchanged_on_implies; [exact U|].
  intros b0 o V0 _. cbv beta in *. unfold Mem.valid_block in *.
  rewrite <- (SimplLocalsproof.assign_loc_nextblock _ _ _ _ _ _ _ _ AL). exact V0.
Qed.

End ENTRY1.

(** * At the callees' symbols *)

(** [f] at [g] is [callee1] at its type when [f] runs as [R]. *)
Lemma at_callee1: forall ge g f R, at_sym ge g f -> runs1 ge f R -> callee1 ge g (type_of_function f) R.
Proof.
  intros ge g f R (b & S & F) RN. exists b, f.
  split; [exact S | split; [exact F | split; [reflexivity | exact RN]]].
Qed.

(** [setter1_runs] with the callees [lean_to_ctor] (at [tc]), [lean_ctor_obj_cptr] (at [cptr])
    and [lean_to_closure] (at [tcl]) at their symbols of [ge], in the bodies above: no premise
    about their runs. *)
Theorem setters_run1: forall ge s, In s lean_setters ->
  forall o i v t1 o1 o2 o3 t2 obj cobj cptr tc tcl clo objs objs' tag rc cs other hdr hdr' fn ar nf,
  o <> i -> o <> v -> i <> v -> cptr <> o -> cptr <> i -> cptr <> v -> tcl <> o -> tcl <> i -> tcl <> v ->
  tc <> o2 -> tag <> rc -> tag <> cs -> tag <> other -> obj_layout ge obj rc cs other tag ->
  objs' <> hdr' -> ctor_layout ge obj cobj hdr' objs' ->
  objs <> hdr -> objs <> fn -> objs <> ar -> objs <> nf -> closure_layout ge obj clo hdr fn ar nf objs ->
  at_sym ge tc (to_ctor1_fn o1 obj cobj) -> at_sym ge cptr (obj_cptr1_fn o2 t2 obj cobj objs' tc) ->
  at_sym ge tcl (to_ctor1_fn o3 obj clo) ->
  setter_runs1 ge s (setter1_fn s o i v t1 obj cptr tcl clo objs tag).
Proof.
  intros ge s IN o i v t1 o1 o2 o3 t2 obj cobj cptr tc tcl clo objs objs' tag rc cs other hdr hdr' fn ar nf
    D1 D2 D3 P1 P2 P3 C1 C2 C3 C0 T1 T2 T3 OL H1 CTL O1 O2 O3 O4 CL ATC ACP ATL.
  assert (CP: callee1 ge cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default) objs1).
  { apply (at_callee1 ge cptr _ objs1 ACP).
    apply (obj_cptr1_runs ge o2 t2 obj cobj hdr' objs' tc C0 H1 CTL).
    apply (at_callee1 ge tc _ same1 ATC). apply to_ctor1_runs. }
  assert (CT: callee1 ge tcl (Tfunction (tobj obj :: nil) (tptr (Tstruct clo noattr)) cc_default) same1).
  { apply (at_callee1 ge tcl _ same1 ATL). apply to_ctor1_runs. }
  exact (setter1_runs ge s IN o i v t1 obj cptr tcl clo objs tag rc cs other hdr fn ar nf
    D1 D2 D3 P1 P2 P3 C1 C2 C3 T1 T2 T3 OL O1 O2 O3 O4 CL CP CT).
Qed.

(** * The check at a program before SimplLocals

    [setters_run1] assumes the bodies at the symbols.  [setters1_ok] checks them at a program
    [p], as one boolean: at each symbol of [l] the function of [p] is the setter's body before
    SimplLocals of this file ([setter1_fn]), at the callees' symbols the bodies of
    [setters_run1] ([to_ctor1_fn], [obj_cptr1_fn]), [p]'s composites are lean.h's, and the
    identifiers are distinct as [setters_run1] asks.  Computable at a closed [p]; compose/run.sh
    evaluates it at ccomp-cert's Clight export of Setters.c ([CheckSetters1.setters_export1_ok]),
    which is the program before SimplLocals. *)

(** The function at the symbol [id] of [p] is [g]. *)
Definition is_fn (p: program) (id: ident) (g: function) : bool :=
  match fn_at p id with Some f => fn_beq f g | None => false end.

Lemma is_fn_ok: forall p id g, is_fn p id g = true -> at_sym (globalenv p) id g.
Proof.
  intros p id g. unfold is_fn. destruct (fn_at p id) as [f|] eqn:A; [|intros E; discriminate E].
  intros E. apply fn_beq_ok in E. subst f. apply fn_at_ok. exact A.
Qed.

(** At [(id, i, v)]: the function at [id] of [p] is [s]'s body before SimplLocals, and it runs
    as [setter_runs1] states in [globalenv p]. *)
Definition setter1_at (p: program) (o t1 obj cptr tc clo objs tag: ident) (s: setter)
    (e: ident * ident * ident) : Prop :=
  let '(id, i, v) := e in
  at_sym (globalenv p) id (setter1_fn s o i v t1 obj cptr tc clo objs tag) /\
  setter_runs1 (globalenv p) s (setter1_fn s o i v t1 obj cptr tc clo objs tag).

(** At each pair of [ss] and [l]: the function at the symbol is the setter's body before
    SimplLocals, with the distinctness of the parameters and callees that [setters_run1] asks. *)
Fixpoint entries1_ok (p: program) (o t1 obj cptr tc clo objs tag: ident) (ss: list setter)
    (l: list (ident * ident * ident)) : bool :=
  match ss, l with
  | nil, nil => true
  | s :: ss', (id, i, v) :: l' =>
      is_fn p id (setter1_fn s o i v t1 obj cptr tc clo objs tag) &&
      neb o i && neb o v && neb i v && neb cptr o && neb cptr i && neb cptr v &&
      neb tc o && neb tc i && neb tc v && entries1_ok p o t1 obj cptr tc clo objs tag ss' l'
  | _, _ => false
  end.

Lemma entries1_ok_runs: forall p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc
    tctor po pt ss l,
  (forall s, In s ss -> In s lean_setters) ->
  tctor <> po -> tag <> rc -> tag <> cs -> tag <> other -> obj_layout (globalenv p) obj rc cs other tag ->
  objs <> chdr -> ctor_layout (globalenv p) obj cobj chdr objs ->
  objs <> hdr -> objs <> fn -> objs <> ar -> objs <> nf ->
  closure_layout (globalenv p) obj clo hdr fn ar nf objs ->
  at_sym (globalenv p) tctor (to_ctor1_fn po obj cobj) ->
  at_sym (globalenv p) cptr (obj_cptr1_fn po pt obj cobj objs tctor) ->
  at_sym (globalenv p) tc (to_ctor1_fn po obj clo) ->
  entries1_ok p o t1 obj cptr tc clo objs tag ss l = true ->
  Forall2 (setter1_at p o t1 obj cptr tc clo objs tag) ss l.
Proof.
  intros p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt ss.
  induction ss as [|s ss IH]; intros [|[[id i] v] l] IN C0 T1 T2 T3 OL H1 CTL O1 O2 O3 O4 CL ATC ACP ATL E;
    cbn [entries1_ok] in E; try discriminate E.
  - constructor.
  - apply andb_prop in E as [E R]. apply andb_prop in E as [E N9]. apply andb_prop in E as [E N8].
    apply andb_prop in E as [E N7]. apply andb_prop in E as [E N6]. apply andb_prop in E as [E N5].
    apply andb_prop in E as [E N4]. apply andb_prop in E as [E N3]. apply andb_prop in E as [E N2].
    apply andb_prop in E as [F N1].
    constructor.
    + cbv beta iota delta [setter1_at]. split; [apply is_fn_ok; exact F|].
      exact (setters_run1 (globalenv p) s (IN s (in_eq s ss)) o i v t1 po po po pt obj cobj
        cptr tctor tc clo objs objs tag rc cs other hdr chdr fn ar nf
        (neb_ok _ _ N1) (neb_ok _ _ N2) (neb_ok _ _ N3) (neb_ok _ _ N4) (neb_ok _ _ N5)
        (neb_ok _ _ N6) (neb_ok _ _ N7) (neb_ok _ _ N8) (neb_ok _ _ N9)
        C0 T1 T2 T3 OL H1 CTL O1 O2 O3 O4 CL ATC ACP ATL).
    + apply IH; try assumption. intros s' I. apply IN. apply in_cons. exact I.
Qed.

(** THE CHECK: at a program [p] before SimplLocals, the identifiers of [HelperSetters.setters_ok]
    (in its order: the setters' parameter [o] and temporary [t1]; the composites [obj], [cobj],
    [clo] and their fields; the callees [cptr] ([lean_ctor_obj_cptr]), [tc] ([lean_to_closure])
    and [tctor] ([lean_to_ctor]) with their parameter [po] and temporary [pt]), and the list [l]
    of the nine setters' symbols with their index and value parameters, in the order of
    [lean_setters]: the identifiers are distinct as [setters_run1] asks, [p]'s composites are
    lean.h's, and the function at each symbol is its body before SimplLocals of this file. *)
Definition setters1_ok (p: program)
    (o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt: ident)
    (l: list (ident * ident * ident)) : bool :=
  neb tag rc && neb tag cs && neb tag other && obj_layout_ok p obj rc cs other tag &&
  neb objs chdr && ctor_layout_ok p obj cobj chdr objs &&
  neb objs hdr && neb objs fn && neb objs ar && neb objs nf &&
  closure_layout_ok p obj clo hdr fn ar nf objs && neb tctor po &&
  is_fn p tctor (to_ctor1_fn po obj cobj) && is_fn p tc (to_ctor1_fn po obj clo) &&
  is_fn p cptr (obj_cptr1_fn po pt obj cobj objs tctor) &&
  entries1_ok p o t1 obj cptr tc clo objs tag lean_setters l.

(** THE RUNS WHERE THE CHECK HOLDS: at every program [p] and identifiers where [setters1_ok] is
    [true], each of the nine setters of [lean_setters] is, at its symbol of [l], its body before
    SimplLocals, and that body runs under [function_entry1] in [globalenv p] as [setter_runs1]
    states ([setters_run1] at [ge := globalenv p], its premises from the check). *)
Theorem setters1_ok_runs: forall p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc
    tctor po pt l,
  setters1_ok p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l = true ->
  Forall2 (setter1_at p o t1 obj cptr tc clo objs tag) lean_setters l.
Proof.
  intros p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l E.
  unfold setters1_ok in E.
  repeat match goal with H: _ && _ = true |- _ => apply andb_prop in H; destruct H end.
  apply (entries1_ok_runs p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt
    lean_setters l (fun s I => I));
    first [ apply neb_ok; assumption | apply obj_layout_ok_sound; assumption
          | apply ctor_layout_ok_sound; assumption | apply closure_layout_ok_sound; assumption
          | apply is_fn_ok; assumption | assumption ].
Qed.
