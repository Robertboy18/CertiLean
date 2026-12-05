(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The one table of approved externals, and the rows' tables generated from it

  [approved] is the one table of external functions with their contracts that the release
  route admits: [Transport.helper_rows], the three helpers [lean_alloc_ctor],
  [lean_box_uint32] and [lean_ctor_set], whose contracts the runtime's own lean.h bodies meet
  (ExportStage.v's [wrapof_t3_table]).  [lean_big_usize_to_nat] is not approved: its contract
  [FrontendTable.big_nat_spec] is a model for a non-vacuity theorem only, and [Transport.row_ok]
  pins an external's semantics from both sides, so its row would be a premise that the real
  runtime need not meet.

  A row's table is not written per row: [table_for A] is generated from [approved] at the row's
  list [A] of admitted externals (c5.sh and release.py: [adm := TransportCheck.reach_ext E_rn],
  every external and builtin reachable from the renamed export's [main]), the row of [approved]
  of each function of [A] in [A]'s order.  [covers A]: every function of [A] has a row in
  [approved]; then [map fst (table_for A) = A] ([table_for_fst]) and [table_for A] is a
  sublist of [approved] ([table_for_in]), so [FrontendEntry.table_ok approved] gives
  [FrontendEntry.table_ok (table_for A)] ([table_for_ok]).

  [entry_approved_compiled]: [FrontendEntry.entry_table_compiled] at [table_for A], whose one
  premise over CompCert's [external_functions_sem] is [FrontendEntry.table_ok approved], the
  same at every row; Box ([Entry.Runs]) and the compilation equation stay hypotheses.  At a row
  that calls no external ([A = nil]), [table_for nil = nil] and
  the row's theorem is [entry_table_compiled] at [nil], that is [FrontendEntry.entry_compiled]
  ([FrontendEntry.table_ok_nil], [FrontendEntry.entry_table_b_nil]): no premise over the
  external semantics at all.

  NON-VACUITY ([approved_satisfiable]): one semantics [es_approved] with CompCert's
  [extcall_properties] at every name and signature meets [table_ok approved] stated over it
  ([Satisfiable.table_ok_at], [Satisfiable.table_ok_at_use] at [external_functions_sem];
  Satisfiable.v is the one copy of the external-semantics rows [ext_sem], [row_at],
  [rename_at] and [table_ok_at] that this file and FrontendTable.v use).  This is satisfiability of
  the premise at [es_approved]; it does not establish [FrontendEntry.table_ok approved] at
  CompCert's fixed [external_functions_sem], which stays a premise, as does the separate
  stock-equation obligation.

  Compiled in compose/run.sh's main tree as [Bridge.FrontendApproved] (compose/frontend-approved.sh,
  after FrontendEntry.v, Satisfiable.v and CtorStore.v, whose [ctor_store_ok] [es_approved_ok]
  uses), its theorems in fail mode.  In frontend/c5.sh's row world (C5_APPROVED=1) it is compiled
  as [Frontend.FrontendApproved] after that world's own [Frontend.FrontendEntry],
  [Frontend.CtorStore] and [Frontend.Satisfiable], from a copy whose one line
  [From Bridge Require FrontendEntry CtorStore Satisfiable.] reads
  [From Frontend Require FrontendEntry CtorStore Satisfiable.] (both worlds have a
  [Bridge.FrontendEntry]; a short-name Require of it is an error there). *)

From Stdlib Require Import String List Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Behaviors Clight.
From compcert Require Errors Asm Compiler.
From Bridge Require Import LeanRuntimeContracts.
Require Bridge.EvalExpr Bridge.ImportStep.
From Frontend Require Internalize Tags Globals Transport Inject TransportCheck.
From Bridge Require FrontendEntry CtorStore Satisfiable.

(** ** The one table and the rows' tables *)

(** The approved externals with their contracts: the three helpers of [Transport.helper_rows]. *)
Definition approved : list (external_function * extcall_sem) := Frontend.Transport.helper_rows.

(** [r] is the row of [ef] ([external_function_eq]: the same kind, name and signature). *)
Definition row_is (ef : external_function) (r : external_function * extcall_sem) : bool :=
  if external_function_eq (fst r) ef then true else false.

(** The table of a row with admitted externals [A], generated from [approved]: for each function
    of [A], in [A]'s order, its row in [approved] (none when it has none). *)
Definition table_for (A : list external_function) : list (external_function * extcall_sem) :=
  flat_map (fun ef => match find (row_is ef) approved with Some r => r :: nil | None => nil end) A.

(** Every function of [A] has a row in [approved]. *)
Definition covers (A : list external_function) : bool :=
  forallb (fun ef => match find (row_is ef) approved with Some _ => true | None => false end) A.

Lemma table_for_fst A : covers A = true -> map fst (table_for A) = A.
Proof.
  unfold covers, table_for. induction A as [|a A IH]; intros H; [reflexivity|].
  cbn [forallb flat_map] in H |- *. apply andb_prop in H. destruct H as [H1 H2].
  revert H1. destruct (find (row_is a) approved) as [r|] eqn:F; intros H1; [|discriminate H1].
  destruct (find_some _ _ F) as [_ R]. unfold row_is in R.
  destruct (external_function_eq (fst r) a) as [E|_]; [|discriminate R].
  cbn [app map]. rewrite E, (IH H2). reflexivity.
Qed.

Lemma table_for_in A r : In r (table_for A) -> In r approved.
Proof.
  unfold table_for. intros I. apply in_flat_map in I. destruct I as (ef & _ & I).
  revert I. destruct (find (row_is ef) approved) as [r'|] eqn:F; intros I; [|destruct I].
  destruct I as [<- | []]. exact (proj1 (find_some _ _ F)).
Qed.

(** [FrontendEntry.table_ok] passes to every table whose rows are rows of the table. *)
Lemma table_ok_sub T T' : (forall r, In r T -> In r T') ->
  FrontendEntry.table_ok T' -> FrontendEntry.table_ok T.
Proof.
  intros S [R N]. split.
  - intros p q. apply Forall_forall. intros r I. exact (proj1 (Forall_forall _ _) (R p q) r (S r I)).
  - intros g se se' SR ef I.
    assert (I' : In ef (map fst T')).
    { cbv beta in I. apply in_map_iff in I. destruct I as (r & <- & I). apply in_map. exact (S r I). }
    exact (N g se se' SR ef I').
Qed.

(** The premise of every row's table is the one premise of [approved]. *)
Lemma table_for_ok A : FrontendEntry.table_ok approved -> FrontendEntry.table_ok (table_for A).
Proof. exact (table_ok_sub (table_for A) approved (table_for_in A)). Qed.

(** THE ROW FORM AT THE APPROVED TABLE: an entry [e] whose checks pass at its admitted
    externals [A] ([entry_compiled_at]'s three boolean checks at [A], as c5.sh's C5_ADM=1 form
    proves them at [adm]) with [covers A]: under [FrontendEntry.table_ok approved] (the one
    premise over [external_functions_sem]), Box of [Entry.Runs e] and the compilation equation,
    every assembly [tp] terminates with [E0] and [entry_word e] and has no other behaviour.
    [FrontendEntry.entry_table_compiled] at [table_for A] ([table_for_fst], [table_for_ok]). *)
Corollary entry_approved_compiled e (Eall Ern E : Clight.program) (mt m : list (ident * ident))
  (tp : Asm.program) (A : list external_function) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  FrontendEntry.entry_check_adm_b A e = true ->
  FrontendEntry.entry_chain_adm_b A e Eall = true ->
  Frontend.Tags.check_tags mt Eall Ern = true -> Frontend.Globals.check_rn m Ern E = true ->
  Frontend.Inject.side_b Ern Ern && Frontend.TransportCheck.adm_ext_b A Ern = true ->
  covers A = true -> FrontendEntry.table_ok approved ->
  Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof.
  intros R EC K TG RN SA CV OK P.
  assert (TB : FrontendEntry.entry_table_b (table_for A) e Eall Ern = true).
  { unfold FrontendEntry.entry_table_b. rewrite (table_for_fst A CV), EC, K. exact SA. }
  exact (FrontendEntry.entry_table_compiled e Eall Ern E mt m tp (table_for A) R (table_for_ok A OK) TB TG RN P).
Qed.

(** ** The tables of the real rows (regressions) *)

(** A row that calls no external: its table is empty and needs no premise. *)
Example table_for_nil : covers nil = true /\ table_for nil = nil.
Proof. split; reflexivity. Qed.

(** WrapOf's externals (FrontendTable.v's [wrapof_A]: [lean_box_uint32], [lean_alloc_ctor],
    [lean_ctor_set]) are covered, their table in that order. *)
Example covers_wrapof :
  covers (EF_external "lean_box_uint32"%string sig_box_uint32 :: EF_external "lean_alloc_ctor"%string sig_alloc_ctor ::
          EF_external "lean_ctor_set"%string sig_ctor_set :: nil) = true.
Proof. vm_compute. reflexivity. Qed.

(** The admitted externals of the certify row BridgeWide.pick (release.py's [BIG_A]:
    [lean_big_usize_to_nat] alone) are not covered: that row keeps its free table of rows. *)
Example covers_big :
  covers (EF_external "lean_big_usize_to_nat"%string (mksignature (Xlong :: nil) Xptr cc_default) :: nil) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Non-vacuity: [table_ok approved] at one semantics with [extcall_properties] *)

(** The witness: the three approved helpers at their signatures at their rows' contracts, every
    other name and signature at the empty semantics. *)
Definition es_approved : string -> signature -> extcall_sem := fun name sg =>
  runtime_entry name "lean_alloc_ctor"%string sg sig_alloc_ctor (alloc_init_sem ctor_spec)
    (runtime_entry name "lean_box_uint32"%string sg sig_box_uint32 (readonly_sem box_uint32_result)
      (runtime_entry name "lean_ctor_set"%string sg sig_ctor_set Frontend.Transport.ctor_store_sem empty_sem)).

Lemma es_approved_ok name sg : extcall_properties (es_approved name sg) sg.
Proof.
  unfold es_approved.
  apply runtime_entry_ok; [apply ctor_alloc_ok; reflexivity|].
  apply runtime_entry_ok; [apply box_uint32_result_ok; reflexivity|].
  apply runtime_entry_ok; [exact CtorStore.ctor_store_ok | apply empty_sem_ok].
Qed.

Lemma es_alloc_hit : es_approved "lean_alloc_ctor"%string sig_alloc_ctor = alloc_init_sem ctor_spec.
Proof. unfold es_approved. apply runtime_entry_hit. Qed.

Lemma es_box_hit : es_approved "lean_box_uint32"%string sig_box_uint32 = readonly_sem box_uint32_result.
Proof. unfold es_approved; cbv beta. rewrite runtime_entry_miss by reflexivity. apply runtime_entry_hit. Qed.

Lemma es_set_hit : es_approved "lean_ctor_set"%string sig_ctor_set = Frontend.Transport.ctor_store_sem.
Proof.
  unfold es_approved; cbv beta. rewrite runtime_entry_miss by reflexivity.
  rewrite runtime_entry_miss by reflexivity. apply runtime_entry_hit.
Qed.

(** The three rows of [approved] at [es_approved], at every pair of programs. *)
Lemma es_approved_rows p q : Forall (Satisfiable.row_at es_approved p q) approved.
Proof.
  unfold approved, Frontend.Transport.helper_rows, Frontend.Transport.alloc_box_rows. cbn [app].
  apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]];
    unfold Satisfiable.row_at, Satisfiable.meets_at, Satisfiable.allows_at; cbn [fst snd Satisfiable.ext_sem].
  - rewrite es_alloc_hit. split; [intros ? ? ? ? ? H; exact H|]. split; [intros ? ? ? ? ? H; exact H|].
    apply Frontend.Transport.alloc_init_inj; [apply ctor_spec_args | apply ctor_spec_stores].
  - rewrite es_box_hit. split; [intros ? ? ? ? ? H; exact H|]. split; [intros ? ? ? ? ? H; exact H|].
    apply Frontend.Transport.readonly_inj. apply Frontend.Transport.box_uint32_inject.
  - rewrite es_set_hit. split; [intros ? ? ? ? ? H; exact H|]. split; [intros ? ? ? ? ? H; exact H|].
    apply Frontend.Transport.ctor_store_inj.
Qed.

(** The renaming of the calls of the three approved helpers at [es_approved], at every renaming. *)
Lemma es_approved_rename g : Satisfiable.rename_at es_approved g (fun ef => In ef (map fst approved)).
Proof.
  intros se se' SR ef I vargs m t vres m' C.
  unfold approved, Frontend.Transport.helper_rows, Frontend.Transport.alloc_box_rows in I.
  cbn [app map fst In] in I.
  destruct I as [<- | [<- | [<- | []]]]; cbn [Satisfiable.ext_sem] in C |- *.
  - rewrite es_alloc_hit in C |- *. destruct C as [args sz l m0 m1 b m2 SP AL ST].
    rewrite Frontend.Globals.rtr_E0. econstructor; eassumption.
  - rewrite es_box_hit in C |- *. destruct C as [args m0 v0 F].
    rewrite Frontend.Globals.rtr_E0. constructor; exact F.
  - rewrite es_set_hit in C |- *. destruct C as (b & o & i & x & -> & ST & -> & ->).
    rewrite Frontend.Globals.rtr_E0.
    exists b, o, i, x. split; [reflexivity|]. split; [exact ST|]. split; reflexivity.
Qed.

(** THE APPROVED TABLE'S PREMISE IS SATISFIABLE (the non-vacuity of [FrontendEntry.table_ok
    approved], the one premise over the external semantics of [entry_approved_compiled]): one
    semantics with CompCert's [extcall_properties] at every name and signature ([es_approved])
    meets [Satisfiable.table_ok_at] at the nonempty [approved].  Satisfiability at [es_approved] only: not
    [FrontendEntry.table_ok approved] at CompCert's fixed [external_functions_sem]. *)
Theorem approved_satisfiable : exists ES : string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ approved <> nil /\ Satisfiable.table_ok_at ES approved.
Proof.
  exists es_approved. split; [exact es_approved_ok|]. split.
  - unfold approved, Frontend.Transport.helper_rows, Frontend.Transport.alloc_box_rows. cbn [app]. discriminate.
  - split; [exact es_approved_rows | exact es_approved_rename].
Qed.

(** ** Why the premise stays a premise at [external_functions_sem] *)

(** The Clight program with no definition. *)
Definition p_none : program := {|
  Ctypes.prog_defs := nil; Ctypes.prog_public := nil; Ctypes.prog_main := 1%positive;
  Ctypes.prog_types := nil; Ctypes.prog_comp_env := Maps.PTree.empty _;
  Ctypes.prog_comp_env_eq := eq_refl |}.

(** A SEMANTICS WITH [extcall_properties] THAT REFUSES THE APPROVED TABLE: the semantics with no
    outcome at any name and signature ([LeanRuntimeContracts.empty_sem] everywhere) does not meet
    [Satisfiable.table_ok_at] at [approved]: the row of [lean_box_uint32] asks the outcome
    [box_uint32_result (Vint Int.zero :: nil)] of the external (its lower-bound half at [p_none]),
    which the empty semantics does not have. *)
Lemma approved_refused_empty : ~ Satisfiable.table_ok_at (fun _ _ => empty_sem) approved.
Proof.
  intros [R _]. pose proof (R p_none p_none) as F.
  unfold approved, Frontend.Transport.helper_rows, Frontend.Transport.alloc_box_rows in F. cbn [app] in F.
  apply Forall_inv_tail, Forall_inv in F.
  unfold Satisfiable.row_at, Satisfiable.meets_at, Satisfiable.allows_at in F. cbn [fst snd] in F.
  destruct F as (_ & AL & _).
  pose proof (AL (Vint Int.zero :: nil) Mem.empty E0 (Vlong (Int64.repr (2 * Int.unsigned Int.zero + 1)%Z))
    Mem.empty) as H.
  cbn [Satisfiable.ext_sem] in H. unfold empty_sem in H. refine (H _). constructor. reflexivity.
Qed.

(** THE APPROVED TABLE'S PREMISE IS NOT DECIDED BY COMPCERT'S AXIOM: CompCert 3.18 states of its
    Parameter [external_functions_sem] one axiom,
    [external_functions_properties] ([extcall_properties] at every name and signature).  One
    semantics with that property meets [Satisfiable.table_ok_at approved] ([es_approved],
    [approved_satisfiable]) and another does not ([fun _ _ => empty_sem],
    [approved_refused_empty]); so [extcall_properties] at every name and signature neither gives
    [Satisfiable.table_ok_at ES approved] nor refutes it.  [FrontendEntry.table_ok approved] at
    [external_functions_sem] ([Satisfiable.table_ok_at_use]) is a fact of the linked C runtime that no proof
    from CompCert's axiom gives: it stays the premise of [entry_approved_compiled], and the
    separate stock-equation obligation stays as well. *)
Theorem approved_independent :
  (exists ES : string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ Satisfiable.table_ok_at ES approved) /\
  (exists ES : string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ ~ Satisfiable.table_ok_at ES approved) /\
  ~ (forall ES : string -> signature -> extcall_sem,
       (forall name sg, extcall_properties (ES name sg) sg) -> Satisfiable.table_ok_at ES approved) /\
  ~ (forall ES : string -> signature -> extcall_sem,
       (forall name sg, extcall_properties (ES name sg) sg) -> ~ Satisfiable.table_ok_at ES approved).
Proof.
  destruct approved_satisfiable as (ES & P & _ & OK).
  assert (PE : forall (name : string) (sg : signature),
      extcall_properties ((fun (_ : string) (_ : signature) => empty_sem) name sg) sg)
    by (intros; apply empty_sem_ok).
  split; [exists ES; split; assumption|].
  split; [exists (fun _ _ => empty_sem); split; [exact PE | exact approved_refused_empty]|].
  split.
  - intros H. exact (approved_refused_empty (H (fun _ _ => empty_sem) PE)).
  - intros H. exact (H ES P OK).
Qed.

(** ** A second copy of the external-semantics rows, for the statement gate

    The theorems above are stated over Satisfiable.v's rows ([ext_sem], [row_at] over
    [meets_at] and [allows_at], [rename_at], [table_ok_at] and their [_use] lemmas).  The
    module below has the definitions [ext_at], [row_sem], [rename_sem] and [table_ok_sem] with
    their [_use] lemmas and five theorems stated over them: each definition equals its twin in
    Satisfiable.v ([ext_at_twin], [row_sem_twin], [rename_sem_twin], [table_ok_sem_twin], by
    conversion), and each of the five theorems is a corollary of its statement above.  No route
    uses it. *)
Module Twin.

  (** [external_call] with [sem] in place of [external_functions_sem]. *)
  Definition ext_at (sem : string -> signature -> extcall_sem) (ef : external_function) : extcall_sem :=
    match ef with EF_external name sg => sem name sg | _ => external_call ef end.

  Lemma ext_at_use ef : ext_at external_functions_sem ef = external_call ef.
  Proof. destruct ef; reflexivity. Qed.

  (** [Transport.row_ok p q r] over [sem]. *)
  Definition row_sem (sem : string -> signature -> extcall_sem) (p q : program)
      (r : external_function * extcall_sem) : Prop :=
    (forall vargs m t v m', ext_at sem (fst r) (globalenv p) vargs m t v m' -> snd r (globalenv p) vargs m t v m') /\
    (forall vargs m t v m', snd r (globalenv q) vargs m t v m' -> ext_at sem (fst r) (globalenv q) vargs m t v m') /\
    Frontend.Transport.kind_inj p q (snd r).

  Lemma row_sem_use p q r : row_sem external_functions_sem p q r -> Frontend.Transport.row_ok p q r.
  Proof.
    unfold row_sem, Frontend.Transport.row_ok, Frontend.Internalize.ext_meets, Frontend.Transport.ext_allows.
    rewrite ext_at_use. tauto.
  Qed.

  (** [Globals.ext_rename_at g P] over [sem]. *)
  Definition rename_sem (sem : string -> signature -> extcall_sem) (g : ident -> ident)
      (P : external_function -> Prop) : Prop :=
    forall se se', Frontend.Globals.senv_rn g se se' -> forall ef, P ef ->
    forall vargs m t vres m', ext_at sem ef se vargs m t vres m' ->
    ext_at sem ef se' vargs m (Frontend.Globals.rtr g t) vres m'.

  Lemma rename_sem_use g P : rename_sem external_functions_sem g P -> Frontend.Globals.ext_rename_at g P.
  Proof.
    intros H se se' SR ef Pe vargs m t vres m' C.
    rewrite <- (ext_at_use ef) in C |- *. exact (H se se' SR ef Pe _ _ _ _ _ C).
  Qed.

  (** [FrontendEntry.table_ok T] over [sem]. *)
  Definition table_ok_sem (sem : string -> signature -> extcall_sem)
      (T : list (external_function * extcall_sem)) : Prop :=
    (forall p q, Forall (row_sem sem p q) T) /\ (forall g, rename_sem sem g (fun ef => In ef (map fst T))).

  Lemma table_ok_sem_use T : table_ok_sem external_functions_sem T -> FrontendEntry.table_ok T.
  Proof.
    intros [R N]. split.
    - intros p q. eapply Forall_impl; [|exact (R p q)]. intros r H. exact (row_sem_use p q r H).
    - intros g. exact (rename_sem_use g _ (N g)).
  Qed.

  (** Each definition above is its twin in Satisfiable.v. *)
  Lemma ext_at_twin : ext_at = Satisfiable.ext_sem.
  Proof. reflexivity. Qed.

  Lemma row_sem_twin : row_sem = Satisfiable.row_at.
  Proof. reflexivity. Qed.

  Lemma rename_sem_twin : rename_sem = Satisfiable.rename_at.
  Proof. reflexivity. Qed.

  Lemma table_ok_sem_twin : table_ok_sem = Satisfiable.table_ok_at.
  Proof. reflexivity. Qed.

  (** The five theorems over the four definitions above. *)
  Lemma es_approved_rows p q : Forall (row_sem es_approved p q) approved.
  Proof. exact (FrontendApproved.es_approved_rows p q). Qed.

  Lemma es_approved_rename g : rename_sem es_approved g (fun ef => In ef (map fst approved)).
  Proof. exact (FrontendApproved.es_approved_rename g). Qed.

  Theorem approved_satisfiable : exists ES : string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (ES name sg) sg) /\ approved <> nil /\ table_ok_sem ES approved.
  Proof. exact FrontendApproved.approved_satisfiable. Qed.

  Lemma approved_refused_empty : ~ table_ok_sem (fun _ _ => empty_sem) approved.
  Proof. exact FrontendApproved.approved_refused_empty. Qed.

  Theorem approved_independent :
    (exists ES : string -> signature -> extcall_sem,
       (forall name sg, extcall_properties (ES name sg) sg) /\ table_ok_sem ES approved) /\
    (exists ES : string -> signature -> extcall_sem,
       (forall name sg, extcall_properties (ES name sg) sg) /\ ~ table_ok_sem ES approved) /\
    ~ (forall ES : string -> signature -> extcall_sem,
         (forall name sg, extcall_properties (ES name sg) sg) -> table_ok_sem ES approved) /\
    ~ (forall ES : string -> signature -> extcall_sem,
         (forall name sg, extcall_properties (ES name sg) sg) -> ~ table_ok_sem ES approved).
  Proof. exact FrontendApproved.approved_independent. Qed.
End Twin.
