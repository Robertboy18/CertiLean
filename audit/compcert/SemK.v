(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The contracts in the step ([sem_K]), the route without [calls_admitted]

  [InternalizeOn.internalize_on] takes [ext_meets_on (A ef) K ef ge] at every internalized
  external and [calls_admitted]: the external's semantics in [external_functions_sem] has
  only outcomes [K] allows at the arguments the run reaches.  [sem_K KT fe p] is Clight's
  semantics of [p] with entry [fe], except that a call of an external [ef] with a contract
  [K = KT ef] in the table returns by [K] (no [external_call], so no record at
  [external_functions_sem] and no [extcall_properties] there).

  - [internalizes_K_on], [internalized_K_on]: [internalizes_K] and [internalized_K] give
    [InternalizeOn.internalizes_on] and [InternalizeOn.internalized_on] at the empty admission,
    so InternalizeOn's lemmas ([on_type_pres] and the environment lemmas) apply.
  - [internalize_K]: [forward_simulation (sem_K KT fe p) (sem fe p')] when [p'] replaces
    externals of the table by bodies that meet their contracts ([internalized_K]).  No
    [calls_admitted], [ext_meets_on] or [extcall_properties].
  - [route_K]: [internalize_K] at [function_entry2] composed with CompCert's own proofs of the
    passes from Cshmgen on ([ClightBackendSemantics.back_correct]): when SimplLocals translates
    [p] to [p2] and [p2] replaces the externals of the table in [q] by bodies that meet their
    contracts at [function_entry2], the assembly of every compilation of [p] simulates
    [sem_K KT function_entry2 q].  No runtime record at [external_functions_sem], no
    [extcall_properties] at an external of the table, no [calls_admitted].  At
    [function_entry2], since at [function_entry1] no body of [lean_alloc_ctor] meets its
    contract (Internalize.v's header: the entry allocates a block per parameter).
  - [route_back]: the same with the backend simulation
    [forward_simulation (semantics2 p2) (Asm.semantics tp)] as the premise in place of the
    compilation equation, from any compiler; [route_K] is its corollary at CompCert's
    ([ClightBackendSemantics.back_correct]).
  - [ext_internalized_K]: [CallsAdmitted.ext_prog t p] (the bodies of the table of helpers [t]
    replaced) is internalized into [p] at [KT] when the table's helpers are bodies of [p] that
    internalize their entries at [KT] ([ext_bodies_K]) and no external of [p] has a contract
    in [KT] ([kt_none]).
  - [kt_of h]: the [ktable] of a list [h] of entries [(id, n, K)]: the external named [n] has
    the contract [K]; [ext_table p h]: at each entry whose identifier [p] defines as an
    internal function [f], the external [helper_ef n f] at [f]'s type;
    [table_internalized_K]: [ext_prog (ext_table p h) p] is internalized into [p] at
    [kt_of h] when [p]'s names and [h]'s names are distinct, every such [f] meets [K] and no
    external of [p] has a contract in [kt_of h]; [ext_table_only]: [ext_table p h] is a
    table of externals.  SemKWrapOf.v applies them at ccomp's export of WrapOfWrap after
    SimplLocals with the five helpers that its [main] calls.

  Scope: every program pair, every table, every entry with [fe_cenv] ([route_K]: at
  [function_entry2], every program [p] that SimplLocals translates to [p2] and every
  assembly program that [Compiler.transf_clight_program] produces from [p]; the table lemmas:
  every program, every table of helpers and every table of contracts).  [route_K] is not a
  completed route from the Lean run to the assembly until item 2 ([internalized_K] at the
  instance, SemKWrapOf.v, Qed) and item 3 (the Lean run to [sem_K], compose/SemKLean.v: step
  (b) proved at every table whose contracts inject, SemKSimpl.v, and at the instance's table,
  SemKWrapOf.v; step (c) open) are both Qed. *)

From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
From compcert Require SimplLocals Asm Compiler.
Require Import Bridge.Internalize Bridge.InternalizeOn.
Require Bridge.ClightBackendSemantics Bridge.CallsAdmitted.

(** The table: a contract per external function, or [None] (the external stays). *)
Definition ktable := external_function -> option contract.

(** [s] is not a call state at an external with a contract in [KT]. *)
Definition kfree (KT: ktable) (s: state) : Prop :=
  forall ef targs tres cc vargs k m, s = Callstate (External ef targs tres cc) vargs k m -> KT ef = None.

(** Clight's step, except at a call state of an external with a contract [K] in the table,
    which returns by [K]. *)
Inductive stepK (KT: ktable) (fe: entry) (ge: genv) : state -> trace -> state -> Prop :=
  | stepK_clight: forall s t s', kfree KT s -> stepf fe ge s t s' -> stepK KT fe ge s t s'
  | stepK_contract: forall ef targs tres cc vargs k m K t v m',
      KT ef = Some K -> K vargs m t v m' ->
      stepK KT fe ge (Callstate (External ef targs tres cc) vargs k m) t (Returnstate v k m').

Definition sem_K (KT: ktable) (fe: entry) (p: program) :=
  Semantics_gen (stepK KT fe) (initial_state p) final_state (globalenv p) (globalenv p).

(** [fd'] is [fd] (not an external of the table), or a body that meets the contract of the
    table's external [fd]. *)
Inductive internalizes_K (fe: entry) (KT: ktable) (tge: genv) : fundef -> fundef -> Prop :=
  | ik_same: forall fd,
      (forall ef targs tres cc, fd = External ef targs tres cc -> KT ef = None) ->
      internalizes_K fe KT tge fd fd
  | ik_body: forall K ef targs tres cc f,
      KT ef = Some K -> type_of_function f = Tfunction targs tres cc -> body_meets fe K f tge ->
      internalizes_K fe KT tge (External ef targs tres cc) (Internal f).

Definition internalized_K (fe: entry) (KT: ktable) (p p': program) : Prop :=
  match_program (fun _ => internalizes_K fe KT (globalenv p')) eq p p' /\
  prog_types p' = prog_types p.

(** [internalizes_K] is [InternalizeOn.internalizes_on] at the empty admission, so
    InternalizeOn's lemmas over the relation ([on_type_pres]) apply to it. *)
Lemma internalizes_K_on: forall fe KT ge tge fd fd', internalizes_K fe KT tge fd fd' ->
  internalizes_on fe (fun _ _ => False) ge tge fd fd'.
Proof.
  intros fe KT ge tge fd fd' [fd0 _ | K ef targs tres cc f _ TY BM].
  - apply ion_same.
  - eapply ion_body; [exact TY | intros ? ? ? ? ? [] | exact BM].
Qed.

Lemma internalized_K_on: forall fe KT p p', internalized_K fe KT p p' ->
  internalized_on fe (fun _ _ => False) p p'.
Proof.
  intros fe KT p p' [[D MP] T]. split; [|exact T]. split; [|exact MP].
  eapply list_forall2_imply; [exact D|]. intros a b _ _ [N G]. split; [exact N|].
  destruct G as [ctx' f1 f2 LO IZ | v1 v2 V].
  - eapply match_globdef_fun; [exact LO|]. exact (internalizes_K_on _ _ _ _ _ _ IZ).
  - apply match_globdef_var. exact V.
Qed.

Section SIM_K.

Variable fe: entry.
Hypothesis FE: fe_cenv fe.
Variable KT: ktable.
Variables p p': program.
Hypothesis INT: internalized_K fe KT p p'.

Inductive k_match: state -> state -> Prop :=
  | k_match_same: forall s, kfree KT s -> k_match s s
  | k_match_call: forall fd fd' vargs k m,
      internalizes_K fe KT (globalenv p') fd fd' -> is_call_cont k ->
      k_match (Callstate fd vargs k m) (Callstate fd' vargs k m).

Lemma k_step_same: forall s t s', stepf fe (globalenv p) s t s' ->
  exists s2, plus (stepf fe) (globalenv p') s t s2 /\ k_match s' s2.
Proof.
  pose proof (internalized_K_on _ _ _ _ INT) as ION.
  pose proof (on_expr_pres _ _ _ _ ION) as P1. pose proof (on_lvalue_pres _ _ _ _ ION) as P2.
  pose proof (on_exprlist_pres _ _ _ _ ION) as P3. pose proof (on_assign_pres _ _ _ _ ION) as P4.
  pose proof (on_free_pres _ _ _ _ ION) as P5. pose proof (on_entry_pres _ FE _ _ _ ION) as P6.
  pose proof (on_ext_pres _ _ _ _ ION) as P7.
  (* InternalizeOn's lemmas are stated at its section's [Let ge] and [Let tge], so their types
     start with those let-ins once the section is closed. *)
  cbv zeta in P1, P2, P3, P4, P5, P6, P7.
  unfold stepf. intros s t s' H. inv H;
  try solve [eexists; split; [apply plus_one; econstructor; eauto
    | apply k_match_same; intros ? ? ? ? ? ? ? EQ; discriminate]].
  match goal with F: Genv.find_funct _ _ = Some _ |- _ =>
    destruct (Genv.find_funct_match (proj1 INT) _ F) as (cu & fd' & X & Y & _) end.
  exists (Callstate fd' vargs (Kcall optid f e le k) m); split.
  - apply plus_one. eapply step_call; eauto.
    rewrite (on_type_pres fe _ p p' _ _ (internalizes_K_on _ _ (globalenv p) _ _ _ Y)); auto.
  - apply k_match_call; simpl; auto.
Qed.

Lemma k_sim: forall s1 t s1', stepK KT fe (globalenv p) s1 t s1' -> forall s2, k_match s1 s2 ->
  exists s2', plus (stepf fe) (globalenv p') s2 t s2' /\ k_match s1' s2'.
Proof.
  intros s1 t s1' H s2 M. destruct H as [s t s' KF S | ef targs tres cc vargs k m K t v m' KE KV].
  - destruct M as [s _ | fd fd' vargs k m IZ CC].
    + exact (k_step_same _ _ _ S).
    + destruct IZ as [fd _ | K ef targs tres cc f KE _ _].
      * exact (k_step_same _ _ _ S).
      * rewrite (KF ef targs tres cc vargs k m eq_refl) in KE. discriminate.
  - inv M.
    + match goal with KF: kfree _ _ |- _ => rewrite (KF ef targs tres cc vargs k m eq_refl) in KE end.
      discriminate.
    + match goal with IZ: internalizes_K _ _ _ _ _ |- _ => inv IZ end.
      * match goal with NK: forall _ _ _ _, _ -> KT _ = None |- _ =>
          rewrite (NK ef targs tres cc eq_refl) in KE end. discriminate.
      * match goal with KE': KT ef = Some _ |- _ => rewrite KE in KE'; injection KE' as <- end.
        exists (Returnstate v k m'); split; [|apply k_match_same; intros ? ? ? ? ? ? ? EQ; discriminate].
        match goal with BM: body_meets _ _ _ _, CC: is_call_cont k |- _ =>
          destruct (star_inv (BM _ _ _ _ _ k KV CC)) as [[EQ _] | P]; [discriminate | exact P] end.
Qed.

Lemma k_init: forall s1, initial_state p s1 -> exists s2, initial_state p' s2 /\ k_match s1 s2.
Proof.
  pose proof (internalized_K_on _ _ _ _ INT) as ION.
  intros s1 H. inv H.
  destruct (Genv.find_funct_ptr_match (proj1 INT) b H2) as (cu & f' & X & Y & _).
  exists (Callstate f' nil Kstop m0); split.
  - econstructor.
    + eapply (Genv.init_mem_match (proj1 INT)); eauto.
    + replace (prog_main p') with (prog_main p).
      * rewrite <- H1. pose proof (on_symb_eq _ _ _ _ ION) as SY. cbv zeta in SY. apply SY.
      * generalize (match_program_main (proj1 INT)). simpl; auto.
    + eauto.
    + rewrite (on_type_pres fe _ p p' _ _ (internalizes_K_on _ _ (globalenv p) _ _ _ Y)); auto.
  - apply k_match_call; simpl; auto.
Qed.

Lemma k_final: forall s1 s2 r, k_match s1 s2 -> final_state s1 r -> final_state s2 r.
Proof. intros s1 s2 r M F. inv F. inv M. constructor. Qed.

(** THE THEOREM: Clight with the table's contracts in the step is simulated by Clight at the
    program with the bodies.  Every program pair, table and entry with [fe_cenv]. *)
Theorem internalize_K: forward_simulation (sem_K KT fe p) (sem fe p').
Proof.
  destruct (Genv.senv_match (proj1 INT)) as (_ & PUB & _).
  apply forward_simulation_plus with (match_states := k_match).
  - exact PUB.
  - exact k_init.
  - exact k_final.
  - exact k_sim.
Qed.

End SIM_K.

(** THE ROUTE FROM A BACKEND SIMULATION: let [q] be internalized into
    [p2] at the table [KT] ([internalized_K] at [function_entry2]) and let the assembly [tp]
    simulate [p2] ([forward_simulation (semantics2 p2) (Asm.semantics tp)], from any compiler).
    Then [Asm.semantics tp] simulates [q] with the table's contracts in the step:
    [internalize_K] at [function_entry2] ([entry2_cenv]) composed with that simulation.  No
    compiler equation.  [route_K] is it at CompCert's compiler
    ([ClightBackendSemantics.back_correct]); a backend simulation at Make(P)'s compiler
    ([BackAt.back_correct_at]) meets the same premise: compose/SemKAt.v's
    [route_K_at] is [route_back] there.  Every table, program pair and assembly program. *)
Theorem route_back (KT: ktable) (p2 q: program) (tp: Asm.program) :
  internalized_K function_entry2 KT q p2 ->
  forward_simulation (semantics2 p2) (Asm.semantics tp) ->
  forward_simulation (sem_K KT function_entry2 q) (Asm.semantics tp).
Proof.
  intros I B. exact (compose_forward_simulations (internalize_K function_entry2 entry2_cenv KT q p2 I) B).
Qed.

(** THE ROUTE: let SimplLocals translate [p] (the program as ccomp compiles it, with the
    bodies) to [p2], let [p2] replace the externals of the table [KT] in [q] by bodies that meet
    their contracts at [function_entry2] ([internalized_K]), and let CompCert's compiler compile
    [p] to [tp].  Then [Asm.semantics tp] simulates [q] with the table's contracts in the step:
    [internalize_K] at [function_entry2] ([entry2_cenv]), then CompCert's own proofs of the
    passes from Cshmgen on ([ClightBackendSemantics.back_correct]) at [p]'s compilation.  The
    compiler runs on [p] only.  Every program, table and compiled program.  Not by itself a
    route from the Lean run to the assembly: that also needs the instance's [internalized_K]
    premise ([SemKWrapOf.wrapof_internalized_K], Qed) and the Lean run to [sem_K]
    (compose/SemKLean.v: [SemKSimpl.simpl_K], proved at every table whose contracts
    inject ([SemKSimpl.simpl_K_inject]), and [SemKLean.lean_ccomp_K], open).  The corollary of
    [route_back] at CompCert's compiler. *)
Corollary route_K (KT: ktable) (p p2 q: program) (tp: Asm.program) :
  SimplLocals.transf_program p = OK p2 ->
  internalized_K function_entry2 KT q p2 ->
  Compiler.transf_clight_program p = OK tp ->
  forward_simulation (sem_K KT function_entry2 q) (Asm.semantics tp).
Proof.
  intros T I C. exact (route_back KT p2 q tp I (ClightBackendSemantics.back_correct p p2 tp T C)).
Qed.

(** ** Tables from bodies: [internalized_K] at a program with a table of helpers replaced *)

(** At each identifier of the table of helpers [t] ([CallsAdmitted.ext_find]), every
    definition of [p] is an internal function [f] that [internalizes_K] the table's function
    there (CallsAdmitted's [ext_bodies] at [internalizes_K]). *)
Definition ext_bodies_K (fe: entry) (KT: ktable) (t: list (ident * fundef)) (p: program) : Prop :=
  forall id fd g, CallsAdmitted.ext_find t id = Some fd -> In (id, g) (prog_defs p) ->
  exists f, g = Gfun (Internal f) /\ internalizes_K fe KT (globalenv p) fd (Internal f).

(** The definition [d] is not an external with a contract in [KT]. *)
Definition kt_none_def (KT: ktable) (d: ident * globdef fundef type) : bool :=
  match snd d with
  | Gfun (External ef _ _ _) => match KT ef with Some _ => false | None => true end
  | _ => true
  end.

(** No definition of the list is an external with a contract in [KT]. *)
Definition kt_none (KT: ktable) (l: list (ident * globdef fundef type)) : bool :=
  forallb (kt_none_def KT) l.

(** A PROGRAM WITH THE BODIES OF A TABLE REPLACED, IN THE TABLE'S CONTRACTS: if the table's
    helpers are bodies of [p] that internalize their entries at [KT] ([ext_bodies_K]) and no
    external of [p] has a contract in [KT] ([kt_none]), then [CallsAdmitted.ext_prog t p] is
    internalized into [p] at [KT].  Every program, every table of helpers, every table of
    contracts and every function entry. *)
Lemma ext_internalized_K fe KT (p: program) t :
  ext_bodies_K fe KT t p -> kt_none KT (prog_defs p) = true ->
  internalized_K fe KT (CallsAdmitted.ext_prog t p) p.
Proof.
  intros D KN. split; [|reflexivity].
  unfold ext_bodies_K in D.
  unfold match_program, match_program_gen.
  split; [|split; reflexivity].
  change (AST.prog_defs (program_of_program p)) with (prog_defs p).
  change (AST.prog_defs (program_of_program (CallsAdmitted.ext_prog t p)))
    with (map (CallsAdmitted.ext_def t) (prog_defs p)).
  unfold kt_none in KN.
  revert D KN. generalize (prog_defs p) as l.
  induction l as [|[i g] l IH]; intros D KN; cbn [map]; constructor;
    cbn [forallb] in KN; apply andb_prop in KN; destruct KN as [K1 KN].
  - unfold CallsAdmitted.ext_def; cbn [fst snd]. destruct (CallsAdmitted.ext_find t i) as [fd|] eqn:E.
    + destruct (D i fd g E (or_introl eq_refl)) as (f & -> & I).
      split; [reflexivity|]. econstructor; [apply linkorder_refl | exact I].
    + split; [reflexivity|]. destruct g as [[f|ef targs tres cc]|v].
      * econstructor; [apply linkorder_refl|]. apply ik_same. intros ? ? ? ? EQ. discriminate EQ.
      * econstructor; [apply linkorder_refl|]. apply ik_same. intros ef' ? ? ? EQ.
        injection EQ as <- _ _ _. cbn [kt_none_def snd] in K1.
        revert K1. destruct (KT ef); intros K1; [discriminate K1 | reflexivity].
      * constructor. destruct v; constructor; reflexivity.
  - apply IH; [|exact KN]. intros id fd g' E H. exact (D id fd g' E (or_intror H)).
Qed.

(** A table of contracts by external name: the contract of the first entry with the name. *)
Fixpoint kt_find (h: list (ident * String.string * contract)) (n: String.string) : option contract :=
  match h with
  | nil => None
  | (_, n', K) :: h' => if String.string_dec n n' then Some K else kt_find h' n
  end.

(** The table [h] as a [ktable]: [EF_external n _] has the contract of [n] in [h], at every
    signature; every other external function has none. *)
Definition kt_of (h: list (ident * String.string * contract)) : ktable := fun ef =>
  match ef with EF_external n _ => kt_find h n | _ => None end.

(** The external function named [n] at the signature of [f]'s type (the signature
    [Cshmgen.transl_fundef] requires of an external at that type). *)
Definition helper_ef (n: String.string) (f: function) : external_function :=
  EF_external n (signature_of_type (type_of_params (fn_params f)) (fn_return f) (fn_callconv f)).

(** The table of helpers of [h] at [p]: at each entry [(id, n, K)] of [h] whose identifier [p]
    defines as an internal function [f], the external [helper_ef n f] at [f]'s type. *)
Fixpoint ext_table (p: program) (h: list (ident * String.string * contract)) : list (ident * fundef) :=
  match h with
  | nil => nil
  | (id, n, _) :: h' =>
      match (prog_defmap p) ! id with
      | Some (Gfun (Internal f)) => (id, CallsAdmitted.ext_fd (helper_ef n f) f) :: ext_table p h'
      | _ => ext_table p h'
      end
  end.

(** Each helper of [ext_table p h] comes from an entry [(id, n, K)] of [h] whose identifier
    [p] defines as an internal function [f], and is the external [helper_ef n f] with [f]'s
    body.  Every program and table. *)
Lemma ext_table_find (p: program) h id fd :
  CallsAdmitted.ext_find (ext_table p h) id = Some fd ->
  exists n K f, In (id, n, K) h /\ (prog_defmap p) ! id = Some (Gfun (Internal f)) /\
  fd = CallsAdmitted.ext_fd (helper_ef n f) f.
Proof.
  induction h as [|[[i n] K] h IH]; intros E; cbn [ext_table] in E; [discriminate E|].
  revert E. destruct ((prog_defmap p) ! i) as [[[f|ef targs tres cc]|v]|] eqn:DM; intros E;
    [cbn [CallsAdmitted.ext_find] in E; destruct (Pos.eqb id i) eqn:Q;
      [apply Pos.eqb_eq in Q; subst i; injection E as <-; exists n, K, f;
       split; [apply in_eq | split; [exact DM | reflexivity]] |] | | | ];
    destruct (IH E) as (n' & K' & f' & IN & D & ->); exists n', K', f';
    (split; [apply in_cons; exact IN | split; [exact D | reflexivity]]).
Qed.

(** With distinct names in [h], an entry [(id, n, K)] of [h] gives the name [n] the contract
    [K] in [kt_find].  Every table. *)
Lemma kt_find_in h id n K :
  list_norepet (map (fun x => snd (fst x)) h) -> In (id, n, K) h -> kt_find h n = Some K.
Proof.
  induction h as [|[[i n'] K'] h IH]; intros NR IN; [destruct IN|].
  cbn [map fst snd] in NR.
  assert (NI: ~ In n' (map (fun x => snd (fst x)) h)) by (inversion NR; assumption).
  assert (NR': list_norepet (map (fun x => snd (fst x)) h)) by (inversion NR; assumption).
  cbn [kt_find]. destruct IN as [E|IN].
  - injection E as <- <- <-. destruct (String.string_dec _ _) as [_|C]; [reflexivity|].
    exfalso. exact (C eq_refl).
  - destruct (String.string_dec n n') as [<-|_]; [|exact (IH NR' IN)].
    exfalso. apply NI. exact (in_map (fun x => snd (fst x)) _ _ IN).
Qed.

(** A TABLE OF HELPERS BY NAME: let [p]'s definitions have distinct names, let the names of
    [h] be distinct, let every internal function [f] of [p] at an identifier [id] of an entry
    [(id, n, K)] of [h] meet [K] ([body_meets fe K f (globalenv p)]), and let no external of
    [p] have a contract in [kt_of h].  Then [p] with those functions replaced by the externals
    [helper_ef n f] at their types ([ext_table p h]) is internalized into [p] at [kt_of h].
    Every program, every table of named contracts and every function entry. *)
Corollary table_internalized_K fe h (p: program) :
  list_norepet (prog_defs_names p) ->
  list_norepet (map (fun x => snd (fst x)) h) ->
  (forall id n K f, In (id, n, K) h -> (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
    body_meets fe K f (globalenv p)) ->
  kt_none (kt_of h) (prog_defs p) = true ->
  internalized_K fe (kt_of h) (CallsAdmitted.ext_prog (ext_table p h) p) p.
Proof.
  intros NR NH BM KN. apply ext_internalized_K; [|exact KN].
  intros id fd g E IN.
  destruct (ext_table_find p h id fd E) as (n & K & f & IH & DM & ->).
  exists f. split.
  - rewrite (prog_defmap_norepet _ _ _ NR IN) in DM. congruence.
  - unfold CallsAdmitted.ext_fd. apply ik_body with (K := K).
    + cbn [kt_of helper_ef]. exact (kt_find_in h id n K NH IH).
    + reflexivity.
    + exact (BM _ _ _ _ IH DM).
Qed.

(** The table of helpers of [h] at [p] is a table of externals ([CallsAdmitted.ext_route]'s
    premise).  Every program and table. *)
Lemma ext_table_only (p: program) h : CallsAdmitted.ext_only (ext_table p h).
Proof.
  intros i fd E. destruct (ext_table_find p h i fd E) as (n & K & f & _ & _ & ->).
  do 4 eexists. reflexivity.
Qed.
