(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Step 3 of the setters, the injection steps

  Proving the setters' contracts in place of a [SetterContracts] premise (compose/SetterMain.v)
  needs the Lean run matched to the program [cq']
  in which the nine store setters of lean.h ([HelperSetters.lean_setters]) are internal
  functions, ccomp's bodies before SimplLocals.
  Under [function_entry1] each body allocates its parameters and frees them at the return
  (HelperSetters1.v), so after a setter call the memory of [cq'] has blocks that Lean's memory
  does not have: the run matches Lean's memory only up to a memory injection [j].  This file
  proves the steps of that match at the calls, at [Frontend.Transport.match_states] of a
  program [q] to itself with every name in [S] and every value of Transport.v's flags:

  - [setter_call_inject]: at a setter call, for every [j] that injects the Lean memory [m0]
    into the real memory [tm] and every argument list that [set_args s (Vptr b o) i x] injects
    into, the body runs from the call to [Returnstate Vundef] with no event, into a memory into
    which [j] injects the memory of Lean's assignment of [x] (the outcome [setter_table]
    records).  One theorem for the nine, from [HelperSetters1.setter1_inject] and the
    assignment's transport [Frontend.Transport.assign_loc_inject].
  - [setter_match_inject]: the same at the match: a setter call of the Lean-side run reaches,
    by the real run, a state related to the Lean-side return at the same [j].
  - [ext_sim_self]: every external function meets [Frontend.Transport.ext_sim] at [q] to
    itself, so [Frontend.Transport.step_adm] steps every other external call and every builtin
    to related states.  [symbols_inject_gmatch]: [j] injects [q]'s symbol environment into
    itself at programs with no volatile global variable ([ContractEntry.globdef_not_volatile]
    at every definition, a check by computation, [ContractEntry.no_volatile_sound]); then the
    clause [ec_mem_inject] at [external_call ef] ([external_call_inject]).
  - [sem_inject], [es_inject]: the two clauses of
    [extcall_properties] the route uses ([ec_mem_inject], [ec_valid_block]), as a property of
    a family [ES] of semantics.  [ext_sim_self] takes [es_inject external_functions_sem] and
    [es_inject inline_assembly_sem] as premises, so it does not use CompCert's axioms
    [Events.external_functions_properties] and [Events.inline_assembly_properties];
    [es_inject_of]: they
    follow from [extcall_properties] at every name and signature; [es_inject_exists]: a
    concrete family meets them (NON-VACUITY).  Every theorem of this file is checked against
    compose/trusted-assumptions.txt. *)

From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
From compcert Require SimplLocalsproof.
Require Import Bridge.Internalize Bridge.HelperSetters Bridge.HelperSetters1.
Require Bridge.ContractEntry.
From Frontend Require Transport.

(** The argument list of a setter call injects into an argument list of the same setter. *)
Lemma set_args_inject: forall s j p i x targs, In s lean_setters ->
  Val.inject_list j (set_args s p i x) targs ->
  exists tp tx, targs = set_args s tp i tx /\ Val.inject j p tp /\ Val.inject j x tx.
Proof.
  intros s j p i x targs I L.
  cbn [lean_setters In] in I.
  repeat destruct I as [<-|I]; try contradiction; simpl in L |- *.
  all: repeat match goal with H: Val.inject_list _ (_ :: _) _ |- _ => inversion H; subst; clear H end;
    repeat match goal with H: Val.inject_list _ nil _ |- _ => inversion H; subst; clear H end;
    repeat match goal with H: Val.inject _ (Vint _) _ |- _ => inversion H; subst; clear H end;
    do 2 eexists; split; [reflexivity | split; eassumption].
Qed.

(** THE SETTER CALL UP TO AN INJECTION (Step 3 at internal setter calls): at every setter [s] of
    [lean_setters], every program [q] whose function [f] runs as [s] under [function_entry1]
    ([HelperSetters1.setter_runs1], e.g. [setter1_runs] at [setter1_fn s]) and every program [p]
    with [q]'s composites: for every Lean-side memory [m0], Clight assignment of a value [x] of
    the parameter type at [s]'s l-value in [m0] (the outcome of [setter_table], by
    [Access.assign_value_sound]) with memory [m0'], every injection [j] of [m0] into a memory
    [tm], every argument list [targs] that [set_args s (Vptr b o) i x] injects into by [j] and
    every call continuation [k], [f] runs in [q] from the call on [targs] to [Returnstate
    Vundef] with no event, into a memory into which [j] injects [m0'].  The same [j]: the
    parameter blocks of the body are not in its image. *)
Theorem setter_call_inject: forall (p q: program), prog_comp_env q = prog_comp_env p ->
  forall s f, In s lean_setters -> setter_runs1 (globalenv q) s f ->
  forall j m0 tm b o i x m0' targs k,
  val_casted x (set_vty s) ->
  assign_loc (globalenv p) (set_type s) m0 b (Ptrofs.add o (set_ofs s i)) (set_bf s) x m0' ->
  Mem.inject j m0 tm -> Val.inject_list j (set_args s (Vptr b o) i x) targs -> is_call_cont k ->
  exists tm'', star (stepf function_entry1) (globalenv q) (Callstate (Internal f) targs k tm) E0
      (Returnstate Vundef k tm'') /\ Mem.inject j m0' tm''.
Proof.
  intros p q CENV s f I R j m0 tm b o i x m0' targs k VC AL MI AI CC.
  destruct (set_args_inject s j (Vptr b o) i x targs I AI) as (tp & tx & -> & PI & XI).
  destruct tp as [|?|?|?|?|tb to]; try solve [inversion PI].
  destruct (Transport.assign_loc_inject p q CENV (set_type s) m0 b (Ptrofs.add o (set_ofs s i)) (set_bf s)
    x m0' j tm tb (Ptrofs.add to (set_ofs s i)) tx AL MI
    (Val.offset_ptr_inject j (Vptr b o) (Vptr tb to) (set_ofs s i) PI) XI) as (tm' & AL' & MI').
  pose proof (SimplLocalsproof.val_casted_inject j x tx (set_vty s) XI VC) as VC'.
  destruct (setter1_inject (globalenv q) s f R tb to i tx k tm tm' j m0' VC' AL' CC MI')
    as (tm'' & ST & _ & MI'').
  exists tm''. split; [exact ST | exact MI''].
Qed.

(** At [Frontend.Transport]'s relation of a program [q] to itself with every name in [S]
    ([Transport.gmatch] at [S = fun _ => true], every value of the flags), [j] injects [q]'s
    symbol environment into itself ([Events.symbols_inject]) when no global variable of [q] is
    volatile ([ContractEntry.globdef_not_volatile] at every definition of [q]). *)
Theorem symbols_inject_gmatch: forall BOK XOK (q: program) j,
  Transport.gmatch BOK XOK q q (fun _ => true) j ->
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs q) = true ->
  symbols_inject j (globalenv q) (globalenv q).
Proof.
  intros BOK XOK q j GM NV. pose proof (ContractEntry.no_volatile_sound q NV) as VB.
  destruct GM as [GS _].
  unfold symbols_inject. split; [intros; reflexivity|]. split; [|split].
  - intros id b1 b2 d J F. destruct (GS id b1 eq_refl F) as (b' & F' & J').
    rewrite J' in J. inversion J; subst. split; [reflexivity | exact F'].
  - intros id b1 _ F. destruct (GS id b1 eq_refl F) as (b' & F' & J'). exists b'. split; [exact J' | exact F'].
  - intros b1 b2 d _. rewrite (VB b1), (VB b2). reflexivity.
Qed.

(** THE INJECTION PROPERTY OF A SEMANTICS: the clause [ec_mem_inject]
    of [extcall_properties] and the clause [ec_valid_block], at every pair of symbol
    environments, with no signature: the two clauses of [Events.extcall_properties] the setter
    route uses.  In the shape of [SemKSimpl.k_inject] (which has no symbol environment). *)
Definition sem_inject (sem: extcall_sem) : Prop :=
  (forall ge1 ge2 vargs m1 t vres m2 f m1' vargs',
     symbols_inject f ge1 ge2 -> sem ge1 vargs m1 t vres m2 ->
     Mem.inject f m1 m1' -> Val.inject_list f vargs vargs' ->
     exists f' vres' m2', sem ge2 vargs' m1' t vres' m2' /\ Val.inject f' vres vres' /\
       Mem.inject f' m2 m2' /\ Mem.unchanged_on (loc_unmapped f) m1 m2 /\
       Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' /\
       inject_incr f f' /\ inject_separated f f' m1 m1') /\
  (forall ge vargs m1 t vres m2 b, sem ge vargs m1 t vres m2 ->
     Mem.valid_block m1 b -> Mem.valid_block m2 b).

(** The property at every name and signature of a family of semantics [ES] (the type of
    [Events.external_functions_sem] and [Events.inline_assembly_sem]).  The setter theorems
    take it as the premises [es_inject external_functions_sem] and
    [es_inject inline_assembly_sem], in place of CompCert's axioms
    [Events.external_functions_properties] and [Events.inline_assembly_properties]. *)
Definition es_inject (ES: String.string -> signature -> extcall_sem) : Prop :=
  forall name sg, sem_inject (ES name sg).

(** [extcall_properties] at a signature gives [sem_inject].  Every [sem] and [sg]. *)
Lemma sem_inject_of: forall sem sg, extcall_properties sem sg -> sem_inject sem.
Proof.
  intros sem sg P. split.
  - exact (@ec_mem_inject sem sg P).
  - exact (@ec_valid_block sem sg P).
Qed.

(** [extcall_properties] at every name and signature gives [es_inject]: the premise is no
    stronger than CompCert's axiom at the same family.  Every [ES]. *)
Lemma es_inject_of: forall ES: String.string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) -> es_inject ES.
Proof. intros ES P name sg. exact (sem_inject_of (ES name sg) sg (P name sg)). Qed.

(** The empty family: no outcome at any name and signature. *)
Definition es_none : String.string -> signature -> extcall_sem :=
  fun _ _ _ _ _ _ _ _ => False.

Lemma es_none_properties: forall name sg, extcall_properties (es_none name sg) sg.
Proof. intros name sg. constructor; intros; unfold es_none in *; cbv beta in *; contradiction. Qed.

(** NON-VACUITY of [es_inject]: a concrete family with [extcall_properties] at every name and
    signature ([es_none]) meets it.  [Satisfiable.es_properties] gives a second one, the
    runtime family [Satisfiable.ES] (SetterMain.runtime_premises_es). *)
Corollary es_inject_exists: exists ES: String.string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ es_inject ES.
Proof. exists es_none. split; [exact es_none_properties | exact (es_inject_of es_none es_none_properties)]. Qed.

(** Every external function's semantics injects ([Events.external_call] by cases) when the
    two families of CompCert's Parameters inject: the other cases are CompCert's proved
    semantics ([volatile_load_ok], ..., [known_builtin_ok]), no axiom.  Every [ef]. *)
Lemma external_call_inject: es_inject external_functions_sem -> es_inject inline_assembly_sem ->
  forall ef, sem_inject (external_call ef).
Proof.
  intros EXT ASM ef.
  destruct ef as [name sg|name sg|name sg|chunk|chunk| | |sz al|kind txt targs|kind txt targ|txt sg clb|kind txt targs];
    cbn [external_call].
  - exact (EXT name sg).
  - unfold builtin_or_external_sem. destruct (Builtins.lookup_builtin_function name sg) as [bf|].
    + exact (sem_inject_of _ _ (known_builtin_ok bf)).
    + exact (EXT name sg).
  - unfold builtin_or_external_sem. destruct (Builtins.lookup_builtin_function name sg) as [bf|].
    + exact (sem_inject_of _ _ (known_builtin_ok bf)).
    + exact (EXT name sg).
  - exact (sem_inject_of _ _ (volatile_load_ok chunk)).
  - exact (sem_inject_of _ _ (volatile_store_ok chunk)).
  - exact (sem_inject_of _ _ extcall_malloc_ok).
  - exact (sem_inject_of _ _ extcall_free_ok).
  - exact (sem_inject_of _ _ (extcall_memcpy_ok sz al)).
  - exact (sem_inject_of _ _ (extcall_annot_ok txt targs)).
  - exact (sem_inject_of _ _ (extcall_annot_val_ok txt targ)).
  - exact (ASM txt sg).
  - exact (sem_inject_of _ _ (extcall_debug_ok targs)).
Qed.

(** A call of a semantics that injects does not shrink the memory ([ec_valid_block]; CompCert's
    [external_call_nextblock] at [sem_inject] in place of the axioms).  Every [sem]. *)
Lemma sem_inject_nextblock: forall sem, sem_inject sem ->
  forall ge vargs m1 t vres m2, sem ge vargs m1 t vres m2 ->
  Ple (Mem.nextblock m1) (Mem.nextblock m2).
Proof.
  intros sem [_ VB] ge vargs m1 t vres m2 E.
  destruct (plt (Mem.nextblock m2) (Mem.nextblock m1)) as [L|L].
  - exfalso. eelim Plt_strict. exact (VB ge vargs m1 t vres m2 (Mem.nextblock m2) E L).
  - extlia.
Qed.

(** EVERY EXTERNAL CALL UP TO AN INJECTION (Step 3 at every other external call and every
    builtin): at every program [q] with no volatile global variable and every value of the
    flags, every external function [ef] meets [Transport.ext_sim] of [q] to itself with every
    name in [S]: a call of [ef] at [q]'s environment from a memory and arguments that [j]
    injects is a call with the same trace from the injected ones, to a result and a memory
    that an extension [j'] of [j] injects, and [j'] maps no block of the memory that [j] does
    not map, so [Transport.gmatch_new] keeps the match of the globals.
    At the premises [es_inject external_functions_sem] and
    [es_inject inline_assembly_sem] ([external_call_inject]), not at CompCert's axioms
    [Events.external_functions_properties] and [Events.inline_assembly_properties]
    ([es_inject_exists]: the premises are satisfiable). *)
Theorem ext_sim_self: forall BOK XOK (q: program),
  es_inject external_functions_sem -> es_inject inline_assembly_sem ->
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs q) = true ->
  forall ef, Transport.ext_sim BOK XOK q q (fun _ => true) ef.
Proof.
  intros BOK XOK q EXT ASM NV ef j vargs m t vres m' tvargs tm GM NB MI VL EC.
  pose proof (symbols_inject_gmatch BOK XOK q j GM NV) as SI.
  destruct (external_call_inject EXT ASM ef) as [INJ VBK].
  exploit INJ; eauto. intros (j' & tv & tm' & EC' & VI & MI' & _ & _ & INC & SEP).
  exists j', tv, tm'. split; [exact EC'|]. split.
  - exact (Transport.gmatch_new BOK XOK q q (fun _ => true) j j' m GM NB INC
      (fun b b' d N J => proj1 (SEP b b' d N J))).
  - split; [exact MI'|]. split; [exact VI|]. split; [exact INC|].
    exact (sem_inject_nextblock _ (external_call_inject EXT ASM ef) _ _ _ _ _ _ EC).
Qed.

(** STEP 3 AT THE INTERNAL SETTER CALLS, AT THE MATCH OF THE RUN: at the same relation, every
    value of the flags, a call of [q]'s function [f] that runs as a setter [s] of
    [lean_setters] under [function_entry1] ([HelperSetters1.setter_runs1]), on [set_args s
    (Vptr b o) i x] with [x] of the parameter type, and the Clight assignment of [x] at [s]'s
    l-value (the outcome [setter_table] records, a memory [m']): the related real state runs,
    with no event, to a state related to [Returnstate Vundef k m'], at the same [j]. *)
Theorem setter_match_inject: forall BOK XOK (q: program) s f, In s lean_setters ->
  setter_runs1 (globalenv q) s f ->
  forall vargs k m b o i x m' ts,
  Transport.match_states BOK XOK q q (fun _ => true) (Callstate (Internal f) vargs k m) ts ->
  vargs = set_args s (Vptr b o) i x -> val_casted x (set_vty s) ->
  assign_loc (globalenv q) (set_type s) m b (Ptrofs.add o (set_ofs s i)) (set_bf s) x m' ->
  exists ts', star (stepf function_entry1) (globalenv q) ts E0 ts' /\
    Transport.match_states BOK XOK q q (fun _ => true) (Returnstate Vundef k m') ts'.
Proof.
  intros BOK XOK q s f I R vargs k m b o i x m' ts MS EV VC AL.
  remember (Callstate (Internal f) vargs k m) as s0 eqn:E. revert E.
  destruct MS as [j f0 s1 k0 e le m0 tk te tle tm GM MI NB EM TM OK OKF MC
                 | j fd vargs0 k0 m0 tvargs tk tm e GM MI NB FD VL MC CC
                 | j v0 k0 m0 tv tk tm e GM MI NB VI MC]; intro E; try discriminate E.
  injection E as -> -> -> ->. subst.
  assert (CT: is_call_cont tk) by (eapply Transport.match_cont_is_call; eassumption).
  destruct (setter_call_inject q q eq_refl s f I R j _ _ b o i x m' _ tk VC AL MI VL CT)
    as (tm'' & ST & MI'').
  exists (Returnstate Vundef tk tm''). split; [exact ST|].
  apply Transport.ms_return with (j := j) (e := e).
  - exact GM.
  - exact MI''.
  - rewrite (SimplLocalsproof.assign_loc_nextblock _ _ _ _ _ _ _ _ AL). exact NB.
  - constructor.
  - exact MC.
Qed.
