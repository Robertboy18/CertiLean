(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The checks that discharge the program premises of the short path
    (compose/ShortPath.v, [lean_asm_behaves_unique_of_calls]) by
    computation.

    R1, the program: [program_of_lean u] (Program.v) is
    [Ctypes.make_program] at the translated composite definitions,
    definitions, public names and main identifier of the Lean input [u].
    The translations ([list_of_lean], [entry_of_lean], [positive_of_lean],
    [composite_of_lean]) are total functions; the one check that
    [make_program] performs is [build_composite_env] on the translated
    composite definitions.  So:

    - [checked_of_build]: if [build_composite_env] succeeds at [ce] on the
      translated composite definitions of [u], then [program_of_lean u =
      OK cp] for a [cp] whose fields are the translated fields of [u] and
      whose composite environment is [ce].
    - [composites_check u]: [build_composite_env] of the translated
      composite definitions succeeds, as a boolean;
      [program_of_lean_of_check]: [composites_check u = true] gives
      [program_of_lean u = OK cp] with those fields, so a computation of
      the boolean discharges the first premise of
      [lean_asm_behaves_unique_of_calls].
    - [program_of_lean_fields]: the fields of every [cp] with
      [program_of_lean u = OK cp]; a check stated on the fields of [u]
      then holds at that [cp].

    R3, the program premises: [bridge_check cp R] is one boolean over
    the converted program [cp] and a boolean [R] on the external functions
    a run may call (the externals of (B) and (D)).  It computes the
    identifiers reachable from [prog_main] through the calls
    ([bridge_reach cp]: from [prog_main], the identifiers that the calls of
    the internal functions at the identifiers so far name, as many rounds
    as [cp] has definitions) and checks, at every reachable identifier
    that [prog_defmap cp] maps to a function: an internal function has its
    body in [stmt_fragment_b] (FragmentCheck.v) and every call of the body
    names, by a variable of function type that is neither a parameter nor
    a local variable, a reachable identifier ([call_target_b]); an external
    function passes [R].  It checks that [prog_main] is an internal or
    external function of type [int (void)] ([main_type_b]) and that
    [Genv.init_mem] succeeds ([globals_init_b], ClightEq.v).

    - [ids_check_sound]: at every list [ids] of identifiers that holds
      [prog_main], the function check at [ids] ([funs_check]), the type
      of [prog_main] ([main_check]) and [globals_init_b] give
      [bridge_premises cp R (allowed_at cp ids)] (the functions at
      [ids]): at [E := env_in], the program premises of
      [lean_asm_behaves_unique_of_calls] (ShortPath.v): the fragment and
      the calls of every internal function in [A], the entry invariant,
      the externals in [A] restricted to [R], [prog_main]'s function in
      [A], and an initial state of [cp].  EntryCheck.v applies it at the
      appended entry.
    - [bridge_check_sound]: its corollary at [ids := bridge_reach cp]
      ([A := bridge_allowed cp]): [bridge_check cp R = true] gives
      [bridge_premises cp R (bridge_allowed cp)].
    - The fixpoint of [reach_from]: [reach_from_closed]: at
      every list [keys] that holds each identifier with callees,
      [reach_from dm n ids] is closed under the callees
      ([callees_closed]) once [n] exceeds the number of [keys] outside
      [ids]; [reach_from_within]: from inside a closed list, [reach_from]
      stays inside it; [fun_check_b_retarget]: [fun_check_b] at [ids]
      holds at every list that holds the call targets of the function.
      EntryCheck.v's
      [entry_bridge_check] uses them.
    - The premise that is not a boolean: the step of an external function
      that [R] admits ([step1_lean_matched], a statement on the Lean
      runtime's semantics of the call) stays a premise; ShortPath.v's
      [lean_asm_behaves_unique_of_check] takes it at the externals [R]
      admits.

    The file names the imported Lean constants by their paths in
    Bridge.ImportStep (it defines no module alias, so [Print Assumptions]
    names the flags of the import as compose/trusted-assumptions.txt
    does). *)
From compcert Require Import Coqlib Maps Errors AST Ctypes Clight Globalenvs.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Program Bridge.Layout Bridge.Emitted Bridge.Initial
  Bridge.FragmentCheck Bridge.ClightEq.

Local Abbreviation LProgramInput := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput.

(** * R1: the program *)

(** The translated fields of an input. *)
Definition program_fields (u : LProgramInput) (cp : program) : Prop :=
  prog_types cp = list_of_lean composite_of_lean (Bridge.ImportStep.compositeTypes u) /\
  prog_defs cp = list_of_lean entry_of_lean (Bridge.ImportStep.definitions u) /\
  prog_public cp = list_of_lean positive_of_lean (Bridge.ImportStep.publicNames u) /\
  prog_main cp = positive_of_lean (Bridge.ImportStep.main u).

(** Every program of an input has the input's translated fields. *)
Lemma program_of_lean_fields u cp : program_of_lean u = OK cp -> program_fields u cp.
Proof.
  intros P. apply make_program_fields in P. destruct P as (T & D & Pb & M & _).
  exact (conj T (conj D (conj Pb M))).
Qed.

Theorem checked_of_build u ce :
  build_composite_env (list_of_lean composite_of_lean (Bridge.ImportStep.compositeTypes u)) = OK ce ->
  exists cp, program_of_lean u = OK cp /\ program_fields u cp /\ prog_comp_env cp = ce.
Proof.
  intros B. destruct (program_of_lean u) as [cp|e] eqn:P.
  - exists cp. split; [reflexivity|]. split; [exact (program_of_lean_fields u cp P)|].
    apply make_program_fields in P. destruct P as (_ & _ & _ & _ & E).
    rewrite B in E. injection E as E. symmetry. exact E.
  - exfalso. apply make_program_error in P. rewrite B in P. discriminate P.
Qed.

(** CompCert's composite check of the translated composite definitions,
    as a boolean. *)
Definition composites_check (u : LProgramInput) : bool :=
  match build_composite_env (list_of_lean composite_of_lean (Bridge.ImportStep.compositeTypes u)) with
  | OK _ => true
  | Error _ => false
  end.

Theorem program_of_lean_of_check u :
  composites_check u = true -> exists cp, program_of_lean u = OK cp /\ program_fields u cp.
Proof.
  unfold composites_check.
  destruct (build_composite_env (list_of_lean composite_of_lean (Bridge.ImportStep.compositeTypes u)))
    as [ce|e] eqn:B; [|discriminate].
  intros _. destruct (checked_of_build u ce B) as (cp & P & F & _). exists cp. exact (conj P F).
Qed.

(** * R3: the program premises *)

(** The function expressions of the calls of a statement. *)
Fixpoint stmt_callees (s : statement) : list expr :=
  match s with
  | Scall _ a _ => a :: nil
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_callees s1 ++ stmt_callees s2
  | Slabel _ s1 => stmt_callees s1
  | Sswitch _ sl => labeled_callees sl
  | _ => nil
  end
with labeled_callees (sl : labeled_statements) : list expr :=
  match sl with
  | LSnil => nil
  | LScons _ s sl1 => stmt_callees s ++ labeled_callees sl1
  end.

(** [stmt_calls] holds if [call_ok] holds at every function expression
    of the calls. *)
Fixpoint stmt_calls_of_callees ge A E f s {struct s} :
  (forall a, In a (stmt_callees s) -> call_ok ge A E f a) -> stmt_calls ge A E f s
with labeled_calls_of_callees ge A E f sl {struct sl} :
  (forall a, In a (labeled_callees sl) -> call_ok ge A E f a) -> labeled_calls ge A E f sl.
Proof.
  - destruct s; cbn [stmt_callees stmt_calls]; intros H; try exact I;
      try (split;
        [ apply stmt_calls_of_callees; intros a Ia; apply H, in_or_app; left; exact Ia
        | apply stmt_calls_of_callees; intros a Ia; apply H, in_or_app; right; exact Ia ]);
      first
        [ apply H; left; reflexivity
        | apply stmt_calls_of_callees; exact H
        | apply labeled_calls_of_callees; exact H ].
  - destruct sl; cbn [labeled_callees labeled_calls]; intros H; [exact I|]. split;
      [ apply stmt_calls_of_callees; intros a Ia; apply H, in_or_app; left; exact Ia
      | apply labeled_calls_of_callees; intros a Ia; apply H, in_or_app; right; exact Ia ].
Qed.

(** A call that [call_ok_of_defmap] (Emitted.v) admits: the function
    expression is a variable of function type, neither a parameter nor a
    local variable of [f], at an identifier of [ids]. *)
Definition call_target_b (f : function) (ids : list ident) (a : expr) : bool :=
  match a with
  | Evar id ty =>
      negb (in_b id (var_names (fn_params f ++ fn_vars f))) &&
      match access_mode ty with By_reference => true | _ => false end && in_b id ids
  | _ => false
  end.

Definition call_target (a : expr) : list ident := match a with Evar id _ => id :: nil | _ => nil end.

(** The identifiers that the calls of the internal function at [id]
    name. *)
Definition callees_of (dm : PTree.t (globdef fundef type)) (id : ident) : list ident :=
  match dm ! id with
  | Some (Gfun (Internal f)) => flat_map call_target (stmt_callees (fn_body f))
  | _ => nil
  end.

Definition add_new (ids new : list ident) : list ident :=
  fold_left (fun acc x => if in_b x acc then acc else acc ++ x :: nil) new ids.

Fixpoint reach_from (dm : PTree.t (globdef fundef type)) (n : nat) (ids : list ident) : list ident :=
  match n with
  | O => ids
  | S n => reach_from dm n (add_new ids (flat_map (callees_of dm) ids))
  end.

Lemma add_new_incl new : forall ids x, In x ids -> In x (add_new ids new).
Proof.
  unfold add_new. induction new as [|y new IH]; intros ids x I; cbn [fold_left]; [exact I|].
  apply IH. destruct (in_b y ids); [exact I | apply in_or_app; left; exact I].
Qed.

Lemma reach_from_incl dm n : forall ids x, In x ids -> In x (reach_from dm n ids).
Proof. induction n as [|n IH]; intros ids x I; cbn [reach_from]; [exact I | apply IH, add_new_incl, I]. Qed.

(** The type [int (void)] of [initial_state]. *)
Definition main_type_b (fd : fundef) : bool :=
  match type_of_fundef fd with
  | Tfunction nil (Tint I32 Signed (mk_attr false None)) (mkcallconv None false false) => true
  | _ => false
  end.

Lemma main_type_b_sound fd : main_type_b fd = true -> type_of_fundef fd = Tfunction nil type_int32s cc_default.
Proof.
  unfold main_type_b. destruct (type_of_fundef fd); intros H; try discriminate H.
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end.
  reflexivity.
Qed.

(** The allowed external functions, as a boolean. *)
Definition external_check : Type := external_function -> list type -> type -> calling_convention -> bool.

Definition fun_check_b (R : external_check) (ids : list ident) (fd : fundef) : bool :=
  match fd with
  | Internal f => stmt_fragment_b f (fn_body f) && forallb (call_target_b f ids) (stmt_callees (fn_body f))
  | External ef tys ty cc => R ef tys ty cc
  end.

(** [add_new] at a nonempty list of new identifiers. *)
Lemma add_new_cons ids y new :
  add_new ids (y :: new) = add_new (if in_b y ids then ids else ids ++ y :: nil) new.
Proof. reflexivity. Qed.

(** The members of [add_new ids new] are those of [ids] and [new]. *)
Lemma add_new_in new : forall ids x, In x (add_new ids new) -> In x ids \/ In x new.
Proof.
  induction new as [|y new IH]; intros ids x I; [left; exact I|].
  rewrite add_new_cons in I. destruct (IH _ _ I) as [J|J]; [|right; right; exact J].
  revert J. destruct (in_b y ids); intros J; [left; exact J|].
  apply in_app_or in J as [J|[<-|[]]]; [left; exact J | right; left; reflexivity].
Qed.

Lemma add_new_new new : forall ids x, In x new -> In x (add_new ids new).
Proof.
  induction new as [|y new IH]; intros ids x I; [destruct I|]. rewrite add_new_cons.
  destruct I as [->|I]; [|exact (IH _ _ I)].
  apply add_new_incl. destruct (in_b x ids) eqn:B;
    [exact (proj1 (in_b_iff x ids) B) | apply in_or_app; right; left; reflexivity].
Qed.

Lemma add_new_all new : forall ids, (forall x, In x new -> In x ids) -> add_new ids new = ids.
Proof.
  induction new as [|y new IH]; intros ids H; [reflexivity|]. rewrite add_new_cons.
  rewrite (proj2 (in_b_iff y ids) (H y (or_introl eq_refl))).
  apply IH. intros x I. exact (H x (or_intror I)).
Qed.

(** * The fixpoint of [reach_from] *)

(** A list of identifiers that contains the callees of each member. *)
Definition callees_closed (dm : PTree.t (globdef fundef type)) (ids : list ident) : Prop :=
  forall x y, In x ids -> In y (callees_of dm x) -> In y ids.

(** At a closed list, [reach_from] adds nothing. *)
Lemma reach_from_fix dm n : forall ids, callees_closed dm ids -> reach_from dm n ids = ids.
Proof.
  induction n as [|n IH]; intros ids C; [reflexivity|]. cbn [reach_from].
  rewrite add_new_all; [exact (IH ids C)|].
  intros y I. apply in_flat_map in I as (x & Ix & Iy). exact (C x y Ix Iy).
Qed.

(** From a list inside a closed list [S], [reach_from] stays inside [S]. *)
Lemma reach_from_within dm S (C : callees_closed dm S) n :
  forall ids, (forall x, In x ids -> In x S) -> forall x, In x (reach_from dm n ids) -> In x S.
Proof.
  induction n as [|n IH]; intros ids H; cbn [reach_from]; [exact H|].
  apply IH. intros x I. apply add_new_in in I as [I|I]; [exact (H x I)|].
  apply in_flat_map in I as (z & Iz & Ix). exact (C z x (H z Iz) Ix).
Qed.

(** The members of [keys] outside [ids]. *)
Definition unreached (keys ids : list ident) : nat := length (filter (fun k => negb (in_b k ids)) keys).

Lemma filter_length_le (f g : ident -> bool) keys :
  (forall k, f k = true -> g k = true) -> (length (filter f keys) <= length (filter g keys))%nat.
Proof.
  intros H. induction keys as [|k keys IH]; cbn [filter length]; [lia|].
  destruct (f k) eqn:F; [rewrite (H k F); cbn [length]; lia|]. destruct (g k); cbn [length]; lia.
Qed.

Lemma filter_length_lt (f g : ident -> bool) keys k :
  (forall k, f k = true -> g k = true) -> In k keys -> f k = false -> g k = true ->
  (length (filter f keys) < length (filter g keys))%nat.
Proof.
  intros H. induction keys as [|k' keys IH]; intros I F G; [destruct I|]. cbn [filter length].
  pose proof (filter_length_le f g keys H) as L.
  destruct I as [->|I]; [rewrite F, G; cbn [length]; lia|].
  specialize (IH I F G). destruct (f k') eqn:F'; [rewrite (H k' F'); cbn [length]; lia|].
  destruct (g k'); cbn [length]; lia.
Qed.

(** The fixpoint lemma: at every list [keys] that contains each
    identifier with callees in [dm], [reach_from dm n ids] is closed
    under callees once [n] exceeds the number of [keys] outside [ids]:
    each round either reaches a new key or adds only identifiers without
    callees, after which the list is closed. *)
Theorem reach_from_closed dm keys (K : forall x y, In y (callees_of dm x) -> In x keys) :
  forall n ids, (unreached keys ids < n)%nat -> callees_closed dm (reach_from dm n ids).
Proof.
  induction n as [|n IH]; intros ids Hn; [lia|]. cbn [reach_from].
  set (ids' := add_new ids (flat_map (callees_of dm) ids)).
  destruct (existsb (fun k => negb (in_b k ids) && in_b k ids') keys) eqn:B.
  - apply IH. apply existsb_exists in B as (k & Ik & Bk). cbv beta in Bk. apply andb_prop in Bk as [B1 B2].
    assert (L : (unreached keys ids' < unreached keys ids)%nat).
    { unfold unreached. apply (filter_length_lt _ _ keys k); cbv beta.
      - intros k' F. destruct (in_b k' ids) eqn:E; [|reflexivity].
        apply in_b_iff in E.
        rewrite (proj2 (in_b_iff k' ids') (add_new_incl (flat_map (callees_of dm) ids) ids k' E)) in F.
        discriminate F.
      - exact Ik.
      - rewrite B2. reflexivity.
      - exact B1. }
    lia.
  - assert (C : callees_closed dm ids').
    { intros x y Ix Iy. apply (add_new_new (flat_map (callees_of dm) ids) ids y). apply in_flat_map. exists x. split; [|exact Iy].
      destruct (in_b x ids) eqn:E; [exact (proj1 (in_b_iff _ _) E)|].
      assert (T : existsb (fun k => negb (in_b k ids) && in_b k ids') keys = true).
      { apply existsb_exists. exists x. split; [exact (K x y Iy)|]. cbv beta.
        rewrite E, (proj2 (in_b_iff x ids') Ix). reflexivity. }
      congruence. }
    rewrite (reach_from_fix dm n ids' C). exact C.
Qed.

(** The calls of an internal function that passes [fun_check_b] at [ids]
    name identifiers of [ids]. *)
Lemma fun_check_b_callees R ids f y :
  fun_check_b R ids (Internal f) = true -> In y (flat_map call_target (stmt_callees (fn_body f))) -> In y ids.
Proof.
  cbn [fun_check_b]. intros H I. apply andb_prop in H as [_ H]. rewrite forallb_forall in H.
  apply in_flat_map in I as (a & Ia & Iy). specialize (H a Ia).
  destruct a; cbn [call_target In] in Iy; try contradiction. destruct Iy as [<-|[]].
  cbn [call_target_b] in H. apply andb_prop in H as [_ H]. exact (proj1 (in_b_iff _ _) H).
Qed.

(** [fun_check_b] at [ids] gives [fun_check_b] at every list that
    contains the callees of the function. *)
Lemma fun_check_b_retarget R ids ids' fd :
  (forall f y, fd = Internal f -> In y (flat_map call_target (stmt_callees (fn_body f))) -> In y ids') ->
  fun_check_b R ids fd = true -> fun_check_b R ids' fd = true.
Proof.
  intros S. destruct fd as [f|ef tys ty cc]; cbn [fun_check_b]; [|exact (fun H => H)].
  intros H. apply andb_prop in H as [H1 H2]. rewrite H1. cbn [andb].
  rewrite forallb_forall in *. intros a Ia. specialize (H2 a Ia).
  destruct a; try discriminate H2. cbn [call_target_b] in *.
  apply andb_prop in H2 as [H2 _]. rewrite H2. cbn [andb].
  apply in_b_iff, (S f _ eq_refl), in_flat_map. eexists. split; [exact Ia | left; reflexivity].
Qed.

(** The function check at the identifiers [ids] that [dm] maps to a
    function, and the main check: [dm] maps [main] to a function of type
    [int (void)]. *)
Definition funs_check (R : external_check) (dm : PTree.t (globdef fundef type)) (ids : list ident) : bool :=
  forallb (fun id => match dm ! id with Some (Gfun fd) => fun_check_b R ids fd | _ => true end) ids.

Definition main_check (dm : PTree.t (globdef fundef type)) (main : ident) : bool :=
  match dm ! main with Some (Gfun fd) => main_type_b fd | _ => false end.

(** The check at the definitions and the main identifier of a program. *)
Definition bridge_check_at (R : external_check) (defs : list (ident * globdef fundef type)) (main : ident) :
    bool :=
  let dm := PTree_Properties.of_list defs in
  funs_check R dm (reach_from dm (length defs) (main :: nil)) && main_check dm main && globals_init_b defs.

Definition bridge_check (cp : Clight.program) (R : external_check) : bool :=
  bridge_check_at R (Ctypes.prog_defs cp) (Ctypes.prog_main cp).

(** The functions at the identifiers [ids] of a program. *)
Definition allowed_at (cp : Clight.program) (ids : list ident) (fd : fundef) : Prop :=
  exists id, In id ids /\ (prog_defmap cp) ! id = Some (Gfun fd).

(** The identifiers reachable from [prog_main], and the functions at
    them. *)
Definition bridge_reach (cp : Clight.program) : list ident :=
  reach_from (prog_defmap cp) (length (Ctypes.prog_defs cp)) (Ctypes.prog_main cp :: nil).

Definition bridge_allowed (cp : Clight.program) : fundef -> Prop := allowed_at cp (bridge_reach cp).

(** The program premises of [lean_asm_behaves_unique_of_calls]
    (ShortPath.v) at the allowed functions [A] and [E := env_in], with
    the externals in [A] restricted to [R]: the fragment and the calls of
    every internal function in [A], the entry invariant, the externals in
    [A], [prog_main]'s function in [A], and an initial state of [cp]. *)
Definition bridge_premises (cp : Clight.program) (R : external_check) (A : fundef -> Prop) : Prop :=
  (forall f, A (Internal f) ->
     stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A env_in f (fn_body f)) /\
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> env_in f e) /\
  (forall ef tys ty cc, A (External ef tys ty cc) -> R ef tys ty cc = true) /\
  (forall fd, (prog_defmap cp) ! (Ctypes.prog_main cp) = Some (Gfun fd) -> A fd) /\
  (exists S0, initial_state cp S0).

(** Soundness at every list [ids] that contains [prog_main]: the function
    check at [ids], the main check and [globals_init_b] give the program
    premises at [A := allowed_at cp ids]. *)
Theorem ids_check_sound (cp : Clight.program) R ids :
  funs_check R (prog_defmap cp) ids = true -> In (Ctypes.prog_main cp) ids ->
  main_check (prog_defmap cp) (Ctypes.prog_main cp) = true -> globals_init_b (Ctypes.prog_defs cp) = true ->
  bridge_premises cp R (allowed_at cp ids).
Proof.
  intros Hf Im Hm Hi. unfold funs_check, Clight.fundef in Hf. rewrite forallb_forall in Hf.
  assert (Fd : forall id fd, In id ids -> (prog_defmap cp) ! id = Some (Gfun fd) -> fun_check_b R ids fd = true).
  { intros id fd I D. specialize (Hf id I). cbv beta in Hf. rewrite D in Hf. exact Hf. }
  split; [|split; [|split; [|split]]].
  - intros f (id & I & D). pose proof (Fd id _ I D) as F. cbn [fun_check_b] in F.
    apply andb_prop in F as [F1 F2]. split; [exact (stmt_fragment_b_sound f _ F1)|].
    apply stmt_calls_of_callees. intros a Ia. rewrite forallb_forall in F2. specialize (F2 a Ia).
    destruct a; try discriminate F2. cbn [call_target_b] in F2.
    apply andb_prop in F2 as [F2 F4]. apply andb_prop in F2 as [F2 F3].
    apply call_ok_of_defmap.
    + intros N. apply in_b_iff in N. rewrite N in F2. discriminate F2.
    + destruct (access_mode t); try discriminate F3. reflexivity.
    + intros fd D'. exists i. split; [exact (proj1 (in_b_iff _ _) F4) | exact D'].
  - intros f vargs m e le m' Fe. exact (function_entry1_env_in _ f vargs m e le m' Fe).
  - intros ef tys ty cc (id & I & D). exact (Fd id _ I D).
  - intros fd D. exists (Ctypes.prog_main cp). exact (conj Im D).
  - unfold main_check, Clight.fundef in Hm.
    destruct ((prog_defmap cp) ! (Ctypes.prog_main cp)) as [[fd|v]|] eqn:D; try discriminate Hm.
    destruct (init_mem_of_globals_init_b cp Hi) as [m0 Hm0].
    destruct (proj1 (Genv.find_def_symbol cp (Ctypes.prog_main cp) (Gfun fd)) D) as (b & Hb & Hd).
    exists (Callstate fd nil Kstop m0).
    econstructor; [exact Hm0 | exact Hb | exact (proj2 (Genv.find_funct_ptr_iff _ b _) Hd) |
      exact (main_type_b_sound fd Hm)].
Qed.

(** Soundness of the whole-program check: [ids_check_sound] at the
    identifiers reachable from [prog_main]. *)
Corollary bridge_check_sound cp R : bridge_check cp R = true -> bridge_premises cp R (bridge_allowed cp).
Proof.
  unfold bridge_check, bridge_check_at. cbv zeta. intros H.
  apply andb_prop in H as [H Hi]. apply andb_prop in H as [Hf Hm].
  exact (ids_check_sound cp R (bridge_reach cp) Hf (reach_from_incl _ _ (Ctypes.prog_main cp :: nil) _ (or_introl eq_refl)) Hm Hi).
Qed.

Check checked_of_build.
Check program_of_lean_of_check.
Print Assumptions checked_of_build.
Print Assumptions program_of_lean_of_check.
Check ids_check_sound.
Check bridge_check_sound.
Print Assumptions ids_check_sound.
Print Assumptions bridge_check_sound.
Check reach_from_closed.
Print Assumptions reach_from_closed.
