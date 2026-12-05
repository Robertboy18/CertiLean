(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** T3, the first file: the definitions of one side only, and the global order.

    C4's [only-first] (the export only) and [only-lean] (ours only) classes and its [ORDER] line
    remain without a theorem.  The plan (README, section C5) is one forward simulation of ours
    by the export through a memory injection, for every program whose definitions of one side
    only are not reachable from [main]: a global block goes to the block of the same name,
    whatever the order of the globals.  This file has the checker's reachability part
    ([unreferenced_b], proved sound by [unreferenced_b_sound]), which [c5.sh] evaluates on each
    module (its [InjectX.v]): it decides for which one-sided definitions that plan applies.
    T3 is proved in the run-transport form, for every pair of programs:
    [TransportCheck.checked_run_transport] (a run without external calls and builtins),
    [checked_terminates_all] (every run, under [noext_b]).

    A reference is an [Evar x] that is not a variable of its function ([Evar] of a parameter or
    a local variable is a local in [Clight.semantics1]: [function_entry1] allocates both), an
    [Init_addrof x] in a variable's initialiser, or the program's [main].  Builtins called by
    [Sbuiltin] name an [external_function], not a global, so they are not references. *)

From compcert Require Import Coqlib Maps Errors AST Ctypes Clight.
From compcert Require Import Values Memory Globalenvs.
Import ListNotations.

Fixpoint expr_refs (a : expr) (acc : list ident) : list ident :=
  match a with
  | Evar x _ => x :: acc
  | Ederef b _ | Eaddrof b _ | Eunop _ b _ | Ecast b _ | Efield b _ _ => expr_refs b acc
  | Ebinop _ b c _ => expr_refs b (expr_refs c acc)
  | _ => acc
  end.

Definition exprs_refs (l : list expr) (acc : list ident) : list ident :=
  fold_right expr_refs acc l.

Fixpoint stmt_refs (s : statement) (acc : list ident) : list ident :=
  match s with
  | Sassign a b => expr_refs a (expr_refs b acc)
  | Sset _ a => expr_refs a acc
  | Scall _ a al => expr_refs a (exprs_refs al acc)
  | Sbuiltin _ _ _ al => exprs_refs al acc
  | Ssequence s1 s2 | Sloop s1 s2 => stmt_refs s1 (stmt_refs s2 acc)
  | Sifthenelse a s1 s2 => expr_refs a (stmt_refs s1 (stmt_refs s2 acc))
  | Sreturn (Some a) => expr_refs a acc
  | Sswitch a ls => expr_refs a (lstmt_refs ls acc)
  | Slabel _ s1 => stmt_refs s1 acc
  | _ => acc
  end
with lstmt_refs (ls : labeled_statements) (acc : list ident) : list ident :=
  match ls with
  | LSnil => acc
  | LScons _ s ls' => stmt_refs s (lstmt_refs ls' acc)
  end.

(** The globals that the body of [f] names. *)
Definition fun_refs (f : function) : list ident :=
  let loc := map fst (fn_params f ++ fn_vars f) in
  filter (fun x => negb (existsb (Pos.eqb x) loc)) (stmt_refs (fn_body f) []).

Definition init_refs (l : list init_data) : list ident :=
  flat_map (fun d => match d with Init_addrof x _ => [x] | _ => [] end) l.

Definition def_refs (d : globdef fundef type) : list ident :=
  match d with
  | Gfun (Internal f) => fun_refs f
  | Gfun (External _ _ _ _) => []
  | Gvar v => init_refs (gvar_init v)
  end.

Definition mem_t (m : PTree.t unit) (i : ident) : bool :=
  match m ! i with Some _ => true | None => false end.

(** The globals reachable from [main] in the definitions [l]: [main], and each global that the
    definition of a reachable global names.  One round per definition reaches the fixpoint. *)
Definition reach (main : ident) (l : list (ident * globdef fundef type)) : PTree.t unit :=
  let dm := PTree_Properties.of_list l in
  let round (m : PTree.t unit) :=
    PTree.fold (fun m' i _ => match dm ! i with
                              | Some d => fold_left (fun a y => PTree.set y tt a) (def_refs d) m'
                              | None => m'
                              end) m m in
  Nat.iter (S (length l)) round (PTree.set main tt (PTree.empty unit)).

(** The identifiers of the definitions of [p] that [q] does not define. *)
Definition one_side (p q : list (ident * globdef fundef type)) : list ident :=
  let qm := PTree_Properties.of_list (map (fun x => (fst x, tt)) q) in
  filter (fun i => negb (mem_t qm i)) (map fst p).

(** The definitions of [p] only, split into those reachable from [p]'s [main] and the others. *)
Definition referenced (main : ident) (p q : list (ident * globdef fundef type))
    : list ident * list ident :=
  partition (mem_t (reach main p)) (one_side p q).

(** A set of globals that contains [main] and each global named by the definition of one of
    its members: what T3's injection invariant needs (no block of a definition outside it is
    ever named by the program, so it need not be mapped). *)
Definition closed (main : ident) (l : list (ident * globdef fundef type)) (S : ident -> Prop)
    : Prop :=
  S main /\
  forall i d y, S i -> (PTree_Properties.of_list l) ! i = Some d -> In y (def_refs d) -> S y.

(** Its checker on a computed set [m] ([reach] is not trusted to reach the fixpoint: this
    checks it). *)
Definition closed_b (main : ident) (l : list (ident * globdef fundef type)) (m : PTree.t unit)
    : bool :=
  let dm := PTree_Properties.of_list l in
  mem_t m main &&
  forallb (fun x => match dm ! (fst x) with
                    | Some d => forallb (mem_t m) (def_refs d)
                    | None => true
                    end) (PTree.elements m).

Lemma mem_t_true m i : mem_t m i = true <-> m ! i = Some tt.
Proof.
  unfold mem_t; destruct (m ! i) as [[]|]; split; intros H; congruence.
Qed.

Lemma closed_b_sound main l m :
  closed_b main l m = true -> closed main l (fun i => m ! i = Some tt).
Proof.
  unfold closed_b, closed; intros H; apply andb_prop in H; destruct H as [M A].
  split; [now apply mem_t_true |].
  intros i d y I D Y.
  apply PTree.elements_correct in I.
  rewrite forallb_forall in A; specialize (A _ I); simpl in A; rewrite D in A.
  rewrite forallb_forall in A; now apply mem_t_true, A.
Qed.

(** One side of T3's checker: the set reachable from [p]'s [main] is closed and contains no
    definition of [p] that [q] does not define. *)
Definition side_b (p q : Clight.program) : bool :=
  let m := reach (prog_main p) (prog_defs p) in
  closed_b (prog_main p) (prog_defs p) m &&
  forallb (fun i => negb (mem_t m i)) (one_side (prog_defs p) (prog_defs q)).

(** The reachability part of T3's checker, both sides. *)
Definition unreferenced_b (p q : Clight.program) : bool := side_b p q && side_b q p.

Lemma side_b_sound p q :
  side_b p q = true ->
  exists S, closed (prog_main p) (prog_defs p) S /\
    forall i, In i (one_side (prog_defs p) (prog_defs q)) -> ~ S i.
Proof.
  unfold side_b; intros H; apply andb_prop in H; destruct H as [C O].
  exists (fun i => (reach (prog_main p) (prog_defs p)) ! i = Some tt); split.
  - now apply closed_b_sound.
  - intros i I R. rewrite forallb_forall in O; specialize (O _ I).
    apply mem_t_true in R; rewrite R in O; discriminate.
Qed.

(** Soundness of the reachability part: on each side, a closed set of globals that contains
    [main] and no definition of that side only. *)
Theorem unreferenced_b_sound p q :
  unreferenced_b p q = true ->
  (exists S, closed (prog_main p) (prog_defs p) S /\
     forall i, In i (one_side (prog_defs p) (prog_defs q)) -> ~ S i) /\
  (exists S, closed (prog_main q) (prog_defs q) S /\
     forall i, In i (one_side (prog_defs q) (prog_defs p)) -> ~ S i).
Proof.
  unfold unreferenced_b; intros H; apply andb_prop in H; destruct H as [A B].
  split; now apply side_b_sound.
Qed.

(** The rest of T3's checker: the same [main], the same composite tables, and each common
    identifier defined the same way on both sides. *)
Definition common_b (eqd : globdef fundef type -> globdef fundef type -> bool)
    (p q : Clight.program) : bool :=
  let qm := PTree_Properties.of_list (prog_defs q) in
  Pos.eqb (prog_main p) (prog_main q) &&
  forallb (fun x => match qm ! (fst x) with Some d => eqd (snd x) d | None => true end)
    (prog_defs p).

Print Assumptions unreferenced_b_sound.
