(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The translation and the check of a checked program with a function
    appended as its [main] (at every checked
    program; the Lean construction is [EndToEnd.entryProgram],
    LeanCodegen/EndToEnd/Entry.lean).

    [EndToEnd.entryProgram p entry fn] is [p] with the internal function
    [fn] appended at [entry] to its definitions and made its [main]; the
    composite types and the public names of [p] stay.  At every checked
    program [p], identifier [entry] and Lean function [fn]:

    - [entry_program_of_lean]: if the input of [p] translates to [cp]
      ([program_of_lean], Program.v), then the input of the entry program
      translates to a [cq] whose definitions are those of [cp] with
      [(positive_of_lean entry, Gfun (Internal (function_of_lean fn)))]
      appended, whose [main] is [positive_of_lean entry], and whose
      composite types, composite environment and public names are those
      of [cp].  The translation of the entry program fails exactly when
      that of [p] fails (the composite types are the same).
    - [entry_check R u fn]: one boolean over the input [u] of [p] and
      [fn], with no reference to [entry]: the function check
      ([funs_check], BridgeCheck.v) at the identifiers reachable in the
      definitions of [u] from the call targets of [fn]'s body
      ([entry_callees]), the function check of [fn] itself at those
      identifiers, [fn]'s type [int (void)] ([main_type_b]), and
      [globals_init_b] at the definitions of [u].
    - [entry_bridge_check]: if the input of [p] translates
      and [entry_check R (input p) fn = true], then [bridge_check cq R =
      true] at the translated entry program [cq]: the identifiers that
      [entry_check] checks, with [entry], are closed under the callees of
      [cq], and [reach_from] from [entry] reaches a closed list within
      the rounds that [bridge_check] runs ([reach_from_closed],
      BridgeCheck.v).  No freshness of [entry] is used: the appended
      definition shadows any definition of [p] at [entry] in
      [prog_defmap].
    - [entry_check_arguments], a family over argument lists:
      at the entry [callEntry callee temp f args] (the C0 wrapper of
      LeanCodegen/EmitC/ZeroParameterMain.lean, the call of [callee] on
      the constants of [args]), [entry_check R u] is the same at every
      two argument lists with the same Clight types ([args.map
      scalarCType]): it reads the constants only through their types
      ([entry_check_at_erase], at every function: the check is the same
      after the values of the constant call arguments are erased).

    The file names the imported Lean constants by their paths in
    Bridge.ImportStep (no module alias). *)
From compcert Require Import Coqlib Maps Integers Floats Errors AST Ctypes Cop Clight Globalenvs.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Expr Bridge.Function Bridge.Program Bridge.Statement Bridge.Initial
  Bridge.FragmentCheck Bridge.BridgeCheck Bridge.ClightEq.

Local Abbreviation LCheckedProgram := Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_CheckedProgram.
Local Abbreviation LInput p := (Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LProgramInput := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_ProgramInput.
Local Abbreviation LEntryProgram := Bridge.ImportStep.LeanCodegen_EndToEnd_entryProgram.

(** * The translation *)

Lemma of_list_snoc {A} (l : list (ident * A)) x g :
  PTree_Properties.of_list (l ++ (x, g) :: nil) = PTree.set x g (PTree_Properties.of_list l).
Proof. unfold PTree_Properties.of_list. rewrite fold_left_app. reflexivity. Qed.

Theorem entry_program_of_lean p cp entry fn :
  program_of_lean (LInput p) = OK cp ->
  exists cq, program_of_lean (LInput (LEntryProgram p entry fn)) = OK cq /\
    prog_defs cq = prog_defs cp ++ (positive_of_lean entry, Gfun (Internal (function_of_lean fn))) :: nil /\
    prog_main cq = positive_of_lean entry /\ prog_public cq = prog_public cp /\
    prog_types cq = prog_types cp /\ prog_comp_env cq = prog_comp_env cp.
Proof.
  intros P. pose proof (make_program_fields _ _ _ _ _ P) as (T & D & Pb & _ & B).
  destruct (checked_of_build (LInput (LEntryProgram p entry fn)) (prog_comp_env cp) B)
    as (cq & Q & (T' & D' & Pb' & M') & E).
  exists cq. split; [exact Q|]. split; [|split; [exact M'|split; [|split]]].
  - rewrite D', D. exact (list_of_lean_app entry_of_lean _ _).
  - rewrite Pb', Pb. reflexivity.
  - rewrite T', T. reflexivity.
  - exact E.
Qed.

(** * The check *)

(** The identifiers that the calls of a function name. *)
Definition entry_callees (fe : function) : list ident := flat_map call_target (stmt_callees (fn_body fe)).

Definition entry_check_at (R : external_check) (defs : list (ident * globdef fundef type)) (fe : function) : bool :=
  let dm := PTree_Properties.of_list defs in
  let ids := reach_from dm (length defs) (entry_callees fe) in
  funs_check R dm ids && fun_check_b R ids (Internal fe) && main_type_b (Internal fe) && globals_init_b defs.

Definition entry_check (R : external_check) (u : LProgramInput) fn : bool :=
  entry_check_at R (list_of_lean entry_of_lean (Bridge.ImportStep.definitions u)) (function_of_lean fn).

(** [globals_init_b] holds after appending a function. *)
Lemma globals_init_b_snoc {F V} (defs : list (ident * globdef F V)) x (fd : F) :
  globals_init_b defs = true -> globals_init_b (defs ++ (x, Gfun fd) :: nil) = true.
Proof.
  unfold globals_init_b. rewrite !forallb_forall. intros H d Id.
  apply in_app_or in Id as [Id|[<-|[]]]; [|reflexivity].
  specialize (H d Id). destruct (snd d) as [|v]; [reflexivity|].
  apply andb_prop in H as [H1 H2]. rewrite H1. cbn [andb].
  unfold init_data_symbols_b in *. rewrite forallb_forall in *. intros i Ii. specialize (H2 i Ii).
  destruct i; try reflexivity. rewrite existsb_exists in *. destruct H2 as (y & Iy & Ey).
  exists y. rewrite map_app. exact (conj (in_or_app _ _ _ (or_introl Iy)) Ey).
Qed.

(** The whole-program check at the entry program (every checked program
    [p], identifier [entry] and Lean function [fn]):
    if the input of [p] translates and [entry_check R (input p) fn =
    true], then [bridge_check cq R = true] at the translation [cq] of the
    entry program.  The identifiers that [entry_check] checks, with
    [entry], form a list closed under the callees of [cq]
    ([callees_closed], BridgeCheck.v); [reach_from] from [entry] stays in
    it ([reach_from_within]) and is closed after [length (prog_defs cq)]
    rounds ([reach_from_closed]: [entry] is one of the defined
    identifiers), so each function it reaches passes [fun_check_b] there
    ([fun_check_b_retarget]).  No freshness of [entry] is used. *)
Theorem entry_bridge_check p cp R entry fn cq :
  program_of_lean (LInput p) = OK cp -> entry_check R (LInput p) fn = true ->
  program_of_lean (LInput (LEntryProgram p entry fn)) = OK cq -> bridge_check cq R = true.
Proof.
  intros P C Q. destruct (entry_program_of_lean p cp entry fn P) as (cq' & Q' & D & M & _).
  rewrite Q in Q'. injection Q' as <-.
  destruct (program_of_lean_fields _ cp P) as (_ & Dp & _).
  unfold entry_check, entry_check_at in C. rewrite <- Dp in C. cbv zeta in C.
  change (PTree_Properties.of_list (prog_defs cp)) with (prog_defmap cp) in C.
  set (fe := function_of_lean fn) in *. set (e := positive_of_lean entry) in *.
  set (ids := reach_from (prog_defmap cp) (length (prog_defs cp)) (entry_callees fe)) in *.
  apply andb_prop in C as [C Hi]. apply andb_prop in C as [C Hm]. apply andb_prop in C as [Hf He].
  assert (Dm : prog_defmap cq = PTree.set e (Gfun (Internal fe)) (prog_defmap cp)).
  { change (PTree_Properties.of_list (prog_defs cq) = PTree.set e (Gfun (Internal fe)) (prog_defmap cp)).
    rewrite D. exact (of_list_snoc _ _ _). }
  assert (Fd : forall id fd, In id (e :: ids) -> (prog_defmap cq) ! id = Some (Gfun fd) ->
    fun_check_b R ids fd = true).
  { intros id fd I. rewrite Dm. destruct (peq id e) as [->|Ne].
    - rewrite PTree.gss. intros G. injection G as <-. exact He.
    - rewrite PTree.gso by exact Ne. destruct I as [I|I]; [congruence|].
      unfold funs_check in Hf. rewrite forallb_forall in Hf. specialize (Hf id I). cbv beta in Hf.
      unfold Clight.fundef in Hf |- *.
      destruct ((prog_defmap cp) ! id) as [[fd'|v]|]; intros G; try discriminate G.
      injection G as <-. exact Hf. }
  assert (Cl : callees_closed (prog_defmap cq) (e :: ids)).
  { intros x y I. unfold callees_of. unfold Clight.fundef.
    destruct ((prog_defmap cq) ! x) as [[[f|]|]|] eqn:G; try (intros []).
    intros Iy. right. exact (fun_check_b_callees R ids f y (Fd x _ I G) Iy). }
  set (keys := map fst (prog_defs cq)).
  assert (K : forall x y, In y (callees_of (prog_defmap cq) x) -> In x keys).
  { intros x y. unfold callees_of. unfold Clight.fundef.
    destruct ((prog_defmap cq) ! x) as [[[f|]|]|] eqn:G; try (intros []). intros _.
    apply PTree_Properties.in_of_list in G. exact (in_map fst _ _ G). }
  assert (U : (unreached keys (e :: nil) < length (prog_defs cq))%nat).
  { assert (T : forall l : list ident, filter (fun _ => true) l = l)
      by (intros l; induction l as [|a l IH]; [reflexivity | cbn [filter]; rewrite IH; reflexivity]).
    assert (Lk : length (prog_defs cq) = length (filter (fun _ => true) keys))
      by (rewrite T; unfold keys; rewrite length_map; reflexivity).
    rewrite Lk. unfold unreached. apply (filter_length_lt _ _ keys e); cbv beta.
    - intros _ _. reflexivity.
    - unfold keys. rewrite D, map_app. apply in_or_app. right. left. reflexivity.
    - rewrite (proj2 (in_b_iff e (e :: nil)) (or_introl eq_refl)). reflexivity.
    - reflexivity. }
  pose proof (reach_from_closed _ keys K _ _ U) as Rc.
  assert (Rw : forall x, In x (reach_from (prog_defmap cq) (length (prog_defs cq)) (e :: nil)) -> In x (e :: ids)).
  { apply (reach_from_within _ _ Cl). intros x [<-|[]]. left. reflexivity. }
  unfold bridge_check, bridge_check_at. cbv zeta.
  change (PTree_Properties.of_list (prog_defs cq)) with (prog_defmap cq). rewrite M.
  apply andb_true_intro. split; [apply andb_true_intro; split|].
  - unfold funs_check. rewrite forallb_forall. intros id I. cbv beta. unfold Clight.fundef.
    destruct ((prog_defmap cq) ! id) as [[fd|v]|] eqn:G; try reflexivity.
    apply (fun_check_b_retarget R ids); [|exact (Fd id fd (Rw id I) G)].
    intros f y -> Iy. apply (Rc id y I). unfold callees_of. unfold Clight.fundef. rewrite G. exact Iy.
  - unfold main_check. rewrite Dm, PTree.gss. exact Hm.
  - rewrite D. exact (globals_init_b_snoc _ _ _ Hi).
Qed.

(** * The check does not read the values of the argument constants *)

(** An expression with the value of a constant erased (its type stays). *)
Definition const_erase (a : expr) : expr :=
  match a with
  | Econst_int _ t => Econst_int Int.zero t
  | Econst_long _ t => Econst_long Int64.zero t
  | Econst_float _ t => Econst_float Float.zero t
  | Econst_single _ t => Econst_single Float32.zero t
  | _ => a
  end.

(** A statement with the values of the constant arguments of its calls
    erased, and a function with its body erased. *)
Fixpoint stmt_erase (s : statement) : statement :=
  match s with
  | Scall o a al => Scall o a (map const_erase al)
  | Ssequence s1 s2 => Ssequence (stmt_erase s1) (stmt_erase s2)
  | Sifthenelse a s1 s2 => Sifthenelse a (stmt_erase s1) (stmt_erase s2)
  | Sloop s1 s2 => Sloop (stmt_erase s1) (stmt_erase s2)
  | Slabel l s1 => Slabel l (stmt_erase s1)
  | Sswitch a sl => Sswitch a (labeled_erase sl)
  | _ => s
  end
with labeled_erase (sl : labeled_statements) : labeled_statements :=
  match sl with
  | LSnil => LSnil
  | LScons c s sl1 => LScons c (stmt_erase s) (labeled_erase sl1)
  end.

Definition fn_erase (f : function) : function :=
  mkfunction (fn_return f) (fn_callconv f) (fn_params f) (fn_vars f) (fn_temps f) (stmt_erase (fn_body f)).

Lemma args_fragment_b_erase al : forall tl, args_fragment_b (map const_erase al) tl = args_fragment_b al tl.
Proof.
  induction al as [|a al IH]; intros [|t tl]; try reflexivity.
  cbn [map args_fragment_b]. rewrite IH. destruct a; reflexivity.
Qed.

Fixpoint stmt_erase_callees s : stmt_callees (stmt_erase s) = stmt_callees s
with labeled_erase_callees sl : labeled_callees (labeled_erase sl) = labeled_callees sl.
Proof.
  - destruct s; cbn [stmt_erase stmt_callees]; try reflexivity;
      rewrite ?stmt_erase_callees, ?labeled_erase_callees; reflexivity.
  - destruct sl; cbn [labeled_erase labeled_callees]; [reflexivity|].
    rewrite stmt_erase_callees, labeled_erase_callees. reflexivity.
Qed.

Fixpoint stmt_erase_fragment f s {struct s} : stmt_fragment_b f (stmt_erase s) = stmt_fragment_b f s
with labeled_erase_fragment f sl {struct sl} : labeled_fragment_b f (labeled_erase sl) = labeled_fragment_b f sl.
Proof.
  - destruct s; cbn [stmt_erase stmt_fragment_b]; rewrite ?stmt_erase_fragment, ?labeled_erase_fragment;
      try reflexivity.
    unfold state_head_b. destruct (classify_fun (typeof e)); rewrite ?args_fragment_b_erase; reflexivity.
  - destruct sl; cbn [labeled_erase labeled_fragment_b]; [reflexivity|].
    rewrite stmt_erase_fragment, labeled_erase_fragment. reflexivity.
Qed.

(** [stmt_fragment_b] reads the function only through its return type. *)
Fixpoint stmt_fragment_b_return f f' s {struct s} :
  fn_return f = fn_return f' -> stmt_fragment_b f s = stmt_fragment_b f' s
with labeled_fragment_b_return f f' sl {struct sl} :
  fn_return f = fn_return f' -> labeled_fragment_b f sl = labeled_fragment_b f' sl.
Proof.
  - intros E. destruct s; cbn [stmt_fragment_b];
      rewrite ?(stmt_fragment_b_return f f' _ E), ?(labeled_fragment_b_return f f' _ E); try reflexivity.
    destruct o; [|reflexivity]. unfold state_head_b, head_fragment_b. rewrite E. reflexivity.
  - intros E. destruct sl; cbn [labeled_fragment_b]; [reflexivity|].
    rewrite (stmt_fragment_b_return f f' _ E), (labeled_fragment_b_return f f' _ E). reflexivity.
Qed.

(** [entry_check_at] at every list of definitions and every function
    [fe] reads the constant arguments of [fe]'s calls only through their
    types. *)
Theorem entry_check_at_erase R defs fe : entry_check_at R defs (fn_erase fe) = entry_check_at R defs fe.
Proof.
  unfold entry_check_at. cbv zeta.
  change (entry_callees (fn_erase fe)) with (flat_map call_target (stmt_callees (stmt_erase (fn_body fe)))).
  rewrite stmt_erase_callees. fold (entry_callees fe).
  cbn [fun_check_b]. change (fn_body (fn_erase fe)) with (stmt_erase (fn_body fe)).
  rewrite stmt_erase_callees, (stmt_fragment_b_return (fn_erase fe) fe _ eq_refl), stmt_erase_fragment.
  reflexivity.
Qed.

Local Abbreviation LScalar := Bridge.ImportStep.LeanCodegen_Runtime_Scalar.
Local Abbreviation LCType := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_CType.
Local Abbreviation LExpr := Bridge.ImportStep.LeanCodegen_CompCert_V318_Clight_Expr.
Local Abbreviation LScalarCType := Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_scalarCType.
Local Abbreviation LScalarConstant := Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_scalarConstant.
Local Abbreviation LCallEntry := Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_callEntry.
Local Abbreviation LMap A B := (Bridge.ImportStep.List_map_inst3 A B).

Lemma lean_map_cons {A B} (g : A -> B) x l :
  LMap A B g (Bridge.ImportStep.List_cons_inst1 _ x l) = Bridge.ImportStep.List_cons_inst1 _ (g x) (LMap A B g l).
Proof. reflexivity. Qed.

(** Two scalars of the same Clight type have the same erased constant. *)
Lemma scalar_constant_erase s s' :
  LScalarCType s = LScalarCType s' -> const_erase (expr_of_lean (LScalarConstant s)) = const_erase (expr_of_lean (LScalarConstant s')).
Proof.
  destruct s, s'; intros H; try reflexivity; exfalso; apply (f_equal type_of_lean) in H; lazy in H; discriminate H.
Qed.

(** The body of [callEntry callee temp function arguments]: the call of
    [callee] on the constants of [arguments], then the return. *)
Lemma call_entry_shape callee temp f : exists o a s2, forall args,
  fn_body (function_of_lean (LCallEntry callee temp f args)) =
  Ssequence (Ssequence Sskip (Scall o a (list_of_lean expr_of_lean (LMap LScalar LExpr LScalarConstant args)))) s2.
Proof. do 3 eexists. intros args. reflexivity. Qed.

(** THE FAMILY OVER ARGUMENT LISTS: [entry_check] at the entry
    [callEntry callee temp f args] (every input [u], external check [R],
    callee, temporary and function) is the same at every two argument
    lists of the same Clight types: it reads the constants that the entry
    passes only through their types. *)
Theorem entry_check_arguments R u callee temp f args args' :
  LMap LScalar LCType LScalarCType args = LMap LScalar LCType LScalarCType args' ->
  entry_check R u (LCallEntry callee temp f args) = entry_check R u (LCallEntry callee temp f args').
Proof.
  intros H. unfold entry_check.
  rewrite <- (entry_check_at_erase R _ (function_of_lean (LCallEntry callee temp f args))),
    <- (entry_check_at_erase R _ (function_of_lean (LCallEntry callee temp f args'))).
  f_equal. destruct (call_entry_shape callee temp f) as (o & a & s2 & B).
  unfold fn_erase. rewrite (B args), (B args'). f_equal. cbn [stmt_erase]. do 3 f_equal.
  revert args' H. induction args as [|s args IH]; intros [|s' args'] H; try discriminate H; [reflexivity|].
  rewrite !lean_map_cons in H. rewrite !lean_map_cons. injection H as Hs Ha. cbn [list_of_lean map].
  rewrite (IH args' Ha), (scalar_constant_erase s s' Hs). reflexivity.
Qed.

Check entry_program_of_lean.
Print Assumptions entry_program_of_lean.
Check entry_bridge_check.
Check entry_check_at_erase.
Check entry_check_arguments.
Print Assumptions entry_bridge_check.
Print Assumptions entry_check_at_erase.
Print Assumptions entry_check_arguments.
