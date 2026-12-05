(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Two assembly programs that differ only in the order of their definitions simulate each other
    (the permutation step of the assembly route)

  For EVERY two x86-64 [Asm.program]s [p] and [q] with
  - [DEFS]: [Permutation (prog_defs p) (prog_defs q)],
  - [PUB]: [prog_public p = prog_public q],
  - [MAIN]: [prog_main p = prog_main q],
  - [NOREP]: [list_norepet (prog_defs_names p)],
  and the premise [EXT : extcall_zero_delta] on CompCert's [external_call],
  [perm_asm_sim] gives [forward_simulation (Asm.semantics p) (Asm.semantics q)].

  The simulation relation [match_states] keeps a memory injection [j] that grows along the
  execution ([match_inj j m1 m2]):
  - [glob_inject j] of [p]'s and [q]'s environments (BuiltinInject.v);
  - [Genv.find_def] equal along [j];
  - every offset of [j] zero;
  - both next blocks at or above the environments';
  - [Mem.inject j m1 m2];
  - every register of the first state injects by [j] into the same register of the second
    (PermStep.v's [regset_inject]).
  It starts at PermDefs.v's [perm_meminj] and [perm_init_mem]. Events.v's [symbols_inject]
  holds at every [j] of the relation ([match_inj_symbols]): the public symbols come from
  [perm_symbols_inject], and the volatile blocks from the equal [Genv.find_def].
  - [exec_instr_inject]: every instruction step.
  - The builtin step evaluates its arguments by BuiltinInject.v's [eval_builtin_args_inject]
    and runs [external_call] by [EXT].
  - The external-function step reads its arguments by PermStep.v's [extcall_arguments_inject]
    and runs [external_call] by [EXT].
  - The final states are related by PermStep.v's [final_state_inject].

  [EXT] ([extcall_zero_delta] of PermExt.v): [external_call], at every external
  function and every two symbol environments related by [symbols_inject f], maps injected
  arguments and memories under a zero-offset [f] to an injected result at a zero-offset [f'].
  It is the form of [ec_mem_inject] (CompCert's [external_call_mem_inject]) with two extra
  conjuncts: [zero_delta f] as a premise and [zero_delta f'] as a conclusion.
  - Zero offsets are needed because [Pfreeframe] frees the range [0, sz) of the block in [RSP] on
    both sides.
  - PermStep.v's [builtin_step_inject] and [external_step_inject] give a larger injection with no
    offset fact, so they are not used here.
  - No property of [external_call] but [EXT] is used: after a builtin or an external
    function both next blocks are at or above the environments' by [glob_next] (every block below
    an environment's next block is the block of a name, which the injection maps, so it is valid in
    both new memories), not by Events.v's [external_call_nextblock]; so no theorem here depends on
    Events.v's axioms [external_functions_properties] and [inline_assembly_properties].
  - [perm_asm_sim_prog]: the same with [EXT] only at the external functions of
    [p] ([prog_efs p]: those of its external definitions and of the builtin instructions of its
    internal functions; every external function that a step of [p] calls is one of them, by
    [prog_efs_external] and [prog_efs_builtin]); [perm_asm_sim] is its corollary, and the step is
    [perm_step_of]. PermProg.v discharges the premise at every program whose external functions
    CompCert's semantics defines by proof.
  - [perm_asm_sim_over]: [perm_asm_sim] with [EXT] from PermExt.v's [extcall_zero_delta_of_over],
    under the per-family premise [ext_zero_over external_functions_sem inline_assembly_sem]
    (OPEN at CompCert's two parameter families: PermExt.v's [ext_zero_satisfiable] shows only that
    the per-family condition is satisfiable, at two other families).
  Neither theorem is on a release route. *)

From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events.
From compcert Require Import Smallstep Locations Conventions Asm.
From compcert Require Op.
Require Import Bridge.BuiltinInject Bridge.PermDefs Bridge.PermInit Bridge.PermStep Bridge.PermExt.

Local Open Scope asm.

Lemma reg_vint j rs1 rs2 r n : regset_inject j rs1 rs2 -> rs1 r = Vint n -> rs2 r = Vint n.
Proof. intros R E. generalize (R r). rewrite E. intros X. inversion X; congruence. Qed.

Lemma reg_vlong j rs1 rs2 r n : regset_inject j rs1 rs2 -> rs1 r = Vlong n -> rs2 r = Vlong n.
Proof. intros R E. generalize (R r). rewrite E. intros X. inversion X; congruence. Qed.

(** A pointer register at a zero-offset injection. *)
Lemma reg_ptr_inject j rs1 rs2 r b ofs :
  zero_delta j -> regset_inject j rs1 rs2 -> rs1 r = Vptr b ofs ->
  exists b', j b = Some (b', 0) /\ rs2 r = Vptr b' ofs.
Proof.
  intros Z R P. generalize (R r). rewrite P.
  destruct (rs2 r) as [| | | | | b' o'] eqn:P2; intros X; inv X.
  match goal with H : j b = Some (b', ?d) |- _ =>
    assert (d = 0) by (eapply Z; eauto); subst d; exists b'; split; [exact H|] end.
  rewrite Ptrofs.add_zero. reflexivity.
Qed.

Lemma inject_of_bool j b : Val.inject j (Val.of_bool b) (Val.of_bool b).
Proof. destruct b; constructor. Qed.

(** A condition of [rs1] has the same value at [rs2]. *)
Lemma eval_testcond_inject j rs1 rs2 c b :
  regset_inject j rs1 rs2 -> eval_testcond c rs1 = Some b -> eval_testcond c rs2 = Some b.
Proof.
  intros R. destruct c; simpl;
  repeat match goal with
  | |- context [rs1 ?r] =>
      let X := fresh "X" in destruct (rs1 r) eqn:X;
      try (let EE := fresh in intro EE; discriminate EE);
      try rewrite (reg_vint _ _ _ _ _ R X)
  end; auto.
Qed.

Lemma cmov_inject j rs1 rs2 c r1 rd :
  regset_inject j rs1 rs2 ->
  Val.inject j (match eval_testcond c rs1 with Some b => if b then rs1 r1 else rs1 rd | None => Vundef end)
               (match eval_testcond c rs2 with Some b => if b then rs2 r1 else rs2 rd | None => Vundef end).
Proof.
  intros R. destruct (eval_testcond c rs1) as [b|] eqn:T; [|constructor].
  rewrite (eval_testcond_inject _ _ _ _ _ R T). destruct b; apply R.
Qed.

Lemma setcc_inject j rs1 rs2 c :
  regset_inject j rs1 rs2 ->
  Val.inject j (Val.of_optbool (eval_testcond c rs1)) (Val.of_optbool (eval_testcond c rs2)).
Proof.
  intros R. destruct (eval_testcond c rs1) as [b|] eqn:T; [|constructor].
  rewrite (eval_testcond_inject _ _ _ _ _ R T). destruct b; constructor.
Qed.

Ltac cmp_ptr_tac :=
  first [ solve [eapply Mem.valid_pointer_inject_val; eauto]
        | solve [eapply Mem.weak_valid_pointer_inject_val; eauto]
        | solve [eapply Mem.weak_valid_pointer_inject_no_overflow; eauto]
        | solve [eapply Mem.different_pointers_inject; eauto] ].

Lemma cmpu_inject j m1 m2 c v1 v2 v1' v2' :
  Mem.inject j m1 m2 -> Val.inject j v1 v1' -> Val.inject j v2 v2' ->
  Val.inject j (Val.cmpu (Mem.valid_pointer m1) c v1 v2) (Val.cmpu (Mem.valid_pointer m2) c v1' v2').
Proof.
  intros MI V1 V2. unfold Val.cmpu.
  destruct (Val.cmpu_bool (Mem.valid_pointer m1) c v1 v2) as [b|] eqn:C; [|constructor].
  assert (C' : Val.cmpu_bool (Mem.valid_pointer m2) c v1' v2' = Some b).
  { eapply Val.cmpu_bool_inject; try eassumption; intros; cmp_ptr_tac. }
  rewrite C'. destruct b; constructor.
Qed.

Lemma cmplu_inject j m1 m2 c v1 v2 v1' v2' :
  Mem.inject j m1 m2 -> Val.inject j v1 v1' -> Val.inject j v2 v2' ->
  Val.inject j (Val.maketotal (Val.cmplu (Mem.valid_pointer m1) c v1 v2))
               (Val.maketotal (Val.cmplu (Mem.valid_pointer m2) c v1' v2')).
Proof.
  intros MI V1 V2. unfold Val.cmplu.
  destruct (Val.cmplu_bool (Mem.valid_pointer m1) c v1 v2) as [b|] eqn:C; [|constructor].
  assert (C' : Val.cmplu_bool (Mem.valid_pointer m2) c v1' v2' = Some b).
  { eapply Val.cmplu_bool_inject; try eassumption; intros; cmp_ptr_tac. }
  rewrite C'. destruct b; constructor.
Qed.

Lemma compare_ints_inject j m1 m2 x1 y1 x2 y2 rs1 rs2 :
  Mem.inject j m1 m2 -> Val.inject j x1 x2 -> Val.inject j y1 y2 -> regset_inject j rs1 rs2 ->
  regset_inject j (compare_ints x1 y1 rs1 m1) (compare_ints x2 y2 rs2 m2).
Proof.
  intros MI X Y R. unfold compare_ints.
  apply regset_inject_set; [|constructor].
  apply regset_inject_set; [| inv X; inv Y; simpl; constructor].
  apply regset_inject_set;
    [| generalize (Val.sub_inject _ _ _ _ _ X Y); generalize (Val.sub x1 y1) (Val.sub x2 y2);
       intros a b A; inv A; simpl; constructor].
  apply regset_inject_set; [| apply cmpu_inject; auto].
  apply regset_inject_set; [exact R | apply cmpu_inject; auto].
Qed.

Lemma compare_longs_inject j m1 m2 x1 y1 x2 y2 rs1 rs2 :
  Mem.inject j m1 m2 -> Val.inject j x1 x2 -> Val.inject j y1 y2 -> regset_inject j rs1 rs2 ->
  regset_inject j (compare_longs x1 y1 rs1 m1) (compare_longs x2 y2 rs2 m2).
Proof.
  intros MI X Y R. unfold compare_longs.
  apply regset_inject_set; [|constructor].
  apply regset_inject_set; [| inv X; inv Y; simpl; constructor].
  apply regset_inject_set;
    [| generalize (Val.subl_inject _ _ _ _ _ X Y); generalize (Val.subl x1 y1) (Val.subl x2 y2);
       intros a b A; inv A; simpl; constructor].
  apply regset_inject_set; [| apply cmplu_inject; auto].
  apply regset_inject_set; [exact R | apply cmplu_inject; auto].
Qed.

Lemma compare_floats_inject j vx1 vy1 vx2 vy2 rs1 rs2 :
  Val.inject j vx1 vx2 -> Val.inject j vy1 vy2 -> regset_inject j rs1 rs2 ->
  regset_inject j (compare_floats vx1 vy1 rs1) (compare_floats vx2 vy2 rs2).
Proof.
  intros X Y R. unfold compare_floats.
  destruct vx1; destruct vy1;
  try (inv X; inv Y; cbn [undef_regs];
       repeat apply regset_inject_set; auto; first [apply inject_of_bool | constructor]; fail);
  destruct vx2; destruct vy2; cbn [undef_regs]; repeat apply regset_inject_set; auto; constructor.
Qed.

Lemma compare_floats32_inject j vx1 vy1 vx2 vy2 rs1 rs2 :
  Val.inject j vx1 vx2 -> Val.inject j vy1 vy2 -> regset_inject j rs1 rs2 ->
  regset_inject j (compare_floats32 vx1 vy1 rs1) (compare_floats32 vx2 vy2 rs2).
Proof.
  intros X Y R. unfold compare_floats32.
  destruct vx1; destruct vy1;
  try (inv X; inv Y; cbn [undef_regs];
       repeat apply regset_inject_set; auto; first [apply inject_of_bool | constructor]; fail);
  destruct vx2; destruct vy2; cbn [undef_regs]; repeat apply regset_inject_set; auto; constructor.
Qed.

Lemma storev_nextblock chunk m a v m' :
  Mem.storev chunk m a v = Some m' -> Mem.nextblock m' = Mem.nextblock m.
Proof.
  intros S. destruct a; try (cbn in S; discriminate S).
  exact (Mem.nextblock_store _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ S)).
Qed.

(** No definition of an environment sits at a block that is not valid in a memory whose next
    block is at or above the environment's. *)
Lemma find_def_fresh {F V : Type} (g : Genv.t F V) m b :
  Ple (Genv.genv_next g) (Mem.nextblock m) -> ~ Mem.valid_block m b -> Genv.find_def g b = None.
Proof.
  intros L NV. destruct (Genv.find_def g b) eqn:FD; auto. elim NV. unfold Mem.valid_block.
  eapply Plt_Ple_trans; [eapply Genv.genv_defs_range; exact FD | exact L].
Qed.

(** Every block below the next block of a program's environment is the block of one of its
    names, when no name is defined twice: [Genv.add_global] puts each definition at the next block
    under its name, and a later definition rebinds no earlier name. *)
Lemma genv_block_symbol {F V : Type} (pr : AST.program F V) b :
  list_norepet (prog_defs_names pr) -> Plt b (Genv.genv_next (Genv.globalenv pr)) ->
  exists id, Genv.find_symbol (Genv.globalenv pr) id = Some b.
Proof.
  assert (G : forall (l : list (ident * globdef F V)) (g : Genv.t F V),
            list_norepet (map fst l) ->
            (forall b, Plt b (Genv.genv_next g) ->
               exists id, Genv.find_symbol g id = Some b /\ ~ In id (map fst l)) ->
            forall b, Plt b (Genv.genv_next (Genv.add_globals g l)) ->
            exists id, Genv.find_symbol (Genv.add_globals g l) id = Some b).
  { induction l as [|[id d] l IH]; intros g N H b0 L.
    - destruct (H b0 L) as (id & S & _). exists id; exact S.
    - change (Genv.add_globals g ((id, d) :: l)) with (Genv.add_globals (Genv.add_global g (id, d)) l) in *.
      simpl in N. inversion N as [|? ? NI N']; subst.
      apply IH; [exact N' | | exact L].
      intros b1 L1. unfold Genv.add_global in L1; simpl in L1.
      unfold Genv.find_symbol, Genv.add_global; simpl.
      destruct (Plt_succ_inv _ _ L1) as [L2|E].
      + destruct (H b1 L2) as (id1 & S & NI1).
        exists id1. rewrite PTree.gso by (intro E; subst id1; apply NI1; left; reflexivity).
        split; [exact S | intro I; apply NI1; right; exact I].
      + subst b1. exists id. rewrite PTree.gss. split; [reflexivity | exact NI]. }
  intros N L. unfold Genv.globalenv in *. eapply G; [exact N | | exact L].
  intros b1 L1. exfalso. unfold Genv.empty_genv in L1; simpl in L1. exact (Pos.nlt_1_r _ L1).
Qed.

(** [Ple n k] when every block below [n] is below [k]. *)
Lemma ple_of_below n k : (forall b, Plt b n -> Plt b k) -> Ple n k.
Proof.
  intros H. destruct (plt k n) as [L|L]; [elim (Plt_strict k); exact (H k L) | unfold Ple; apply Pos.le_nlt; exact L].
Qed.

(** The external functions of an assembly program [pr], in the order of [prog_defs pr]: that of
    each external definition and those of the builtin instructions of each internal function
    ([def_efs], [code_efs]). *)
Definition code_efs (c : code) : list external_function :=
  flat_map (fun i => match i with Pbuiltin ef _ _ => ef :: nil | _ => nil end) c.

Definition def_efs (gd : globdef fundef unit) : list external_function :=
  match gd with
  | Gfun (External ef) => ef :: nil
  | Gfun (Internal f) => code_efs (fn_code f)
  | Gvar _ => nil
  end.

Definition prog_efs (pr : Asm.program) : list external_function :=
  flat_map (fun d => def_efs (snd d)) (prog_defs pr).

(** An instruction that [find_instr] finds in a code is in it. *)
Lemma find_instr_in ofs c i : find_instr ofs c = Some i -> In i c.
Proof.
  revert ofs. induction c as [|i0 c IH]; intros ofs F; simpl in F; [discriminate|].
  revert F. destruct (zeq ofs 0); intros F; [inv F; left; reflexivity | right; exact (IH _ F)].
Qed.

(** The external function of an external definition at a block of [pr]'s environment is one of
    [prog_efs pr]. *)
Lemma prog_efs_external (pr : Asm.program) b ef :
  Genv.find_funct_ptr (Genv.globalenv pr) b = Some (External ef) -> In ef (prog_efs pr).
Proof.
  intros F. assert (A : exists id, In (id, Gfun (External ef)) (prog_defs pr))
    by (eapply Genv.find_funct_ptr_inversion; eauto).
  destruct A as (id & IN). unfold prog_efs. apply in_flat_map.
  exists (id, Gfun (External ef)). split; [exact IN | simpl; auto].
Qed.

(** The external function of a builtin instruction of an internal function at a block of [pr]'s
    environment is one of [prog_efs pr]. *)
Lemma prog_efs_builtin (pr : Asm.program) b f ofs ef args res :
  Genv.find_funct_ptr (Genv.globalenv pr) b = Some (Internal f) ->
  find_instr ofs (fn_code f) = Some (Pbuiltin ef args res) -> In ef (prog_efs pr).
Proof.
  intros F FI. assert (A : exists id, In (id, Gfun (Internal f)) (prog_defs pr))
    by (eapply Genv.find_funct_ptr_inversion; eauto).
  destruct A as (id & IN). unfold prog_efs. apply in_flat_map.
  exists (id, Gfun (Internal f)). split; [exact IN|].
  change (In ef (code_efs (fn_code f))). unfold code_efs. apply in_flat_map.
  exists (Pbuiltin ef args res). split; [exact (find_instr_in _ _ _ FI) | simpl; auto].
Qed.

Section PERM_ASM.

Variables p q : Asm.program.
Hypothesis DEFS : Permutation (prog_defs p) (prog_defs q).
Hypothesis PUB : prog_public p = prog_public q.
Hypothesis MAIN : prog_main p = prog_main q.
Hypothesis NOREP : list_norepet (prog_defs_names p).
Hypothesis EXT : extcall_zero_delta.

Let ge := Genv.globalenv p.
Let tge := Genv.globalenv q.

(** The invariant on the injection [j] and the two memories. *)
Record match_inj (j : meminj) (m1 m2 : mem) : Prop := {
  pi_glob : glob_inject j ge tge;
  pi_def : forall b b' d, j b = Some (b', d) -> Genv.find_def ge b = Genv.find_def tge b';
  pi_zero : zero_delta j;
  pi_next1 : Ple (Genv.genv_next ge) (Mem.nextblock m1);
  pi_next2 : Ple (Genv.genv_next tge) (Mem.nextblock m2);
  pi_inj : Mem.inject j m1 m2 }.

Lemma eval_addrmode32_inject j rs1 rs2 a :
  glob_inject j ge tge -> regset_inject j rs1 rs2 ->
  Val.inject j (eval_addrmode32 ge a rs1) (eval_addrmode32 tge a rs2).
Proof.
  intros G R. destruct a as [base ofs const]. unfold eval_addrmode32.
  apply Val.add_inject.
  - destruct base; [apply R | constructor].
  - apply Val.add_inject.
    + destruct ofs as [[r sc]|]; [|constructor].
      destruct (zeq sc 1); [apply R|]. destruct (R r); simpl; constructor.
    + destruct const as [n|[id o]]; [constructor | exact (symbol_address_glob _ _ _ G id o)].
Qed.

Lemma eval_addrmode64_inject j rs1 rs2 a :
  glob_inject j ge tge -> regset_inject j rs1 rs2 ->
  Val.inject j (eval_addrmode64 ge a rs1) (eval_addrmode64 tge a rs2).
Proof.
  intros G R. destruct a as [base ofs const]. unfold eval_addrmode64.
  apply Val.addl_inject.
  - destruct base; [apply R | constructor].
  - apply Val.addl_inject.
    + destruct ofs as [[r sc]|]; [|constructor].
      destruct (zeq sc 1); [apply R|]. destruct (R r); simpl; constructor.
    + destruct const as [n|[id o]]; [constructor | exact (symbol_address_glob _ _ _ G id o)].
Qed.

Lemma eval_addrmode_inject j rs1 rs2 a :
  glob_inject j ge tge -> regset_inject j rs1 rs2 ->
  Val.inject j (eval_addrmode ge a rs1) (eval_addrmode tge a rs2).
Proof.
  intros G R. unfold eval_addrmode. destruct Archi.ptr64;
  [apply eval_addrmode64_inject | apply eval_addrmode32_inject]; assumption.
Qed.

Lemma volatile_eq b b' :
  Genv.find_def ge b = Genv.find_def tge b' -> Genv.block_is_volatile tge b' = Genv.block_is_volatile ge b.
Proof. intros E. unfold Genv.block_is_volatile, Genv.find_var_info. rewrite E. reflexivity. Qed.

(** Events.v's [symbols_inject] holds at every injection of the relation. *)
Lemma match_inj_symbols j m1 m2 : match_inj j m1 m2 -> symbols_inject j ge tge.
Proof.
  intros [G D Z N1 N2 I].
  assert (PS : symbols_inject (perm_meminj p q) ge tge) by (eapply perm_symbols_inject; eauto).
  destruct PS as (P1 & _).
  split; [exact P1|]. split; [|split].
  - intros id b1 b2 delta J FS. destruct (G id b1 FS) as (b' & FS' & J'). rewrite J' in J. inv J.
    split; auto.
  - intros id b1 _ FS. destruct (G id b1 FS) as (b' & FS' & J'). exists b'; split; auto.
  - intros b1 b2 delta J. exact (volatile_eq _ _ (D _ _ _ J)).
Qed.

Lemma find_funct_ptr_inject j m1 m2 b b' d fd :
  match_inj j m1 m2 -> j b = Some (b', d) -> Genv.find_funct_ptr ge b = Some fd ->
  Genv.find_funct_ptr tge b' = Some fd.
Proof.
  intros MI J F. unfold Genv.find_funct_ptr in *. rewrite <- (pi_def _ _ _ MI _ _ _ J). exact F.
Qed.

(** The next blocks of two memories related by [j'] are at or above the environments' when
    [glob_inject j' ge tge] holds: every block of [ge] below its next block is the block of a name
    ([genv_block_symbol] at [NOREP]), which [j'] maps, so it is valid in [m1']; every block of [tge]
    below its next block is the block of a name ([perm_norepet]), the image by [j'] of that name's
    block of [ge] ([perm_symbol]), so it is valid in [m2']. No property of an external call is
    used: after a builtin or an external function, [EXT]'s injection gives both bounds. *)
Lemma glob_next j' m1' m2' :
  glob_inject j' ge tge -> Mem.inject j' m1' m2' ->
  Ple (Genv.genv_next ge) (Mem.nextblock m1') /\ Ple (Genv.genv_next tge) (Mem.nextblock m2').
Proof.
  intros G I. split; apply ple_of_below; intros b L.
  - destruct (genv_block_symbol p b NOREP L) as (id & S).
    destruct (G id b S) as (b' & _ & J).
    exact (Mem.valid_block_inject_1 _ _ _ _ _ _ J I).
  - assert (NQ : list_norepet (prog_defs_names q)) by (eapply perm_norepet; eauto).
    destruct (genv_block_symbol q b NQ L) as (id & S).
    destruct (proj2 (perm_symbol p q DEFS NOREP id) (ex_intro _ b S)) as (b0 & S0).
    destruct (G id b0 S0) as (b' & S' & J).
    change (Genv.find_symbol (Genv.globalenv q) id = Some b') in S'.
    assert (E : b' = b) by congruence. subst b'.
    exact (Mem.valid_block_inject_2 _ _ _ _ _ _ J I).
Qed.

(** The relation after a step whose injection [j'] grows [j] separately from [m1] and [m2], with
    zero offsets, and relates the new memories (every step; the next blocks by [glob_next]). *)
Lemma match_inj_call j j' m1 m2 m1' m2' :
  match_inj j m1 m2 -> inject_incr j j' -> inject_separated j j' m1 m2 -> zero_delta j' ->
  Mem.inject j' m1' m2' -> match_inj j' m1' m2'.
Proof.
  intros MI INC SEP Z' I'.
  assert (G' : glob_inject j' ge tge) by (eapply glob_inject_incr; [exact INC | exact (pi_glob _ _ _ MI)]).
  destruct (glob_next j' m1' m2' G' I') as (N1' & N2').
  destruct MI as [G D Z N1 N2 I].
  constructor.
  - exact G'.
  - intros b b' d J'. destruct (j b) as [[b0 d0]|] eqn:J.
    + rewrite (INC _ _ _ J) in J'. inv J'. eapply D; eauto.
    + destruct (SEP _ _ _ J J') as (V1 & V2).
      rewrite (find_def_fresh ge m1 b N1 V1), (find_def_fresh tge m2 b' N2 V2). reflexivity.
  - exact Z'.
  - exact N1'.
  - exact N2'.
  - exact I'.
Qed.

(** [match_inj_call] with two next-block premises, which the proof does not use. *)
Lemma match_inj_step j j' m1 m2 m1' m2' :
  match_inj j m1 m2 -> inject_incr j j' -> inject_separated j j' m1 m2 -> zero_delta j' ->
  Ple (Mem.nextblock m1) (Mem.nextblock m1') -> Ple (Mem.nextblock m2) (Mem.nextblock m2') ->
  Mem.inject j' m1' m2' -> match_inj j' m1' m2'.
Proof. intros MI INC SEP Z' _ _ I'. exact (match_inj_call j j' m1 m2 m1' m2' MI INC SEP Z' I'). Qed.

Lemma match_inj_mem j m1 m2 m1' m2' :
  match_inj j m1 m2 ->
  Ple (Mem.nextblock m1) (Mem.nextblock m1') -> Ple (Mem.nextblock m2) (Mem.nextblock m2') ->
  Mem.inject j m1' m2' -> match_inj j m1' m2'.
Proof.
  intros MI L1 L2 I'.
  eapply match_inj_step; [exact MI | apply inject_incr_refl | | exact (pi_zero _ _ _ MI)
                         | exact L1 | exact L2 | exact I'].
  intros b b' d J J'. congruence.
Qed.

Ltac stuck := let EE := fresh "EE" in intro EE; simpl in EE; discriminate EE.

Lemma exec_load_inject j m1 m2 rs1 rs2 chunk a rd rs1' m1' :
  match_inj j m1 m2 -> regset_inject j rs1 rs2 ->
  exec_load ge chunk m1 a rs1 rd = Next rs1' m1' ->
  exists j' rs2' m2', exec_load tge chunk m2 a rs2 rd = Next rs2' m2' /\
    match_inj j' m1' m2' /\ regset_inject j' rs1' rs2'.
Proof.
  intros MI RI. unfold exec_load.
  destruct (Mem.loadv chunk m1 (eval_addrmode ge a rs1)) as [v|] eqn:L; [|stuck].
  destruct (Mem.loadv_inject _ _ _ _ _ _ _ (pi_inj _ _ _ MI) L
              (eval_addrmode_inject j rs1 rs2 a (pi_glob _ _ _ MI) RI)) as (v' & L' & V).
  rewrite L'. intros EE; inv EE. exists j; eexists; exists m2. split; [reflexivity|]. split; [exact MI|].
  apply regset_inject_nextinstr_nf, regset_inject_set; auto.
Qed.

Lemma exec_store_inject j m1 m2 rs1 rs2 chunk a r1 dl rs1' m1' :
  match_inj j m1 m2 -> regset_inject j rs1 rs2 ->
  exec_store ge chunk m1 a rs1 r1 dl = Next rs1' m1' ->
  exists j' rs2' m2', exec_store tge chunk m2 a rs2 r1 dl = Next rs2' m2' /\
    match_inj j' m1' m2' /\ regset_inject j' rs1' rs2'.
Proof.
  intros MI RI. unfold exec_store.
  destruct (Mem.storev chunk m1 (eval_addrmode ge a rs1) (rs1 r1)) as [m1a|] eqn:S; [|stuck].
  destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ (pi_inj _ _ _ MI) S
              (eval_addrmode_inject j rs1 rs2 a (pi_glob _ _ _ MI) RI) (RI r1)) as (m2a & S' & I').
  rewrite S'. intros EE; inv EE. exists j; eexists; exists m2a. split; [reflexivity|]. split.
  - eapply match_inj_mem; [exact MI | | | exact I'];
    [rewrite (storev_nextblock _ _ _ _ _ S) | rewrite (storev_nextblock _ _ _ _ _ S')]; apply Ple_refl.
  - apply regset_inject_nextinstr_nf, regset_inject_undef_regs; auto.
Qed.

Lemma goto_label_inject j m1 m2 rs1 rs2 f lbl rs1' m1' :
  match_inj j m1 m2 -> regset_inject j rs1 rs2 ->
  goto_label f lbl rs1 m1 = Next rs1' m1' ->
  exists j' rs2' m2', goto_label f lbl rs2 m2 = Next rs2' m2' /\
    match_inj j' m1' m2' /\ regset_inject j' rs1' rs2'.
Proof.
  intros MI RI. unfold goto_label.
  destruct (label_pos lbl 0 (fn_code f)) as [pos|]; [|stuck].
  destruct (rs1 PC) as [| | | | | b ofs] eqn:P; try stuck.
  destruct (reg_ptr_inject _ _ _ _ _ _ (pi_zero _ _ _ MI) RI P) as (b' & J & P'). rewrite P'.
  intros EE; inv EE. exists j; eexists; exists m2. split; [reflexivity|]. split; [exact MI|].
  apply regset_inject_set; auto. econstructor; [exact J | symmetry; apply Ptrofs.add_zero].
Qed.

Lemma allocframe_inject j m1 m2 rs1 rs2 f sz ofs_ra ofs_link rs1' m1' :
  match_inj j m1 m2 -> regset_inject j rs1 rs2 ->
  exec_instr ge f (Pallocframe sz ofs_ra ofs_link) rs1 m1 = Next rs1' m1' ->
  exists j' rs2' m2', exec_instr tge f (Pallocframe sz ofs_ra ofs_link) rs2 m2 = Next rs2' m2' /\
    match_inj j' m1' m2' /\ regset_inject j' rs1' rs2'.
Proof.
  intros MI RI. cbn [exec_instr]. assert (I := pi_inj _ _ _ MI).
  destruct (Mem.alloc m1 0 sz) as [m1a stk] eqn:A.
  destruct (Mem.alloc_parallel_inject _ _ _ _ _ _ _ 0 sz I A (Z.le_refl 0) (Z.le_refl sz))
    as (j' & m2a & stk' & A' & I1 & INC & J & OTH).
  rewrite A'. cbv beta iota zeta.
  assert (SPI : Val.inject j' (Vptr stk Ptrofs.zero) (Vptr stk' Ptrofs.zero))
    by (econstructor; [exact J | symmetry; apply Ptrofs.add_zero]).
  assert (RI' := regset_inject_incr _ _ _ _ INC RI).
  destruct (Mem.storev Mptr m1a (Val.offset_ptr (Vptr stk Ptrofs.zero) ofs_link) (rs1 RSP))
    as [m1b|] eqn:S1; [|stuck].
  destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ I1 S1 (Val.offset_ptr_inject _ _ _ ofs_link SPI) (RI' RSP))
    as (m2b & S1' & I2).
  rewrite S1'.
  destruct (Mem.storev Mptr m1b (Val.offset_ptr (Vptr stk Ptrofs.zero) ofs_ra) (rs1 RA))
    as [m1c|] eqn:S2; [|stuck].
  destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ I2 S2 (Val.offset_ptr_inject _ _ _ ofs_ra SPI) (RI' RA))
    as (m2c & S2' & I3).
  rewrite S2'. intros EE; inv EE.
  exists j'; eexists; exists m2c. split; [reflexivity|]. split.
  - eapply match_inj_step; [exact MI | exact INC | | | | | exact I3].
    + intros b b' d J0 J1. destruct (eq_block b stk) as [->|NE].
      * rewrite J in J1; inv J1. split; eapply Mem.fresh_block_alloc; eauto.
      * rewrite OTH in J1 by exact NE. congruence.
    + intros b b' d J1. destruct (eq_block b stk) as [->|NE].
      * rewrite J in J1; inv J1; auto.
      * rewrite OTH in J1 by exact NE. eapply (pi_zero _ _ _ MI); eauto.
    + rewrite (storev_nextblock _ _ _ _ _ S2), (storev_nextblock _ _ _ _ _ S1), (Mem.nextblock_alloc _ _ _ _ _ A).
      apply Ple_succ.
    + rewrite (storev_nextblock _ _ _ _ _ S2'), (storev_nextblock _ _ _ _ _ S1'), (Mem.nextblock_alloc _ _ _ _ _ A').
      apply Ple_succ.
  - apply regset_inject_nextinstr. repeat apply regset_inject_set; auto; apply RI'.
Qed.

Lemma freeframe_inject j m1 m2 rs1 rs2 f sz ofs_ra ofs_link rs1' m1' :
  match_inj j m1 m2 -> regset_inject j rs1 rs2 ->
  exec_instr ge f (Pfreeframe sz ofs_ra ofs_link) rs1 m1 = Next rs1' m1' ->
  exists j' rs2' m2', exec_instr tge f (Pfreeframe sz ofs_ra ofs_link) rs2 m2 = Next rs2' m2' /\
    match_inj j' m1' m2' /\ regset_inject j' rs1' rs2'.
Proof.
  intros MI RI. cbn [exec_instr]. assert (I := pi_inj _ _ _ MI).
  destruct (Mem.loadv Mptr m1 (Val.offset_ptr (rs1 RSP) ofs_ra)) as [ra|] eqn:L1; [|stuck].
  destruct (Mem.loadv_inject _ _ _ _ _ _ _ I L1 (Val.offset_ptr_inject _ _ _ ofs_ra (RI RSP)))
    as (ra' & L1' & V1).
  rewrite L1'.
  destruct (Mem.loadv Mptr m1 (Val.offset_ptr (rs1 RSP) ofs_link)) as [sp|] eqn:L2; [|stuck].
  destruct (Mem.loadv_inject _ _ _ _ _ _ _ I L2 (Val.offset_ptr_inject _ _ _ ofs_link (RI RSP)))
    as (sp' & L2' & V2).
  rewrite L2'.
  destruct (rs1 RSP) as [| | | | | stk ofs] eqn:P; try stuck.
  destruct (reg_ptr_inject _ _ _ _ _ _ (pi_zero _ _ _ MI) RI P) as (stk' & J & P').
  rewrite P'.
  destruct (Mem.free m1 stk 0 sz) as [m1a|] eqn:F; [|stuck].
  destruct (Mem.free_parallel_inject _ _ _ _ _ _ _ _ _ I F J) as (m2a & F' & I').
  rewrite !Z.add_0_r in F'. rewrite F'.
  intros EE; inv EE. exists j; eexists; exists m2a. split; [reflexivity|]. split.
  - eapply match_inj_mem; [exact MI | | | exact I'];
    [rewrite (Mem.nextblock_free _ _ _ _ _ F) | rewrite (Mem.nextblock_free _ _ _ _ _ F')]; apply Ple_refl.
  - apply regset_inject_nextinstr; repeat apply regset_inject_set; auto.
Qed.

(** The four truncating conversions ([Pcvttsd2si_rf], [Pcvttss2si_rf], [Pcvttsd2sl_rf],
    [Pcvttss2sl_rf]) map injected values to injected values. *)
Lemma maketotal_intoffloat_inject j v v' :
  Val.inject j v v' -> Val.inject j (Val.maketotal (Val.intoffloat v)) (Val.maketotal (Val.intoffloat v')).
Proof.
  intros VI; inv VI; try (cbn; constructor).
  cbn [Val.intoffloat].
  match goal with |- context [Float.to_int ?x] => destruct (Float.to_int x) end; cbn; constructor.
Qed.

Lemma maketotal_intofsingle_inject j v v' :
  Val.inject j v v' -> Val.inject j (Val.maketotal (Val.intofsingle v)) (Val.maketotal (Val.intofsingle v')).
Proof.
  intros VI; inv VI; try (cbn; constructor).
  cbn [Val.intofsingle].
  match goal with |- context [Float32.to_int ?x] => destruct (Float32.to_int x) end; cbn; constructor.
Qed.

Lemma maketotal_longoffloat_inject j v v' :
  Val.inject j v v' -> Val.inject j (Val.maketotal (Val.longoffloat v)) (Val.maketotal (Val.longoffloat v')).
Proof.
  intros VI; inv VI; try (cbn; constructor).
  cbn [Val.longoffloat].
  match goal with |- context [Float.to_long ?x] => destruct (Float.to_long x) end; cbn; constructor.
Qed.

Lemma maketotal_longofsingle_inject j v v' :
  Val.inject j v v' -> Val.inject j (Val.maketotal (Val.longofsingle v)) (Val.maketotal (Val.longofsingle v')).
Proof.
  intros VI; inv VI; try (cbn; constructor).
  cbn [Val.longofsingle].
  match goal with |- context [Float32.to_long ?x] => destruct (Float32.to_long x) end; cbn; constructor.
Qed.

(** Tactics for [exec_instr_inject]. [vinj] proves a [Val.inject j] goal between the two sides of
    one instruction; [regs] a [regset_inject j] goal; [fin] closes a [Next] case at the same [j]
    and [m2]; [srcstep] splits the source's head [match] and moves the target to the same branch. *)
Ltac show_open :=
  match goal with
  | II : @eq instruction _ ?c |- ?G => idtac "OPEN CASE:" c; idtac "OPEN GOAL:" G
  | |- ?G => idtac "OPEN GOAL:" G
  end.

Ltac vgen :=
  repeat match goal with
         | RI : regset_inject _ ?a ?b |- context [?a ?r] =>
             let x := fresh "x" in let y := fresh "y" in let XY := fresh "XY" in
             generalize (RI r); generalize (a r) (b r); intros x y XY; destruct XY
         end;
  try unfold Val.maketotal; try unfold option_map; try unfold Op.maxf; try unfold Op.minf;
  simpl;
  repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x; simpl
         end;
  try solve [constructor | econstructor; eauto].

Ltac vinj :=
  first [ assumption
        | match goal with RI : regset_inject _ _ _ |- _ => apply RI end
        | apply Val.add_inject; vinj
        | apply Val.addl_inject; vinj
        | apply Val.sub_inject; vinj
        | apply Val.subl_inject; vinj
        | apply Val.offset_ptr_inject; vinj
        | solve [match goal with
                 | G : glob_inject _ _ _ |- Val.inject _ (Genv.symbol_address _ ?id ?o) _ =>
                     exact (symbol_address_glob _ _ _ G id o)
                 end]
        | solve [apply eval_addrmode32_inject; assumption]
        | solve [apply eval_addrmode64_inject; assumption]
        | solve [apply cmov_inject; assumption]
        | solve [apply setcc_inject; assumption]
        | solve [apply maketotal_intoffloat_inject; vinj]
        | solve [apply maketotal_intofsingle_inject; vinj]
        | solve [apply maketotal_longoffloat_inject; vinj]
        | solve [apply maketotal_longofsingle_inject; vinj]
        | solve [constructor]
        | solve [vgen] ].

Ltac regs :=
  repeat first [ assumption
               | apply regset_inject_nextinstr_nf
               | apply regset_inject_nextinstr
               | apply regset_inject_undef_regs
               | apply compare_ints_inject
               | apply compare_longs_inject
               | apply compare_floats_inject
               | apply compare_floats32_inject
               | apply regset_inject_set ];
  try vinj.

Ltac fin :=
  let EE := fresh "EE" in
  intro EE; inv EE; eexists; eexists; eexists;
  split; [reflexivity | split; [eassumption | regs]].

Ltac srcstep :=
  match goal with
  | |- (match ?x with _ => _ end = _) -> _ =>
      let X := fresh "X" in
      destruct x eqn:X; cbv beta iota; try stuck;
      try (match type of X with
           | _ = Vint _ =>
               match goal with RI : regset_inject _ _ _ |- _ => rewrite (reg_vint _ _ _ _ _ RI X) end
           | _ = Vlong _ =>
               match goal with RI : regset_inject _ _ _ |- _ => rewrite (reg_vlong _ _ _ _ _ RI X) end
           | eval_testcond _ _ = Some _ =>
               match goal with RI : regset_inject _ _ _ |- _ => rewrite (eval_testcond_inject _ _ _ _ _ RI X) end
           end)
  end.

(** One instruction: every [Next] of [exec_instr] at [ge] has one at [tge] whose registers and
    memory are related again. *)
Lemma exec_instr_inject j m1 m2 rs1 rs2 f i rs1' m1' :
  match_inj j m1 m2 -> regset_inject j rs1 rs2 ->
  exec_instr ge f i rs1 m1 = Next rs1' m1' ->
  exists j' rs2' m2', exec_instr tge f i rs2 m2 = Next rs2' m2' /\
    match_inj j' m1' m2' /\ regset_inject j' rs1' rs2'.
Proof.
  intros MI RI.
  assert (I := pi_inj _ _ _ MI). assert (G := pi_glob _ _ _ MI). assert (Z := pi_zero _ _ _ MI).
  destruct i eqn:II;
  try match goal with
      | |- exec_instr _ _ (Pallocframe _ _ _) _ _ = _ -> _ =>
          let E := fresh "E" in intro E; eapply allocframe_inject; eassumption
      | |- exec_instr _ _ (Pfreeframe _ _ _) _ _ = _ -> _ =>
          let E := fresh "E" in intro E; eapply freeframe_inject; eassumption
      end;
  cbn [exec_instr];
  try solve [ stuck | fin
            | let E := fresh "E" in intro E; eapply exec_load_inject; eassumption
            | let E := fresh "E" in intro E; eapply exec_store_inject; eassumption
            | let E := fresh "E" in intro E; eapply goto_label_inject; eassumption ];
  repeat srcstep; cbv beta iota;
  try solve [ stuck | fin
            | let E := fresh "E" in intro E; eapply goto_label_inject; eassumption
            | let E := fresh "E" in intro E; eapply goto_label_inject; [eassumption | | exact E]; regs ].
  all: try show_open.
Qed.

(** The relation between the states of [p] and [q]. *)
Definition match_states (S1 S2 : state) : Prop :=
  match S1, S2 with
  | State rs1 m1, State rs2 m2 => exists j, match_inj j m1 m2 /\ regset_inject j rs1 rs2
  end.

Lemma perm_initial_states S1 :
  initial_state p S1 -> exists S2, initial_state q S2 /\ match_states S1 S2.
Proof.
  intros INIT. destruct INIT as [m0 IM].
  exploit (perm_init_mem p q); eauto. intros (tm & TIM & INJ).
  assert (GI : glob_inject (perm_meminj p q) ge tge) by (eapply perm_glob_inject; eauto).
  exists (State ((Pregmap.init Vundef) # PC <- (Genv.symbol_address tge (prog_main q) Ptrofs.zero)
                   # RA <- Vnullptr # RSP <- Vnullptr) tm).
  split; [apply initial_state_intro; exact TIM|].
  cbv beta iota zeta delta [match_states].
  exists (perm_meminj p q). split.
  - constructor.
    + exact GI.
    + intros b b' d J. eapply perm_meminj_def; eauto.
    + intros b b' d J. exploit (perm_meminj_invert p q); eauto. intros (D & _). exact D.
    + assert (E1 : Genv.genv_next (Genv.globalenv p) = Mem.nextblock m0)
        by (eapply Genv.init_mem_genv_next; eauto).
      change (Ple (Genv.genv_next (Genv.globalenv p)) (Mem.nextblock m0)). rewrite E1. apply Ple_refl.
    + assert (E2 : Genv.genv_next (Genv.globalenv q) = Mem.nextblock tm)
        by (eapply Genv.init_mem_genv_next; eauto).
      change (Ple (Genv.genv_next (Genv.globalenv q)) (Mem.nextblock tm)). rewrite E2. apply Ple_refl.
    + exact INJ.
  - rewrite <- MAIN. apply regset_inject_rs0. exact GI.
Qed.

Lemma perm_final_states S1 S2 r : match_states S1 S2 -> final_state S1 r -> final_state S2 r.
Proof.
  intros MS FS. destruct S1 as [rs1 m1]. destruct S2 as [rs2 m2].
  cbv beta iota delta [match_states] in MS. destruct MS as (j & MI & RI).
  exact (final_state_inject _ _ _ _ _ _ RI FS).
Qed.

(** One step of [p] is one step of [q] with the same trace: an internal instruction by
    [exec_instr_inject]; a builtin by C's [eval_builtin_args_inject] (BuiltinInject.v) and [EXT] at
    [match_inj_symbols] (Events.v's public-symbol and volatile-block conditions); an external
    function by PermStep.v's [extcall_arguments_inject] and [EXT]; [EXT] only at the external
    functions of [p] ([EXTP]: the builtin's by [prog_efs_builtin], the external function's by
    [prog_efs_external]). *)
Lemma perm_step_of (EXTP : forall ef, In ef (prog_efs p) -> ext_zero (external_call ef)) S1 t S1' :
  step ge S1 t S1' -> forall S2, match_states S1 S2 -> exists S2', step tge S2 t S2' /\ match_states S1' S2'.
Proof.
  intros STEP.
  destruct STEP as [b ofs f i rs m rs' m' P F FI E
                   |b ofs f ef args res rs m vargs t0 vres rs' m' P F FI A X R
                   |b ef args res rs m t0 rs' m' P F A X R];
  intros [rs2 m2] MS; cbv beta iota delta [match_states] in MS; destruct MS as (j & MI & RI).
  - (* internal instruction *)
    destruct (reg_ptr_inject _ _ _ _ _ _ (pi_zero _ _ _ MI) RI P) as (b' & J & P').
    destruct (exec_instr_inject _ _ _ _ _ _ _ _ _ MI RI E) as (j' & rs2' & m2' & E' & MI' & RI').
    exists (State rs2' m2'). split.
    + eapply exec_step_internal; [exact P' | eapply find_funct_ptr_inject; [exact MI | exact J | exact F] | exact FI | exact E'].
    + cbv beta iota delta [match_states]. exists j'; split; assumption.
  - (* builtin *)
    destruct (reg_ptr_inject _ _ _ _ _ _ (pi_zero _ _ _ MI) RI P) as (b' & J & P').
    destruct (eval_builtin_args_inject _ _ _ (pi_glob _ _ _ MI) _ _ _ _ _ _ RI (RI RSP) (pi_inj _ _ _ MI) _ _ A)
      as (vargs' & A' & VI).
    destruct (EXTP ef (prog_efs_builtin p _ _ _ _ _ _ F FI) ge tge _ _ _ _ _ _ _ _ (match_inj_symbols _ _ _ MI) X
                (pi_inj _ _ _ MI) VI (pi_zero _ _ _ MI))
      as (j' & vres' & m2' & X' & VR & I' & INC & SEP & Z').
    exists (State (nextinstr_nf (set_res res vres' (undef_regs (map preg_of (destroyed_by_builtin ef)) rs2))) m2').
    split.
    + eapply exec_step_builtin;
        [exact P' | eapply find_funct_ptr_inject; [exact MI | exact J | exact F] | exact FI | exact A' | exact X' | reflexivity].
    + cbv beta iota delta [match_states]. exists j'; split.
      * exact (match_inj_call _ _ _ _ _ _ MI INC SEP Z' I').
      * subst rs'. apply regset_inject_nextinstr_nf, regset_inject_set_res; [|exact VR].
        apply regset_inject_undef_regs, (regset_inject_incr _ _ _ _ INC RI).
  - (* external function *)
    destruct (reg_ptr_inject _ _ _ _ _ _ (pi_zero _ _ _ MI) RI P) as (b' & J & P').
    destruct (extcall_arguments_inject _ _ _ _ _ _ _ RI (pi_inj _ _ _ MI) A) as (args' & A' & VI).
    destruct (EXTP ef (prog_efs_external p _ _ F) ge tge _ _ _ _ _ _ _ _ (match_inj_symbols _ _ _ MI) X
                (pi_inj _ _ _ MI) VI (pi_zero _ _ _ MI))
      as (j' & res' & m2' & X' & VR & I' & INC & SEP & Z').
    exists (State ((set_pair (loc_external_result (ef_sig ef)) res' (undef_caller_save_regs rs2)) # PC <- (rs2 RA)) m2').
    split.
    + eapply exec_step_external;
        [exact P' | eapply find_funct_ptr_inject; [exact MI | exact J | exact F] | exact A' | exact X' | reflexivity].
    + cbv beta iota delta [match_states]. exists j'; split.
      * exact (match_inj_call _ _ _ _ _ _ MI INC SEP Z' I').
      * subst rs'. assert (RI' := regset_inject_incr _ _ _ _ INC RI).
        apply regset_inject_set; [|apply RI'].
        apply regset_inject_set_pair; [apply regset_inject_undef_caller_save_regs; exact RI' | exact VR].
Qed.

(** [perm_step_of] at [EXT]. *)
Lemma perm_step S1 t S1' :
  step ge S1 t S1' -> forall S2, match_states S1 S2 -> exists S2', step tge S2 t S2' /\ match_states S1' S2'.
Proof. exact (perm_step_of (fun ef _ => EXT ef) S1 t S1'). Qed.

Lemma perm_public id : Senv.public_symbol tge id = Senv.public_symbol ge id.
Proof.
  assert (PS : symbols_inject (perm_meminj p q) ge tge) by (eapply perm_symbols_inject; eauto).
  destruct PS as (P1 & _). exact (P1 id).
Qed.

End PERM_ASM.

(** EVERY TWO ASM PROGRAMS THAT DIFFER ONLY IN THE ORDER OF THEIR DEFINITIONS (same public names,
    same main function, no name defined twice): [Asm.semantics q] simulates [Asm.semantics p] when
    every external function of [p] ([prog_efs p]) meets PermExt.v's [ext_zero] (PermProg.v's
    [prog_safe_ok] proves it at every program whose external functions are all [ef_safe]). *)
Theorem perm_asm_sim_prog (p q : Asm.program) :
  Permutation (prog_defs p) (prog_defs q) -> prog_public p = prog_public q ->
  prog_main p = prog_main q -> list_norepet (prog_defs_names p) ->
  (forall ef, In ef (prog_efs p) -> ext_zero (external_call ef)) ->
  forward_simulation (Asm.semantics p) (Asm.semantics q).
Proof.
  intros DEFS PUB MAIN NOREP EXTP.
  eapply forward_simulation_step with (match_states := match_states p q).
  - intros id. eapply perm_public; eauto.
  - intros s1 INIT. eapply perm_initial_states; eauto.
  - intros s1 s2 r MS FS. eapply perm_final_states; eauto.
  - intros s1 t s1' STEP s2 MS. eapply perm_step_of; eauto.
Qed.

(** [perm_asm_sim_prog] under [extcall_zero_delta] (at every external function; OPEN; see the file
    docstring). *)
Theorem perm_asm_sim (p q : Asm.program) :
  Permutation (prog_defs p) (prog_defs q) -> prog_public p = prog_public q ->
  prog_main p = prog_main q -> list_norepet (prog_defs_names p) -> extcall_zero_delta ->
  forward_simulation (Asm.semantics p) (Asm.semantics q).
Proof.
  intros DEFS PUB MAIN NOREP EXT. exact (perm_asm_sim_prog p q DEFS PUB MAIN NOREP (fun ef _ => EXT ef)).
Qed.

(** [perm_asm_sim] with [EXT] from PermExt.v: [extcall_zero_delta_of_over] gives it from
    the per-family premise [ext_zero_over] at CompCert's two families ([external_functions_sem],
    [inline_assembly_sem]). That premise is OPEN: PermExt.v's [ext_zero_satisfiable] shows only that
    the per-family condition is satisfiable, by two other families; its instance at CompCert's fixed
    families [Events.external_functions_sem] and [Events.inline_assembly_sem] stays open. *)
Theorem perm_asm_sim_over (p q : Asm.program) :
  Permutation (prog_defs p) (prog_defs q) -> prog_public p = prog_public q ->
  prog_main p = prog_main q -> list_norepet (prog_defs_names p) ->
  ext_zero_over external_functions_sem inline_assembly_sem ->
  forward_simulation (Asm.semantics p) (Asm.semantics q).
Proof.
  intros DEFS PUB MAIN NOREP OVER.
  exact (perm_asm_sim p q DEFS PUB MAIN NOREP (extcall_zero_delta_of_over OVER)).
Qed.
