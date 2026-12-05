(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The x86 Asm builtin and external-call steps through a growing memory injection

    Every program, with [PermAsm.v]. CompCert only. Two Asm global environments [ge] and [tge] are related by an injection [j0] of
    their global blocks ([symbols_inject], [glob_inject] and [FUNCT] below). Along an execution the
    injection grows to [j] with [glob_sep ge tge j0 j] ([PermInit.v]): new blocks only above the
    globals. For every such [j], every two memories [m], [tm] above the globals with
    [Mem.inject j m tm] and every two register sets with [regset_inject j rs trs]:
    - [builtin_step_inject]: every builtin step of [ge] ([exec_step_builtin]) is a builtin step of
      [tge] from [trs] and [tm], to a state related by a larger injection [j'] with
      [glob_sep ge tge j0 j'];
    - [external_step_inject]: the same for every external-function step ([exec_step_external]).
    The register lemmas ([regset_inject] and its [set], [undef_regs], [set_res], [set_pair],
    [nextinstr], [nextinstr_nf] and [undef_caller_save_regs] cases), the argument lemmas
    ([extcall_arg_inject] .. [extcall_arguments_inject]) and [final_state_inject] hold at every
    injection. At two programs that differ only in the order of their definitions
    ([PermDefs.v]'s [DEFS], [PUB], [NOREP]), [perm_step_premises] proves the three premises of the
    section at [perm_meminj p q], and [perm_initial_inject] relates the two initial states (with
    [prog_main p = prog_main q]): every premise of the two step theorems at [perm_meminj p q].
    NON-VACUITY: [perm_ex_premises] gives two concrete programs with different lists of
    definitions that satisfy every premise of [perm_step_premises] and [perm_initial_inject], and
    [perm_ex_initial] the injection of their initial memories.
    [external_call_inject_of_props], [builtin_step_inject_of_props]
    and [external_step_inject_of_props] take the properties of CompCert's two Parameter families
    of external calls as the premise [P : ext_props_over external_functions_sem
    inline_assembly_sem] (PermExt.v; OPEN at those families, where it is the statement of Events.v's
    axioms [external_functions_properties] and [inline_assembly_properties]; NON-VACUITY
    PermExt.v's [ext_props_satisfiable]), by PermExt.v's [external_call_props] in place of
    Events.v's [external_call_spec]: no axiom of Events.v.  [external_call_inject],
    [builtin_step_inject] and [external_step_inject] are
    the three theorems at Events.v's two axioms (CompCert proof axioms of
    frontend/compiler-statement.txt): the only declarations of this file that assume them.
    Not here: the internal step ([exec_instr]), which is in PermAsm.v. *)

From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Events.
From compcert Require Import Machregs Asm.
Require Import Bridge.BuiltinInject Bridge.PermDefs Bridge.PermInit Bridge.PermExt.

(** ** Register sets *)

(** Every register of [rs] injects by [j] into the same register of [trs]. *)
Definition regset_inject (j : meminj) (rs trs : regset) : Prop :=
  forall r, Val.inject j (rs r) (trs r).

(** [regset_inject] holds at every larger injection. *)
Lemma regset_inject_incr j j' rs trs :
  inject_incr j j' -> regset_inject j rs trs -> regset_inject j' rs trs.
Proof.
  intros INC RI r. eapply val_inject_incr; [exact INC | apply RI].
Qed.

(** Setting a register to two injecting values. *)
Lemma regset_inject_set j rs trs r v tv :
  regset_inject j rs trs -> Val.inject j v tv ->
  regset_inject j (Pregmap.set r v rs) (Pregmap.set r tv trs).
Proof.
  intros RI VI r'. destruct (preg_eq r' r) as [E|NE].
  - subst r'. rewrite !Pregmap.gss. exact VI.
  - rewrite !Pregmap.gso by exact NE. apply RI.
Qed.

(** [undef_regs] at every list of registers. *)
Lemma regset_inject_undef_regs j l rs trs :
  regset_inject j rs trs -> regset_inject j (undef_regs l rs) (undef_regs l trs).
Proof.
  revert rs trs. induction l as [|r l IH]; intros rs trs RI; cbn [undef_regs].
  - exact RI.
  - apply IH. apply regset_inject_set; [exact RI | constructor].
Qed.

(** [set_res] at every builtin result and two injecting values. *)
Lemma regset_inject_set_res j res v tv rs trs :
  regset_inject j rs trs -> Val.inject j v tv ->
  regset_inject j (set_res res v rs) (set_res res tv trs).
Proof.
  revert v tv rs trs.
  induction res as [r| |hi IHhi lo IHlo]; intros v tv rs trs RI VI; cbn [set_res].
  - apply regset_inject_set; assumption.
  - exact RI.
  - apply IHlo; [apply IHhi; [exact RI|] |].
    + apply Val.hiword_inject. exact VI.
    + apply Val.loword_inject. exact VI.
Qed.

(** [set_pair] at every register pair and two injecting values. *)
Lemma regset_inject_set_pair j p v tv rs trs :
  regset_inject j rs trs -> Val.inject j v tv ->
  regset_inject j (set_pair p v rs) (set_pair p tv trs).
Proof.
  intros RI VI. destruct p as [r|rhi rlo]; unfold set_pair.
  - apply regset_inject_set; assumption.
  - apply regset_inject_set; [apply regset_inject_set; [exact RI|] |].
    + apply Val.hiword_inject. exact VI.
    + apply Val.loword_inject. exact VI.
Qed.

(** [nextinstr]: the program counter moves by one at both sides. *)
Lemma regset_inject_nextinstr j rs trs :
  regset_inject j rs trs -> regset_inject j (nextinstr rs) (nextinstr trs).
Proof.
  intros RI. unfold nextinstr. apply regset_inject_set; [exact RI|].
  apply Val.offset_ptr_inject. apply RI.
Qed.

(** [nextinstr_nf]: the flags are undefined, then [nextinstr]. *)
Lemma regset_inject_nextinstr_nf j rs trs :
  regset_inject j rs trs -> regset_inject j (nextinstr_nf rs) (nextinstr_nf trs).
Proof.
  intros RI. unfold nextinstr_nf. apply regset_inject_nextinstr.
  apply regset_inject_undef_regs. exact RI.
Qed.

(** [undef_caller_save_regs]: the same registers are kept at both sides. *)
Lemma regset_inject_undef_caller_save_regs j rs trs :
  regset_inject j rs trs ->
  regset_inject j (undef_caller_save_regs rs) (undef_caller_save_regs trs).
Proof.
  intros RI r. unfold undef_caller_save_regs. cbv beta.
  match goal with |- Val.inject _ (if ?c then _ else _) _ => destruct c end;
    simpl; [apply RI | constructor].
Qed.

(** ** Arguments of external calls *)

(** One argument location. *)
Lemma extcall_arg_inject j rs trs m tm l v :
  regset_inject j rs trs -> Mem.inject j m tm -> extcall_arg rs m l v ->
  exists tv, extcall_arg trs tm l tv /\ Val.inject j v tv.
Proof.
  intros RI MI A. destruct A as [r | ofs ty bofs v0 E LD].
  - exists (trs (preg_of r)). split; [constructor | apply RI].
  - assert (P : Val.inject j (Val.offset_ptr (rs (IR RSP)) (Ptrofs.repr bofs))
                             (Val.offset_ptr (trs (IR RSP)) (Ptrofs.repr bofs)))
      by (apply Val.offset_ptr_inject; apply RI).
    destruct (Mem.loadv_inject _ _ _ _ _ _ _ MI LD P) as (tv & L & VI).
    exists tv. split; [eapply extcall_arg_stack; [exact E | exact L] | exact VI].
Qed.

(** One argument pair. *)
Lemma extcall_arg_pair_inject j rs trs m tm p v :
  regset_inject j rs trs -> Mem.inject j m tm -> extcall_arg_pair rs m p v ->
  exists tv, extcall_arg_pair trs tm p tv /\ Val.inject j v tv.
Proof.
  intros RI MI A. destruct A as [l v0 A1 | hi lo vhi vlo AH AL].
  - destruct (extcall_arg_inject _ _ _ _ _ _ _ RI MI A1) as (tv & B & VI).
    exists tv. split; [constructor; exact B | exact VI].
  - destruct (extcall_arg_inject _ _ _ _ _ _ _ RI MI AH) as (thi & BH & VH).
    destruct (extcall_arg_inject _ _ _ _ _ _ _ RI MI AL) as (tlo & BL & VL).
    exists (Val.longofwords thi tlo). split.
    + constructor; assumption.
    + apply Val.longofwords_inject; assumption.
Qed.

(** Every list of argument pairs. *)
Lemma extcall_args_inject j rs trs m tm ls args :
  regset_inject j rs trs -> Mem.inject j m tm ->
  list_forall2 (extcall_arg_pair rs m) ls args ->
  exists targs, list_forall2 (extcall_arg_pair trs tm) ls targs /\
    Val.inject_list j args targs.
Proof.
  intros RI MI A. induction A as [| l0 ls0 v0 vs0 AP AL IH].
  - exists nil. split; constructor.
  - destruct (extcall_arg_pair_inject _ _ _ _ _ _ _ RI MI AP) as (tv & B & VI).
    destruct IH as (tvs & BL & VL).
    exists (tv :: tvs). split; constructor; assumption.
Qed.

(** [extcall_arguments] at every signature. *)
Lemma extcall_arguments_inject j rs trs m tm sg args :
  regset_inject j rs trs -> Mem.inject j m tm -> extcall_arguments rs m sg args ->
  exists targs, extcall_arguments trs tm sg targs /\ Val.inject_list j args targs.
Proof.
  unfold extcall_arguments. intros RI MI A. exact (extcall_args_inject _ _ _ _ _ _ _ RI MI A).
Qed.

(** ** Values *)

(** A pointer injects only into a pointer, at the block and offset of the injection. *)
Lemma val_inject_ptr_inv j b ofs v :
  Val.inject j (Vptr b ofs) v ->
  exists tb delta, j b = Some (tb, delta) /\ v = Vptr tb (Ptrofs.add ofs (Ptrofs.repr delta)).
Proof.
  intros VI. inv VI.
  match goal with
  | J : j ?x = Some (?tb, ?d) |- _ => exists tb, d; split; [exact J | reflexivity]
  end.
Qed.

(** The null pointer injects only into itself. *)
Lemma val_inject_nullptr j v : Val.inject j Vnullptr v -> v = Vnullptr.
Proof.
  unfold Vnullptr. destruct Archi.ptr64; simpl; intros VI; inv VI; reflexivity.
Qed.

(** An integer injects only into itself. *)
Lemma val_inject_int j i v : Val.inject j (Vint i) v -> v = Vint i.
Proof.
  intros VI. inv VI. reflexivity.
Qed.

(** [external_call_mem_inject_gen] without its two [Mem.unchanged_on] conclusions, from the
    premise [P] (PermExt.v's [ext_props_over] at CompCert's families) in place of Events.v's two
    axioms. *)
Lemma external_call_inject_of_props
    (P : ext_props_over external_functions_sem inline_assembly_sem)
    ef (g1 g2 : Senv.t) vargs m1 t vres m2 f m1' vargs' :
  symbols_inject f g1 g2 -> external_call ef g1 vargs m1 t vres m2 ->
  Mem.inject f m1 m1' -> Val.inject_list f vargs vargs' ->
  exists f' vres' m2',
    external_call ef g2 vargs' m1' t vres' m2' /\ Val.inject f' vres vres' /\
    Mem.inject f' m2 m2' /\ inject_incr f f' /\ inject_separated f f' m1 m1'.
Proof.
  intros SI EC MI VI.
  exploit (ec_mem_inject (external_call_props P ef)); eauto.
  intros (f' & vres' & m2' & A & B & C & _ & _ & D & E).
  exists f', vres', m2'.
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D | exact E].
Qed.

(** [external_call_inject_of_props] at Events.v's two axioms. *)
Lemma external_call_inject ef (g1 g2 : Senv.t) vargs m1 t vres m2 f m1' vargs' :
  symbols_inject f g1 g2 -> external_call ef g1 vargs m1 t vres m2 ->
  Mem.inject f m1 m1' -> Val.inject_list f vargs vargs' ->
  exists f' vres' m2',
    external_call ef g2 vargs' m1' t vres' m2' /\ Val.inject f' vres vres' /\
    Mem.inject f' m2 m2' /\ inject_incr f f' /\ inject_separated f f' m1 m1'.
Proof.
  exact (external_call_inject_of_props
           (conj external_functions_properties inline_assembly_properties)
           ef g1 g2 vargs m1 t vres m2 f m1' vargs').
Qed.

(** A final state at every register set into which a final one injects. *)
Lemma final_state_inject j rs m trs tm r :
  regset_inject j rs trs -> final_state (State rs m) r -> final_state (State trs tm) r.
Proof.
  intros RI F. inversion F; subst.
  match goal with H1 : ?s PC = Vnullptr, H2 : ?s (IR RAX) = Vint _ |- _ =>
    pose proof (RI PC) as I1; pose proof (RI (IR RAX)) as I2;
    rewrite H1 in I1; rewrite H2 in I2 end.
  apply val_inject_nullptr in I1. apply val_inject_int in I2.
  constructor; assumption.
Qed.

(** A function block lies below the next block. *)
Lemma find_funct_ptr_below {F V : Type} (g : Genv.t F V) b fd :
  Genv.find_funct_ptr g b = Some fd -> Plt b (Genv.genv_next g).
Proof.
  intros FF. apply Genv.find_funct_ptr_iff in FF. unfold Genv.find_def in FF.
  eapply Genv.genv_defs_range. exact FF.
Qed.

(** ** The builtin and external steps *)

Section STEP.

Variables (ge tge : genv) (j0 : meminj).
Hypothesis SYMB : symbols_inject j0 ge tge.
Hypothesis GLOB : glob_inject j0 ge tge.
(** A function block maps at offset 0 to a block of the same function. *)
Hypothesis FUNCT : forall b tb delta fd,
  j0 b = Some (tb, delta) -> Genv.find_funct_ptr ge b = Some fd ->
  delta = 0 /\ Genv.find_funct_ptr tge tb = Some fd.

(** The program counter of a function of [ge] maps to the same function of [tge]. *)
Lemma pc_inject j rs trs b ofs fd :
  glob_sep ge tge j0 j -> regset_inject j rs trs ->
  rs PC = Vptr b ofs -> Genv.find_funct_ptr ge b = Some fd ->
  exists tb, trs PC = Vptr tb ofs /\ Genv.find_funct_ptr tge tb = Some fd.
Proof.
  intros G RI PCB FF.
  assert (PCI : Val.inject j (Vptr b ofs) (trs PC)) by (rewrite <- PCB; apply RI).
  destruct (val_inject_ptr_inv _ _ _ _ PCI) as (tb & delta & J & TPC).
  assert (J0 : j0 b = Some (tb, delta))
    by exact (glob_sep_below ge tge j0 j b tb delta G (find_funct_ptr_below ge b fd FF) J).
  destruct (FUNCT _ _ _ _ J0 FF) as (D0 & TFF). subst delta.
  change (Ptrofs.repr 0) with Ptrofs.zero in TPC. rewrite Ptrofs.add_zero in TPC.
  exists tb. split; assumption.
Qed.

(** The builtin step ([exec_step_builtin]) of [ge] at every related state, under the premise [P]
    (PermExt.v's [ext_props_over] at CompCert's families). *)
Theorem builtin_step_inject_of_props
    (P : ext_props_over external_functions_sem inline_assembly_sem)
    j rs m trs tm b ofs f ef args res vargs t vres m' :
  glob_sep ge tge j0 j ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) -> Ple (Genv.genv_next tge) (Mem.nextblock tm) ->
  Mem.inject j m tm -> regset_inject j rs trs ->
  rs PC = Vptr b ofs ->
  Genv.find_funct_ptr ge b = Some (Internal f) ->
  find_instr (Ptrofs.unsigned ofs) (fn_code f) = Some (Pbuiltin ef args res) ->
  eval_builtin_args ge rs (rs RSP) m args vargs ->
  external_call ef ge vargs m t vres m' ->
  exists j' trs' tm',
    step tge (State trs tm) t (State trs' tm') /\
    glob_sep ge tge j0 j' /\
    Ple (Genv.genv_next ge) (Mem.nextblock m') /\ Ple (Genv.genv_next tge) (Mem.nextblock tm') /\
    Mem.inject j' m' tm' /\
    regset_inject j'
      (nextinstr_nf (set_res res vres (undef_regs (map preg_of (destroyed_by_builtin ef)) rs)))
      trs'.
Proof.
  intros G NM NTM MI RI PCB FF FI EV EC.
  destruct (pc_inject _ _ _ _ _ _ G RI PCB FF) as (tb & TPC & TFF).
  assert (GJ : glob_inject j ge tge) by exact (glob_inject_sep ge tge j0 j GLOB G).
  assert (SJ : symbols_inject j ge tge) by exact (symbols_inject_sep ge tge j0 j SYMB G).
  destruct (eval_builtin_args_inject j ge tge GJ rs trs (rs RSP) (trs RSP) m tm RI (RI (IR RSP)) MI
              args vargs EV) as (targs & TEV & VA).
  destruct (external_call_inject_of_props P ef ge tge vargs m t vres m' j tm targs SJ EC MI VA)
    as (j' & tvres & tm' & TEC & VR & MI' & INC & SEP).
  exists j', (nextinstr_nf (set_res res tvres
                (undef_regs (map preg_of (destroyed_by_builtin ef)) trs))), tm'.
  split; [|split; [|split; [|split; [|split]]]].
  - eapply exec_step_builtin; eauto.
  - exact (glob_sep_step ge tge j0 j j' m tm G NM NTM INC SEP).
  - eapply Ple_trans; [exact NM | eapply (external_call_nextblock_of_props P); exact EC].
  - eapply Ple_trans; [exact NTM | eapply (external_call_nextblock_of_props P); exact TEC].
  - exact MI'.
  - apply regset_inject_nextinstr_nf. apply regset_inject_set_res; [|exact VR].
    apply regset_inject_undef_regs. exact (regset_inject_incr _ _ _ _ INC RI).
Qed.

(** [builtin_step_inject_of_props] at Events.v's two axioms. *)
Theorem builtin_step_inject j rs m trs tm b ofs f ef args res vargs t vres m' :
  glob_sep ge tge j0 j ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) -> Ple (Genv.genv_next tge) (Mem.nextblock tm) ->
  Mem.inject j m tm -> regset_inject j rs trs ->
  rs PC = Vptr b ofs ->
  Genv.find_funct_ptr ge b = Some (Internal f) ->
  find_instr (Ptrofs.unsigned ofs) (fn_code f) = Some (Pbuiltin ef args res) ->
  eval_builtin_args ge rs (rs RSP) m args vargs ->
  external_call ef ge vargs m t vres m' ->
  exists j' trs' tm',
    step tge (State trs tm) t (State trs' tm') /\
    glob_sep ge tge j0 j' /\
    Ple (Genv.genv_next ge) (Mem.nextblock m') /\ Ple (Genv.genv_next tge) (Mem.nextblock tm') /\
    Mem.inject j' m' tm' /\
    regset_inject j'
      (nextinstr_nf (set_res res vres (undef_regs (map preg_of (destroyed_by_builtin ef)) rs)))
      trs'.
Proof.
  exact (builtin_step_inject_of_props
           (conj external_functions_properties inline_assembly_properties)
           j rs m trs tm b ofs f ef args res vargs t vres m').
Qed.

(** The external-function step ([exec_step_external]) of [ge] at every related state, under the
    premise [P] (PermExt.v's [ext_props_over] at CompCert's families). *)
Theorem external_step_inject_of_props
    (P : ext_props_over external_functions_sem inline_assembly_sem)
    j rs m trs tm b ef args t res m' :
  glob_sep ge tge j0 j ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) -> Ple (Genv.genv_next tge) (Mem.nextblock tm) ->
  Mem.inject j m tm -> regset_inject j rs trs ->
  rs PC = Vptr b Ptrofs.zero ->
  Genv.find_funct_ptr ge b = Some (External ef) ->
  extcall_arguments rs m (ef_sig ef) args ->
  external_call ef ge args m t res m' ->
  exists j' trs' tm',
    step tge (State trs tm) t (State trs' tm') /\
    glob_sep ge tge j0 j' /\
    Ple (Genv.genv_next ge) (Mem.nextblock m') /\ Ple (Genv.genv_next tge) (Mem.nextblock tm') /\
    Mem.inject j' m' tm' /\
    regset_inject j'
      (Pregmap.set PC (rs RA)
         (set_pair (loc_external_result (ef_sig ef)) res (undef_caller_save_regs rs)))
      trs'.
Proof.
  intros G NM NTM MI RI PCB FF EA EC.
  destruct (pc_inject _ _ _ _ _ _ G RI PCB FF) as (tb & TPC & TFF).
  assert (SJ : symbols_inject j ge tge) by exact (symbols_inject_sep ge tge j0 j SYMB G).
  destruct (extcall_arguments_inject _ _ _ _ _ _ _ RI MI EA) as (targs & TEA & VA).
  destruct (external_call_inject_of_props P ef ge tge args m t res m' j tm targs SJ EC MI VA)
    as (j' & tres & tm' & TEC & VR & MI' & INC & SEP).
  exists j', (Pregmap.set PC (trs RA)
                (set_pair (loc_external_result (ef_sig ef)) tres (undef_caller_save_regs trs))),
    tm'.
  split; [|split; [|split; [|split; [|split]]]].
  - eapply exec_step_external; eauto.
  - exact (glob_sep_step ge tge j0 j j' m tm G NM NTM INC SEP).
  - eapply Ple_trans; [exact NM | eapply (external_call_nextblock_of_props P); exact EC].
  - eapply Ple_trans; [exact NTM | eapply (external_call_nextblock_of_props P); exact TEC].
  - exact MI'.
  - assert (RI' := regset_inject_incr _ _ _ _ INC RI).
    apply regset_inject_set; [|apply RI'].
    apply regset_inject_set_pair; [|exact VR].
    apply regset_inject_undef_caller_save_regs. exact RI'.
Qed.

(** [external_step_inject_of_props] at Events.v's two axioms. *)
Theorem external_step_inject j rs m trs tm b ef args t res m' :
  glob_sep ge tge j0 j ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) -> Ple (Genv.genv_next tge) (Mem.nextblock tm) ->
  Mem.inject j m tm -> regset_inject j rs trs ->
  rs PC = Vptr b Ptrofs.zero ->
  Genv.find_funct_ptr ge b = Some (External ef) ->
  extcall_arguments rs m (ef_sig ef) args ->
  external_call ef ge args m t res m' ->
  exists j' trs' tm',
    step tge (State trs tm) t (State trs' tm') /\
    glob_sep ge tge j0 j' /\
    Ple (Genv.genv_next ge) (Mem.nextblock m') /\ Ple (Genv.genv_next tge) (Mem.nextblock tm') /\
    Mem.inject j' m' tm' /\
    regset_inject j'
      (Pregmap.set PC (rs RA)
         (set_pair (loc_external_result (ef_sig ef)) res (undef_caller_save_regs rs)))
      trs'.
Proof.
  exact (external_step_inject_of_props
           (conj external_functions_properties inline_assembly_properties)
           j rs m trs tm b ef args t res m').
Qed.

End STEP.

(** ** The instance: two Asm programs that differ only in the order of their definitions *)

Section PERM_STEP.

Variables p q : Asm.program.
Hypothesis DEFS : Permutation (prog_defs p) (prog_defs q).
Hypothesis PUB : prog_public p = prog_public q.
Hypothesis NOREP : list_norepet (prog_defs_names p).

(** The three premises of section [STEP] hold at [perm_meminj p q]. *)
Theorem perm_step_premises :
  symbols_inject (perm_meminj p q) (Genv.globalenv p) (Genv.globalenv q) /\
  glob_inject (perm_meminj p q) (Genv.globalenv p) (Genv.globalenv q) /\
  (forall b tb delta fd,
     perm_meminj p q b = Some (tb, delta) -> Genv.find_funct_ptr (Genv.globalenv p) b = Some fd ->
     delta = 0 /\ Genv.find_funct_ptr (Genv.globalenv q) tb = Some fd).
Proof.
  split; [|split].
  - eapply perm_symbols_inject; eauto.
  - eapply perm_glob_inject; eauto.
  - intros b tb delta fd J FF.
    destruct (perm_meminj_below p q b tb delta J) as (D0 & _ & _). split; [exact D0|].
    apply Genv.find_funct_ptr_iff in FF. apply Genv.find_funct_ptr_iff.
    rewrite <- (perm_meminj_def p q DEFS NOREP b tb delta J). exact FF.
Qed.

(** The initial register set of an Asm program ([Asm.initial_state]) at [ge] injects into the
    one at [tge], for the same main function. *)
Lemma regset_inject_rs0 j (g tg : genv) id :
  glob_inject j g tg ->
  regset_inject j
    (Pregmap.set (IR RSP) Vnullptr (Pregmap.set RA Vnullptr
       (Pregmap.set PC (Genv.symbol_address g id Ptrofs.zero) (Pregmap.init Vundef))))
    (Pregmap.set (IR RSP) Vnullptr (Pregmap.set RA Vnullptr
       (Pregmap.set PC (Genv.symbol_address tg id Ptrofs.zero) (Pregmap.init Vundef)))).
Proof.
  intros GI.
  assert (N : Val.inject j Vnullptr Vnullptr)
    by (unfold Vnullptr; destruct Archi.ptr64; simpl; constructor).
  apply regset_inject_set; [|exact N]. apply regset_inject_set; [|exact N].
  apply regset_inject_set.
  - intros r. rewrite !Pregmap.gi. constructor.
  - exact (symbol_address_glob j g tg GI id Ptrofs.zero).
Qed.

(** The initial states of [p] and [q] satisfy every premise of [builtin_step_inject] and
    [external_step_inject] at [j0 = j = perm_meminj p q], when the main functions agree. *)
Theorem perm_initial_inject m :
  prog_main p = prog_main q ->
  Genv.init_mem p = Some m ->
  exists tm, Genv.init_mem q = Some tm /\
    glob_sep (Genv.globalenv p) (Genv.globalenv q) (perm_meminj p q) (perm_meminj p q) /\
    Ple (Genv.genv_next (Genv.globalenv p)) (Mem.nextblock m) /\
    Ple (Genv.genv_next (Genv.globalenv q)) (Mem.nextblock tm) /\
    Mem.inject (perm_meminj p q) m tm /\
    regset_inject (perm_meminj p q)
      (Pregmap.set (IR RSP) Vnullptr (Pregmap.set RA Vnullptr
         (Pregmap.set PC (Genv.symbol_address (Genv.globalenv p) (prog_main p) Ptrofs.zero)
            (Pregmap.init Vundef))))
      (Pregmap.set (IR RSP) Vnullptr (Pregmap.set RA Vnullptr
         (Pregmap.set PC (Genv.symbol_address (Genv.globalenv q) (prog_main q) Ptrofs.zero)
            (Pregmap.init Vundef)))).
Proof.
  intros MAIN IM.
  destruct (perm_init p q DEFS PUB NOREP m IM) as (tm & TIM & NX & TNX & _ & MI & GI & _).
  exists tm. split; [exact TIM|]. split; [apply glob_sep_refl|].
  split; [rewrite NX; apply Ple_refl|]. split; [rewrite TNX; apply Ple_refl|].
  split; [exact MI|].
  rewrite <- MAIN. apply regset_inject_rs0. exact GI.
Qed.

End PERM_STEP.

(** ** A concrete instance of every premise *)

(** A variable with no initial data. *)
Definition perm_ex_var : globvar unit :=
  {| gvar_info := tt; gvar_init := nil; gvar_readonly := false; gvar_volatile := false |}.

(** Two Asm programs with the same two definitions in the opposite orders. *)
Definition perm_ex_p : Asm.program :=
  {| prog_defs := (1%positive, Gvar perm_ex_var) :: (2%positive, Gvar perm_ex_var) :: nil;
     prog_public := 1%positive :: nil; prog_main := 1%positive |}.

Definition perm_ex_q : Asm.program :=
  {| prog_defs := (2%positive, Gvar perm_ex_var) :: (1%positive, Gvar perm_ex_var) :: nil;
     prog_public := 1%positive :: nil; prog_main := 1%positive |}.

(** NON-VACUITY: [perm_ex_p] and [perm_ex_q] have different lists of definitions and satisfy every
    premise of [perm_step_premises] and [perm_initial_inject]: the permutation, the same public
    names, no name defined twice, the same main function and an initial memory. *)
Lemma perm_ex_premises :
  prog_defs perm_ex_p <> prog_defs perm_ex_q /\
  Permutation (prog_defs perm_ex_p) (prog_defs perm_ex_q) /\
  prog_public perm_ex_p = prog_public perm_ex_q /\
  list_norepet (prog_defs_names perm_ex_p) /\
  prog_main perm_ex_p = prog_main perm_ex_q /\
  exists m, Genv.init_mem perm_ex_p = Some m.
Proof.
  split; [cbn; congruence|].
  split; [cbn; apply perm_swap|].
  split; [reflexivity|].
  split.
  - unfold prog_defs_names. cbn. constructor; [|constructor; [intros []|constructor]].
    intros [E|[]]. discriminate.
  - split; [reflexivity|].
    apply Genv.init_mem_exists. intros id v IN. cbn in IN.
    destruct IN as [E|[E|[]]]; inv E; (split; [exact I | intros i o []]).
Qed.

(** At those two programs, both initial memories exist and [perm_meminj] injects one into the
    other ([perm_initial_inject]'s conclusion is reached). *)
Lemma perm_ex_initial :
  exists m tm, Genv.init_mem perm_ex_p = Some m /\ Genv.init_mem perm_ex_q = Some tm /\
    Mem.inject (perm_meminj perm_ex_p perm_ex_q) m tm.
Proof.
  destruct perm_ex_premises as (_ & DEFS & PUB & NOREP & MAIN & m & IM).
  destruct (perm_initial_inject perm_ex_p perm_ex_q DEFS PUB NOREP m MAIN IM)
    as (tm & TIM & _ & _ & _ & MI & _).
  exists m, tm. split; [exact IM|]. split; [exact TIM | exact MI].
Qed.
