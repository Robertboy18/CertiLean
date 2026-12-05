(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/AsmBridge.v: Make(P)'s Asm semantics
   is CompCert's own, for every P : Params7 with [Archi.win64 = P.win64], at every genv; so for every
   P with that premise and EVERY Clight program p, Make(P)'s equation
   [transf_clight_program p = OK tp] gives a forward simulation from [Clight.semantics1 p] to
   CompCert's own [Asm.semantics tp] ([stock_correct]).

   Why a premise is needed: Make(P)'s chunk 4 (CompCertP4.Make, whose only parameter is win64)
   repeats x86/Asm.v's exec_instr, undef_caller_save_regs, extcall_arg, extcall_arg_pair,
   extcall_arguments and step, because they read the functor's Conventions1.is_callee_save and
   loc_arguments and Stacklayout.fe_ofs_arg, which read P.win64; the syntax, the states, genv and
   program are CompCert's. Each repeated definition is CompCert's once [Archi.win64] is rewritten
   to [P.win64] (unfold CompCert's definition, rewrite, conversion); exec_instr reads no win64 and
   is CompCert's by conversion alone; the inductives map constructor by constructor.

   NON-VACUITY. At P = CompilerParams.Stock (win64 := Archi.win64) the premise is [eq_refl]:
   [AsmBridge.asm_step_eq_at_stock] and [AsmBridge.stock_correct_at_stock] below (top-level
   theorems of this file, outside the instance [StockBridge]) have no ABI-agreement premise;
   [stock_correct_at_stock] still takes Make(Stock)'s equation
   [StockBridge.CA.M.Compiler.transf_clight_program p = OK tp]. At a row
   (Row.win64 := false, the recorded answer) the premise is [Archi.win64 = false], and no Rocq proof
   of it, or of its negation, can exist: x86_64/Archi.v:65 declares [Parameter win64: bool] with no
   equation, so a closed proof of [Archi.win64 = false] would, with [true] put for the Parameter,
   be a proof of [true = false]. The configuration that fixes it is outside Rocq: the extraction
   (x86/extractionMachdep.v:23-26) realizes [Archi.win64] as true only on cygwin with ptr64, and
   ccomp-cert is built from compcert-3.18-cert configured x86_64 Linux (Makefile.config:14, :32,
   :34: ARCH=x86, MODEL=64, SYSTEM=linux), so ccomp-cert's win64 is false; its record says the same
   ("Archi.win64 false", Recorded_<row>.v's [win64 := false]). *)
From Stdlib Require Import ZArith List Bool.
From compcert Require Import Coqlib AST Values Locations Globalenvs Smallstep Errors.
From compcert Require Archi Stacklayout Conventions1 Asm Clight.
From LeanCodegenParams Require Import CompilerParams.
From LeanCodegenParams Require CompCertP7 ClightAt.

Module AsmBridge (PARAMS : CompCertP7.Params7).

Module CA := ClightAt.ClightAt PARAMS.
Module C4 := CA.M.C4.

(** For every Asm program, two step relations that agree at every genv give a forward simulation
    of the functor's Asm semantics by CompCert's (match_states is equality). *)
Theorem forward_of_step :
  (forall ge s t s', C4.Asm.step ge s t s' <-> compcert.x86.Asm.step ge s t s') ->
  forall tp, forward_simulation (C4.Asm.semantics tp) (compcert.x86.Asm.semantics tp).
Proof.
  intros B tp.
  (* L1 and L2 given: from [fun s1 s2 => s1 = s2] alone Rocq unified L2 with L1 *)
  apply (forward_simulation_step (C4.Asm.semantics tp) (compcert.x86.Asm.semantics tp))
    with (match_states := fun (s1 s2 : compcert.x86.Asm.state) => s1 = s2).
  - intros id. reflexivity.
  - intros s1 H. exists s1. split; [|reflexivity].
    first [ exact H | (destruct H; econstructor; eassumption) | (inversion H; subst; econstructor; eauto) ].
  - intros s1 s2 r E H. subst s2.
    first [ exact H | (destruct H; econstructor; eassumption) | (inversion H; subst; econstructor; eauto) ].
  - intros s1 t s1' H s2 E. subst s2. exists s1'. split; [|reflexivity].
    exact (proj1 (B (Genv.globalenv tp) s1 t s1') H).
Qed.

Section BRIDGE.

Hypothesis W : Archi.win64 = PARAMS.win64.

Lemma fe_ofs_arg_eq : C4.Stacklayout.fe_ofs_arg = compcert.x86.Stacklayout.fe_ofs_arg.
Proof. unfold compcert.x86.Stacklayout.fe_ofs_arg. rewrite W. reflexivity. Qed.

Lemma loc_arguments_eq : forall sg,
  C4.Conventions1.loc_arguments sg = compcert.x86.Conventions1.loc_arguments sg.
Proof. intros sg. unfold compcert.x86.Conventions1.loc_arguments. rewrite W. reflexivity. Qed.

Lemma undef_caller_save_regs_eq : forall rs,
  C4.Asm.undef_caller_save_regs rs = compcert.x86.Asm.undef_caller_save_regs rs.
Proof.
  intros rs. unfold compcert.x86.Asm.undef_caller_save_regs, compcert.x86.Conventions1.is_callee_save.
  rewrite W. reflexivity.
Qed.

(** exec_instr reads no win64: the copy is CompCert's by conversion alone. *)
Lemma exec_instr_eq : forall ge f i rs m,
  C4.Asm.exec_instr ge f i rs m = compcert.x86.Asm.exec_instr ge f i rs m.
Proof. intros. reflexivity. Qed.

Lemma list_forall2_transfer : forall (P Q : rpair loc -> val -> Prop) l1 l1' l2,
  l1 = l1' -> (forall a b, P a b -> Q a b) -> list_forall2 P l1 l2 -> list_forall2 Q l1' l2.
Proof. intros P Q l1 l1' l2 E PQ H. subst l1'. induction H; constructor; auto. Qed.

Lemma extcall_arg_eq : forall rs m l v,
  C4.Asm.extcall_arg rs m l v <-> compcert.x86.Asm.extcall_arg rs m l v.
Proof.
  intros rs m l v. split; intros H; destruct H as [r | ofs ty bofs v0 E L].
  - exact (compcert.x86.Asm.extcall_arg_reg rs m r).
  - exact (compcert.x86.Asm.extcall_arg_stack rs m ofs ty bofs v0
             (eq_trans E (f_equal (fun z => (z + 4 * ofs)%Z) fe_ofs_arg_eq)) L).
  - exact (C4.Asm.extcall_arg_reg rs m r).
  - exact (C4.Asm.extcall_arg_stack rs m ofs ty bofs v0
             (eq_trans E (eq_sym (f_equal (fun z => (z + 4 * ofs)%Z) fe_ofs_arg_eq))) L).
Qed.

Lemma extcall_arg_pair_eq : forall rs m p v,
  C4.Asm.extcall_arg_pair rs m p v <-> compcert.x86.Asm.extcall_arg_pair rs m p v.
Proof.
  intros rs m p v. split; intros H; destruct H as [l v0 A | hi lo vhi vlo A B].
  - exact (compcert.x86.Asm.extcall_arg_one rs m l v0 (proj1 (extcall_arg_eq rs m l v0) A)).
  - exact (compcert.x86.Asm.extcall_arg_twolong rs m hi lo vhi vlo
             (proj1 (extcall_arg_eq rs m hi vhi) A) (proj1 (extcall_arg_eq rs m lo vlo) B)).
  - exact (C4.Asm.extcall_arg_one rs m l v0 (proj2 (extcall_arg_eq rs m l v0) A)).
  - exact (C4.Asm.extcall_arg_twolong rs m hi lo vhi vlo
             (proj2 (extcall_arg_eq rs m hi vhi) A) (proj2 (extcall_arg_eq rs m lo vlo) B)).
Qed.

Lemma extcall_arguments_eq : forall rs m sg args,
  C4.Asm.extcall_arguments rs m sg args <-> compcert.x86.Asm.extcall_arguments rs m sg args.
Proof.
  intros rs m sg args. unfold C4.Asm.extcall_arguments, compcert.x86.Asm.extcall_arguments.
  split; intros H.
  - exact (list_forall2_transfer _ _ _ _ _ (loc_arguments_eq sg)
             (fun a b X => proj1 (extcall_arg_pair_eq rs m a b) X) H).
  - exact (list_forall2_transfer _ _ _ _ _ (eq_sym (loc_arguments_eq sg))
             (fun a b X => proj2 (extcall_arg_pair_eq rs m a b) X) H).
Qed.

(** Under [Archi.win64 = PARAMS.win64], for every genv, state and trace, Make(P)'s Asm step is
    CompCert's. *)
Theorem asm_step_eq : forall ge s t s',
  C4.Asm.step ge s t s' <-> compcert.x86.Asm.step ge s t s'.
Proof.
  intros ge s t s'. split; intros H.
  - destruct H as [b ofs f i rs m rs' m' HPC HFF HFI HEX
                  | b ofs f ef args res rs m vargs t0 vres rs' m' HPC HFF HFI HEB HEC HRS
                  | b ef args res rs m t0 rs' m' HPC HFF HEA HEC HRS].
    + exact (compcert.x86.Asm.exec_step_internal ge b ofs f i rs m rs' m' HPC HFF HFI
               (eq_trans (eq_sym (exec_instr_eq ge f i rs m)) HEX)).
    + exact (compcert.x86.Asm.exec_step_builtin ge b ofs f ef args res rs m vargs t0 vres rs' m'
               HPC HFF HFI HEB HEC HRS).
    + refine (compcert.x86.Asm.exec_step_external ge b ef args res rs m t0 rs' m' HPC HFF
               (proj1 (extcall_arguments_eq rs m (ef_sig ef) args) HEA) HEC _).
      first [ (rewrite HRS, (undef_caller_save_regs_eq rs); reflexivity)
            | (subst rs'; unfold compcert.x86.Asm.undef_caller_save_regs, compcert.x86.Conventions1.is_callee_save;
               rewrite W; reflexivity) ].
  - destruct H as [b ofs f i rs m rs' m' HPC HFF HFI HEX
                  | b ofs f ef args res rs m vargs t0 vres rs' m' HPC HFF HFI HEB HEC HRS
                  | b ef args res rs m t0 rs' m' HPC HFF HEA HEC HRS].
    + exact (C4.Asm.exec_step_internal ge b ofs f i rs m rs' m' HPC HFF HFI
               (eq_trans (exec_instr_eq ge f i rs m) HEX)).
    + exact (C4.Asm.exec_step_builtin ge b ofs f ef args res rs m vargs t0 vres rs' m'
               HPC HFF HFI HEB HEC HRS).
    + refine (C4.Asm.exec_step_external ge b ef args res rs m t0 rs' m' HPC HFF
               (proj2 (extcall_arguments_eq rs m (ef_sig ef) args) HEA) HEC _).
      first [ (rewrite HRS, (undef_caller_save_regs_eq rs); reflexivity)
            | (subst rs'; unfold compcert.x86.Asm.undef_caller_save_regs, compcert.x86.Conventions1.is_callee_save;
               rewrite W; reflexivity) ].
Qed.

End BRIDGE.

(** ALL PROGRAMS: under [Archi.win64 = PARAMS.win64], whenever Make(P) compiles a Clight program
    [p] to [tp], [Clight.semantics1 p] is simulated by CompCert's own [Asm.semantics tp]
    (ClightAt's [transf_clight_program_correct] composed with [forward_of_step]). *)
Theorem stock_correct : Archi.win64 = PARAMS.win64 ->
  forall p tp, CA.M.Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics1 p) (compcert.x86.Asm.semantics tp).
Proof.
  intros W p tp H. eapply compose_forward_simulations.
  - exact (CA.transf_clight_program_correct p tp H).
  - exact (forward_of_step (asm_step_eq W) tp).
Qed.

End AsmBridge.

(** NON-VACUITY: the instance at CompCert's own Parameters (Stock.win64 := Archi.win64), where the
    premise is [eq_refl]. *)
Module StockBridge := AsmBridge Stock.

Theorem asm_step_eq_at_stock : forall ge s t s',
  StockBridge.C4.Asm.step ge s t s' <-> compcert.x86.Asm.step ge s t s'.
Proof. exact (StockBridge.asm_step_eq eq_refl). Qed.

Theorem stock_correct_at_stock : forall p tp,
  StockBridge.CA.M.Compiler.transf_clight_program p = OK tp ->
  forward_simulation (Clight.semantics1 p) (compcert.x86.Asm.semantics tp).
Proof. exact (StockBridge.stock_correct eq_refl). Qed.
