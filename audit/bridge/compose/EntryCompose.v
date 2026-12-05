(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The entry program [int (void)] of EmitC/ZeroParameterMain.lean on the
    CompCert side: the program
    [LeanCodegenTest.Program.ZeroParameterMain.entryProgram], ExitSeven's
    assembled program ([main : IO UInt32 := pure 7]) with the [int (void)]
    entry [lean_codegen_entry] as [main] (a test input, not EmptyByte),
    imported as the literal [BridgeComposeEntry.entryInputWith] at
    [BridgeComposeEntry.entryLong] (compose/EntryStatement.lean: Lean's
    kernel proves [entryProgram = entryInputWith entryLong]).

    The import's [Nat] is unary, and the literal has one numeral of at least
    5000, the [UInt64] constant [18446744073709551615] of the runtime
    function [lean_usize_to_nat]; [entryInputWith c] is the literal with that
    constant replaced by [c].

    - [entry]: the checked program of the literal, built as [tone_of]
      (Emitted.v); [entry_program]: [program_of_lean] of its input is
      [entry_cp]; [entry_prog_main]: its [prog_main] is the identifier of
      [lean_codegen_entry].
    - [run_contracts_lean_terminates] and [run_contracts_asm_terminates], for
      every Clight program [p]: a run of [run_program_rec] (ClightExec.v)
      with the contract oracle of LeanRuntimeContracts.v that ends with
      trace [t] and exit code [r] gives, under the two named contract
      hypotheses [LeanRuntimeContracts external_functions_sem] and
      [ModuleInitializerContracts inits external_functions_sem],
      [lean_terminates (semantics1 p) t r], and, composed with
      [lean_transf_clight_program_certificate] and
      [lean_forward_simulation_preserves_termination]
      (BackendCertificateSemantics.v), [lean_terminates (Asm.semantics tp) t
      r] and [program_behaves (Asm.semantics tp) (Terminates t r)] for every
      [tp] that [transf_clight_program] gives.

    - [entry_cp_nf_eq]: [entry_cp_with c] is [entry_cp_nf c], its fields
      computed by [lazy] (the strict [vm_compute] does not finish on the
      literal: it builds the moduli [2 ^ 32] and the character bounds of its
      numerals and strings in the unary [Nat]).
    - [entry_initial_state]: [Clight.initial_state entry_cp] has a state
      ([initial_state_exec] of ClightExec.v), the definition at [prog_main]
      has type [int (void)] ([initial_state_main_type], Initial.v), and the
      state is related to Lean's [ClightSemantics.InitialState] of [entry]
      at every runtime ([initial_state_match], Initial.v).
    - [entry_reaches_lean_main]: under the two contract hypotheses
      (with [entry_inits], the three module initializers of ExitSeven's
      imports), [Smallstep.star step1] goes with the empty trace from the
      initial state to the [Callstate] of the internal function
      [_lean_main] (Lean's [main]) with no arguments, called from the body
      of the internal function [run_main] ([Kcall]).
    - [entry_clight_terminates] and [entry_asm_terminates]: under the same
      hypotheses, [lean_terminates (semantics1 entry_cp) E0 (Int.repr 7)]
      ([entry_run_shape], a [vm_compute] of [run_program_rec] at
      [entry_cp_nf c]), and through [run_contracts_asm_terminates] the same
      for every [tp] that [transf_clight_program] gives, with
      [program_behaves (Asm.semantics tp) (Terminates E0 (Int.repr 7))].
    - [entry_end_to_end]: the end-to-end theorem, stated with its premises
      named as open obligations (not closed). *)
From Stdlib Require Import ZArith List String Ascii.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
From compcert Require Axioms Smallstep Behaviors Asm Compiler.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call Bridge.Layout
  Bridge.External Bridge.Emitted Bridge.KeepOpt Bridge.Initial.
Require Bridge.ClightExec Bridge.LeanRuntimeContracts Bridge.BackendCertificateSemantics.
Require Import Bridge.LeanIdent.

Module L := Bridge.ImportStep.
Module X := Bridge.ClightExec.
Module R := Bridge.LeanRuntimeContracts.
Module B := Bridge.BackendCertificateSemantics.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LInitial p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_InitialState (CM p r) (LInput p)).
Local Abbreviation LComposites := L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment.
Local Abbreviation LLayoutError := L.LeanCodegen_CompCert_V318_Concrete_LayoutError.
Local Abbreviation LBuild := L.LeanCodegen_CompCert_V318_Concrete_buildCompositeEnvironment.
Local Abbreviation LTypes := L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes.


(** * The checked program, as [tone_of] (Emitted.v), at a variable constant *)

Definition entry_input_with (c : L.UInt64) : L.LeanCodegen_CompCert_V318_Clight_ProgramInput :=
  L.BridgeComposeEntry_entryInputWith c.

Definition entry_input : L.LeanCodegen_CompCert_V318_Clight_ProgramInput :=
  entry_input_with L.BridgeComposeEntry_entryLong.

Lemma entry_composite_env c :
  exists ce, build_composite_env (list_of_lean composite_of_lean (LTypes (entry_input_with c))) = OK ce.
Proof.
  destruct (build_composite_env (list_of_lean composite_of_lean (LTypes (entry_input_with c)))) as [ce|e] eqn:Bc;
    [exists ce; reflexivity|].
  exfalso. first
    [ match type of Bc with ?l = ?r => let l' := eval hnf in l in change (l' = r) in Bc end; discriminate Bc
    | lazy in Bc; discriminate Bc ].
Qed.

Lemma entry_build_ok : exists c, LBuild (LTypes entry_input) = L.Except_ok_inst3 _ _ c.
Proof.
  destruct (entry_composite_env L.BridgeComposeEntry_entryLong) as [ce Bc].
  change (build_composite_env (list_of_lean composite_of_lean (LTypes entry_input)) = OK ce) in Bc.
  pose proof (addCompositeDefinitions_match (list_of_lean composite_of_lean (LTypes entry_input))
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (PTree.empty composite)
    composites_match_empty) as H.
  rewrite (list_to_of _ _ composite_to_of) in H. unfold build_composite_env in Bc. rewrite Bc in H.
  change (exists c, L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes entry_input) =
    L.Except_ok_inst3 _ _ c).
  destruct (L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes entry_input)) as [e|c];
    [exact (False_ind _ H) | exists c; reflexivity].
Qed.

Definition entry_composites : LComposites :=
  match LBuild (LTypes entry_input) with
  | L.Except_ok_inst3 _ _ c => c
  | L.Except_error_inst3 _ _ _ => L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty
  end.

Lemma entry_build_eq :
  LBuild (LTypes entry_input) = L.Except_ok_inst3 LLayoutError LComposites entry_composites.
Proof. unfold entry_composites. destruct entry_build_ok as [c E]. rewrite E. reflexivity. Qed.

Lemma entry_check :
  Lean.eq (LBuild (LTypes entry_input)) (L.Except_ok_inst3 LLayoutError LComposites entry_composites).
Proof. rewrite <- entry_build_eq. exact (Lean.eq_refl _). Qed.

Definition entry : L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram :=
  L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_mk entry_input entry_composites entry_check.

(** The CompCert program of [entry_input_with c]. *)
Definition entry_cp_with (c : L.UInt64) : Clight.program :=
  match program_of_lean (entry_input_with c) with
  | OK cp => cp
  | Error _ => return_zero_program
  end.

Lemma entry_program_with c : program_of_lean (entry_input_with c) = OK (entry_cp_with c).
Proof.
  unfold entry_cp_with. destruct (program_of_lean (entry_input_with c)) as [cp|e] eqn:P; [reflexivity|].
  exfalso. apply make_program_error in P. destruct (entry_composite_env c) as [ce Bc].
  change (build_composite_env (list_of_lean composite_of_lean (LTypes (entry_input_with c))) = Error e) in P.
  rewrite Bc in P. discriminate P.
Qed.

Definition entry_cp : Clight.program := entry_cp_with L.BridgeComposeEntry_entryLong.

Theorem entry_program : program_of_lean (LInput entry) = OK entry_cp.
Proof. exact (entry_program_with L.BridgeComposeEntry_entryLong). Qed.

Lemma entry_prog_main_with c : Ctypes.prog_main (entry_cp_with c) = lean_source_ident "lean_codegen_entry"%string.
Proof. lazy. reflexivity. Qed.

Theorem entry_prog_main : Ctypes.prog_main entry_cp = lean_source_ident "lean_codegen_entry"%string.
Proof. exact (entry_prog_main_with L.BridgeComposeEntry_entryLong). Qed.

(** * The fields of [entry_cp_with c] in normal form

    [lazy] computes each field of [entry_cp_with c] once (call by need, so
    it never evaluates the proofs and the moduli [2 ^ 32] of the literal's
    numerals, which the strict [vm_compute] builds in the unary [Nat]), and
    the kernel checks the result by conversion ([entry_cp_nf_eq]).
    [entry_cp_nf c] has no imported numeral left, so the runs below are
    [vm_compute] at [entry_cp_nf c]; its composite environment is
    [build_composite_env] of the computed types. *)

Definition entry_main_nf : L.UInt64 -> ident :=
  ltac:(let x := eval lazy in (fun c => Ctypes.prog_main (entry_cp_with c)) in exact x).

Definition entry_public_nf : L.UInt64 -> list ident :=
  ltac:(let x := eval lazy in (fun c => Ctypes.prog_public (entry_cp_with c)) in exact x).

Definition entry_types_nf : L.UInt64 -> list composite_definition :=
  ltac:(let x := eval lazy in (fun c => Ctypes.prog_types (entry_cp_with c)) in exact x).

Definition entry_defs_nf : L.UInt64 -> list (ident * globdef Clight.fundef type) :=
  ltac:(let x := eval lazy in (fun c => Ctypes.prog_defs (entry_cp_with c)) in exact x).

Definition ok_value {A} (r : res A) (d : A) : A := match r with OK a => a | Error _ => d end.

Lemma ok_value_eq {A} (r : res A) (d a : A) : r = OK a -> r = OK (ok_value r d).
Proof. intros ->. reflexivity. Qed.

Lemma entry_types_comp_env c :
  build_composite_env (entry_types_nf c) = OK (ok_value (build_composite_env (entry_types_nf c)) (PTree.empty _)).
Proof. exact (ok_value_eq _ (PTree.empty _) _ (prog_comp_env_eq (entry_cp_with c))). Qed.

Definition entry_cp_nf (c : L.UInt64) : Clight.program := {|
  prog_defs := entry_defs_nf c; prog_public := entry_public_nf c; prog_main := entry_main_nf c;
  prog_types := entry_types_nf c;
  prog_comp_env := ok_value (build_composite_env (entry_types_nf c)) (PTree.empty _);
  prog_comp_env_eq := entry_types_comp_env c |}.

(** Two Clight programs with the same definitions, public names, [main] and
    types are equal ([prog_comp_env_eq] by proof irrelevance). *)
Lemma program_eq_fields (p q : Clight.program) :
  prog_defs p = prog_defs q -> prog_public p = prog_public q -> Ctypes.prog_main p = Ctypes.prog_main q ->
  prog_types p = prog_types q -> p = q.
Proof.
  destruct p as [d1 pu1 m1 t1 ce1 E1], q as [d2 pu2 m2 t2 ce2 E2]; simpl; intros; subst.
  assert (ce1 = ce2) by congruence. subst ce2. f_equal. apply Axioms.proof_irr.
Qed.

Lemma entry_cp_nf_eq c : entry_cp_with c = entry_cp_nf c.
Proof. apply program_eq_fields; reflexivity. Qed.

(** * From a run to [lean_terminates] and to [program_behaves] *)

(** [run_contracts_terminates] (LeanRuntimeContracts.v) with the counted
    execution of [lean_terminates]. *)
Theorem run_contracts_lean_terminates p inits fuel t r :
  R.LeanRuntimeContracts external_functions_sem ->
  R.ModuleInitializerContracts inits external_functions_sem ->
  match X.run_program_rec p (R.contract_oracle (globalenv p) inits) fuel with
  | Some (t', r', _) => t' = t /\ r' = r
  | None => False
  end ->
  B.lean_terminates (semantics1 p) t r.
Proof.
  intros C MI SH.
  destruct (X.run_program_rec p (R.contract_oracle (globalenv p) inits) fuel) as [[[t' r'] cs]|] eqn:Rn;
    [|contradiction].
  destruct SH; subst t' r'.
  pose proof (R.recorded_calls_sound p inits fuel t r cs C MI Rn) as F.
  unfold X.run_program_rec in Rn.
  destruct (X.init_mem_exec p) as [m0|] eqn:M; [|discriminate].
  destruct (X.initial_state_exec p m0) as [s0|] eqn:S0; [|discriminate].
  destruct (X.run_rec (globalenv p) (R.contract_oracle (globalenv p) inits) fuel s0) as [[t' s] cs'] eqn:Rr.
  destruct (X.final_result s) as [r'|] eqn:FIN; [|discriminate].
  inv Rn.
  assert (I0 : initial_state p s0).
  { eapply X.initial_state_exec_sound; [|exact S0]. rewrite <- X.init_mem_exec_eq. exact M. }
  pose proof (X.run_rec_sound _ _ _ _ _ _ _ Rr F) as St.
  apply Smallstep.star_starN in St. destruct St as [n N].
  exact (B.Lean_terminates (semantics1 p) _ _ s0 s n I0 N (X.final_result_sound _ _ FIN)).
Qed.

Lemma lean_terminates_behaves sem t r :
  B.lean_terminates sem t r -> Behaviors.program_behaves sem (Behaviors.Terminates t r).
Proof.
  intros [s0 s n I0 N Fn]. apply Behaviors.program_runs with s0; [exact I0|].
  apply Behaviors.state_terminates with s; [|exact Fn].
  eapply Smallstep.starN_star. exact N.
Qed.

(** The composition with CompCert's backend: every run of [run_program_rec]
    with the contract oracle to [(t, r)] under the two named contract
    hypotheses gives the termination of the assembly of every [tp]. *)
Theorem run_contracts_asm_terminates p inits fuel t r tp :
  R.LeanRuntimeContracts external_functions_sem ->
  R.ModuleInitializerContracts inits external_functions_sem ->
  match X.run_program_rec p (R.contract_oracle (globalenv p) inits) fuel with
  | Some (t', r', _) => t' = t /\ r' = r
  | None => False
  end ->
  Compiler.transf_clight_program p = OK tp ->
  B.lean_terminates (Asm.semantics tp) t r /\
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates t r).
Proof.
  intros C MI SH T.
  pose proof (B.lean_forward_simulation_preserves_termination _ _
    (B.lean_transf_clight_program_certificate p tp T) t r (run_contracts_lean_terminates p inits fuel t r C MI SH)) as A.
  exact (conj A (lean_terminates_behaves _ _ _ A)).
Qed.


(** * The run of [entry_cp] *)

Definition lean_main_id : positive := lean_source_ident "_lean_main"%string.
Definition run_main_id : positive := lean_source_ident "run_main"%string.

(** The module initializers that the initializer of ExitSeven calls (as in
    audit/bridge/entry/EntryRun.v). *)
Definition entry_inits : list string :=
  "initialize_Init"%string :: "initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Record"%string
  :: "initialize_leanCodegen_LeanCodegen_Tactic_Kernel"%string :: nil.


(** The number of steps of [step1_exec] from [s] to the first state where
    [stop] holds (within [fuel] steps).  It only proposes the count: the
    run itself is [run_rec]. *)
Fixpoint steps_until (ge : genv) (o : X.oracle) (stop : Clight.state -> bool) (fuel : nat) (s : Clight.state) : option nat :=
  if stop s then Some O else
  match fuel with
  | O => None
  | S n =>
      match X.step1_exec ge o s with
      | Some (_, s1) => option_map S (steps_until ge o stop n s1)
      | None => None
      end
  end.

(** The statement is a call of the global [_lean_main]. *)
Definition calls_lean_main (s : Clight.state) : bool :=
  match s with
  | State _ (Scall _ (Evar id _) _) _ _ _ _ => Pos.eqb id lean_main_id
  | _ => false
  end.

Definition is_internal (fd : Clight.fundef) : bool :=
  match fd with Internal _ => true | External _ _ _ _ => false end.

(** [s] is the call of the internal function at [_lean_main] with no
    arguments, from the body of the internal function at [run_main]. *)
Definition at_lean_main_call (ge : genv) (s : Clight.state) : Prop :=
  match s with
  | Callstate fd nil (Kcall _ caller _ _ _) _ =>
      match Genv.find_symbol ge lean_main_id, Genv.find_symbol ge run_main_id with
      | Some b, Some b' =>
          Genv.find_funct_ptr ge b = Some fd /\ is_internal fd = true /\
          Genv.find_funct_ptr ge b' = Some (Internal caller)
      | _, _ => False
      end
  | _ => False
  end.

(** The run of [p] to the call of [_lean_main] as one proposition: the
    initial memory and state exist, and [run_rec] with the contract oracle,
    for the count of steps that [steps_until] proposes, ends with the empty
    trace at [at_lean_main_call]. *)
Definition prefix_shape (p : Clight.program) (inits : list string) : Prop :=
  match X.init_mem_exec p with
  | Some m0 =>
      match X.initial_state_exec p m0 with
      | Some s0 =>
          match steps_until (globalenv p) (R.contract_oracle (globalenv p) inits) calls_lean_main 20000 s0 with
          | Some n =>
              let '(t, s, _) := X.run_rec (globalenv p) (R.contract_oracle (globalenv p) inits) (S n) s0 in
              t = E0 /\ at_lean_main_call (globalenv p) s
          | None => False
          end
      | None => False
      end
  | None => False
  end.

Lemma initial_state_of_prefix p inits : prefix_shape p inits ->
  exists m0 S0, Genv.init_mem p = Some m0 /\ X.initial_state_exec p m0 = Some S0 /\ initial_state p S0.
Proof.
  unfold prefix_shape.
  destruct (X.init_mem_exec p) as [m0|] eqn:M; [|intros []]. cbv beta iota.
  destruct (X.initial_state_exec p m0) as [S0|] eqn:S0e; [|intros []].
  intros _. rewrite X.init_mem_exec_eq in M. exists m0, S0.
  exact (conj M (conj S0e (X.initial_state_exec_sound _ _ _ M S0e))).
Qed.

Theorem reaches_lean_main_of_prefix p inits m0 S0 :
  R.LeanRuntimeContracts external_functions_sem ->
  R.ModuleInitializerContracts inits external_functions_sem ->
  prefix_shape p inits ->
  Genv.init_mem p = Some m0 ->
  X.initial_state_exec p m0 = Some S0 ->
  exists b b' f caller optid e le k m,
    Genv.find_symbol (globalenv p) lean_main_id = Some b /\
    Genv.find_funct_ptr (globalenv p) b = Some (Internal f) /\
    Genv.find_symbol (globalenv p) run_main_id = Some b' /\
    Genv.find_funct_ptr (globalenv p) b' = Some (Internal caller) /\
    Smallstep.star step1 (globalenv p) S0 E0 (Callstate (Internal f) nil (Kcall optid caller e le k) m).
Proof.
  intros C MI P M S0e. revert P. unfold prefix_shape.
  rewrite X.init_mem_exec_eq, M. cbv beta iota. rewrite S0e. cbv beta iota.
  destruct (steps_until (globalenv p) (R.contract_oracle (globalenv p) inits) calls_lean_main 20000 S0)
    as [n|]; [|intros []].
  destruct (X.run_rec (globalenv p) (R.contract_oracle (globalenv p) inits) (S n) S0) as [[t s] cs] eqn:Rr.
  cbv beta iota. intros [Et Hat]. subst t.
  assert (F : Forall (X.CallSound (globalenv p)) cs).
  { eapply Forall_impl; [|exact (X.run_rec_answered _ _ _ _ _ _ _ Rr)].
    intros cl A. apply R.call_in_sound. exact (R.contract_oracle_answered_in _ _ _ _ C MI A). }
  pose proof (X.run_rec_sound _ _ _ _ _ _ _ Rr F) as St.
  unfold at_lean_main_call in Hat.
  destruct s as [f0 st k0 e0 le0 m1 | fd args kc m | res k0 m1]; cbv beta iota in Hat; try contradiction.
  destruct args; cbv beta iota in Hat; try contradiction.
  destruct kc as [| s1 k1 | s1 s2 k1 | s1 s2 k1 | k1 | optid caller e le k]; cbv beta iota in Hat;
    try contradiction.
  destruct (Genv.find_symbol (globalenv p) lean_main_id) as [b|] eqn:Hb; cbv beta iota in Hat; [|contradiction].
  destruct (Genv.find_symbol (globalenv p) run_main_id) as [b'|] eqn:Hb'; cbv beta iota in Hat; [|contradiction].
  destruct Hat as (Hf & Hi & Hc).
  destruct fd as [f|]; [|discriminate Hi].
  exists b, b', f, caller, optid, e, le, k, m. exact (conj eq_refl (conj Hf (conj eq_refl (conj Hc St)))).
Qed.

(** [entry_cp_with c] runs to the call of [_lean_main] ([vm_compute] at
    [entry_cp_nf c]). *)
Lemma entry_prefix_shape c : prefix_shape (entry_cp_with c) entry_inits.
Proof. rewrite (entry_cp_nf_eq c). vm_compute. repeat split. Qed.

(** The run of [entry_cp_with c] with the contract oracle ends with the
    empty trace and exit code 7 (within 20000 steps). *)
Lemma entry_run_shape c :
  match X.run_program_rec (entry_cp_with c)
          (R.contract_oracle (globalenv (entry_cp_with c)) entry_inits) 20000 with
  | Some (t, r, _) => t = E0 /\ r = Int.repr 7
  | None => False
  end.
Proof. rewrite (entry_cp_nf_eq c). vm_compute. split; reflexivity. Qed.

(** * The entry program *)

Theorem entry_initial_state r :
  Ctypes.prog_main entry_cp = lean_source_ident "lean_codegen_entry"%string /\
  exists m0 S0, Genv.init_mem entry_cp = Some m0 /\ X.initial_state_exec entry_cp m0 = Some S0 /\
    initial_state entry_cp S0 /\
    (exists fd, (prog_defmap entry_cp) ! (Ctypes.prog_main entry_cp) = Some (Gfun fd) /\
       type_of_fundef fd = Tfunction nil type_int32s cc_default) /\
    exists L0, Box (LInitial entry r L0) /\ state_match entry r L0 S0.
Proof.
  split; [exact entry_prog_main|].
  destruct (initial_state_of_prefix entry_cp entry_inits (entry_prefix_shape L.BridgeComposeEntry_entryLong))
    as (m0 & S0 & M & S0e & I0).
  exists m0, S0. refine (conj M (conj S0e (conj I0 (conj (initial_state_main_type _ _ I0) _)))).
  exact (initial_state_match entry r entry_cp S0 entry_program I0).
Qed.

Theorem entry_reaches_lean_main m0 S0 :
  R.LeanRuntimeContracts external_functions_sem ->
  R.ModuleInitializerContracts entry_inits external_functions_sem ->
  Genv.init_mem entry_cp = Some m0 ->
  X.initial_state_exec entry_cp m0 = Some S0 ->
  exists b b' f caller optid e le k m,
    Genv.find_symbol (globalenv entry_cp) lean_main_id = Some b /\
    Genv.find_funct_ptr (globalenv entry_cp) b = Some (Internal f) /\
    Genv.find_symbol (globalenv entry_cp) run_main_id = Some b' /\
    Genv.find_funct_ptr (globalenv entry_cp) b' = Some (Internal caller) /\
    Smallstep.star step1 (globalenv entry_cp) S0 E0 (Callstate (Internal f) nil (Kcall optid caller e le k) m).
Proof.
  intros C MI. exact (reaches_lean_main_of_prefix entry_cp entry_inits m0 S0 C MI
    (entry_prefix_shape L.BridgeComposeEntry_entryLong)).
Qed.

Theorem entry_clight_terminates :
  R.LeanRuntimeContracts external_functions_sem ->
  R.ModuleInitializerContracts entry_inits external_functions_sem ->
  B.lean_terminates (semantics1 entry_cp) E0 (Int.repr 7).
Proof.
  intros C MI.
  exact (run_contracts_lean_terminates entry_cp entry_inits 20000 E0 (Int.repr 7) C MI
    (entry_run_shape L.BridgeComposeEntry_entryLong)).
Qed.

Theorem entry_asm_terminates tp :
  R.LeanRuntimeContracts external_functions_sem ->
  R.ModuleInitializerContracts entry_inits external_functions_sem ->
  Compiler.transf_clight_program entry_cp = OK tp ->
  B.lean_terminates (Asm.semantics tp) E0 (Int.repr 7) /\
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7)).
Proof.
  intros C MI. exact (run_contracts_asm_terminates entry_cp entry_inits 20000 E0 (Int.repr 7) tp C MI
    (entry_run_shape L.BridgeComposeEntry_entryLong)).
Qed.

(** * The end-to-end theorem of the entry program (stated, not closed)

    From the imported Lean program to the assembly: the checked program
    [entry] of the imported literal [entryInputWith entryLong], its CompCert
    program [entry_cp] ([program_of_lean]), CompCert's initial state, related
    to Lean's [ClightSemantics.InitialState] of [entry] at every runtime [r],
    the run to [_lean_main] and to the exit code 7, and, through
    [lean_transf_clight_program_certificate], [lean_terminates] and
    [program_behaves (Terminates E0 (Int.repr 7))] of every assembly [tp]
    that CompCert's [transf_clight_program] gives.

    Open obligations (premises and statements outside this theorem):
    - [LeanRuntimeContracts external_functions_sem] (premise): CompCert's
      external-call semantics meets the contract of each runtime function the
      run calls (audit/compcert/LeanRuntimeContracts.v); a hypothesis about
      the C runtime, not proved for CompCert's [external_functions_sem].
      Consistency only:
      [entry_contracts_satisfiable] (audit/bridge/entry/EntryRun.v) gives a
      semantics that meets both contract premises.
    - [ModuleInitializerContracts entry_inits external_functions_sem]
      (premise): the three module initializers of ExitSeven's imports behave
      as their contracts say.
    - [Compiler.transf_clight_program entry_cp = OK tp] (premise of the last
      conjunct): CompCert compiles the program; not computable in Rocq
      (CompCert's oracles are parameters).
    - The imported Lean proof: the theorem has no Lean premise, and no
      imported Lean proof is applied.  The Lean side is the imported literal
      only: Lean's kernel proves [entryProgram = entryInputWith entryLong]
      (compose/EntryStatement.lean, [entryInputWith_entryProgram]), and that
      proof is not imported (compose/run.sh exports no Lean proofs).  Lean's
      [ExitSeven.main_terminates_seven] (EndToEnd/ExitSeven/Exit.lean) is
      about [adaptedProgram], not [entryProgram], and is not imported either. *)
Theorem entry_end_to_end r :
  program_of_lean (LInput entry) = OK entry_cp /\
  Ctypes.prog_main entry_cp = lean_source_ident "lean_codegen_entry"%string /\
  exists S0,
    initial_state entry_cp S0 /\
    (exists fd, (prog_defmap entry_cp) ! (Ctypes.prog_main entry_cp) = Some (Gfun fd) /\
       type_of_fundef fd = Tfunction nil type_int32s cc_default) /\
    (exists L0, Box (LInitial entry r L0) /\ state_match entry r L0 S0) /\
    (R.LeanRuntimeContracts external_functions_sem ->
     R.ModuleInitializerContracts entry_inits external_functions_sem ->
     (exists b b' f caller optid e le k m,
        Genv.find_symbol (globalenv entry_cp) lean_main_id = Some b /\
        Genv.find_funct_ptr (globalenv entry_cp) b = Some (Internal f) /\
        Genv.find_symbol (globalenv entry_cp) run_main_id = Some b' /\
        Genv.find_funct_ptr (globalenv entry_cp) b' = Some (Internal caller) /\
        Smallstep.star step1 (globalenv entry_cp) S0 E0 (Callstate (Internal f) nil (Kcall optid caller e le k) m)) /\
     B.lean_terminates (semantics1 entry_cp) E0 (Int.repr 7) /\
     forall tp, Compiler.transf_clight_program entry_cp = OK tp ->
       B.lean_terminates (Asm.semantics tp) E0 (Int.repr 7) /\
       Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr 7))).
Proof.
  destruct (entry_initial_state r) as (Pm & m0 & S0 & M & S0e & I0 & Ty & Li).
  refine (conj entry_program (conj Pm _)). exists S0.
  refine (conj I0 (conj Ty (conj Li _))). intros C MI.
  refine (conj (entry_reaches_lean_main m0 S0 C MI M S0e) (conj (entry_clight_terminates C MI) _)).
  intros tp T. exact (entry_asm_terminates tp C MI T).
Qed.

Check entry_program.
Check entry_prog_main.
Check run_contracts_asm_terminates.
Print Assumptions entry_program.
Print Assumptions entry_prog_main.
Print Assumptions run_contracts_asm_terminates.
Check entry_cp_nf_eq.
Check entry_asm_terminates.
Check entry_end_to_end.
Print Assumptions entry_cp_nf_eq.
Print Assumptions entry_run_shape.
Print Assumptions entry_end_to_end.
