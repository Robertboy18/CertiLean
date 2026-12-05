(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** [EndToEnd.EmptyByte.reachesPanic] as an imported statement (README.md,
    section "The composition at toneOf").

    compose/run.sh exports [BridgeCompose.EmptyByteReachesPanic]
    (compose/EmptyByteStatement.lean) with the roots of the step export,
    into the one import universe of ImportStep.v, in Error Mode "Fail" with
    0 skipped entries.  It is the statement of [reachesPanic] at every
    checked program whose input is the literal [BridgeCompose.emptyByteInput]
    (the input of [EndToEnd.EmptyByte.checked]), with the function literal
    [BridgeCompose.emptyByteFunction], and with the external function
    written [.external panicName signature]; Lean's kernel proves it from
    [reachesPanic] ([BridgeCompose.emptyByteReachesPanic]) and the statement
    of [reachesPanic] back from it.  Only the statement is imported.

    - [empty_byte]: the checked program of the literal, built as [tone_of]
      (Emitted.v): its composite check comes from
      [addCompositeDefinitions_match] and CompCert's composite environment.
    - [empty_byte_program]: [program_of_lean] of its input succeeds.
    - [empty_byte_init_mem]: [Genv.init_mem] of that program succeeds,
      by computation ([globals_init_b] of ClightEq.v, as [tone_of_init_mem]);
      [empty_byte_function_lean]: the symbol of [emptyByte] has a block at
      which CompCert's [Genv.find_funct_ptr] and Lean's
      [findFunctionPointer] find the import of [.internal
      emptyByteFunction].
    - [empty_byte_reaches_panic_of_lean]: from the premise [Box
      L.BridgeCompose_EmptyByteReachesPanic], at every runtime [r]:
      [program_of_lean] of the input of [empty_byte] gives a CompCert
      program [cp], [Genv.init_mem cp] gives a memory [m0] related by
      [mem_match] to Lean's [Global.initialMemory] [s] of the input, from
      which, for every imported [v : UInt8] and continuation [k], there is,
      under [StrictProp.Squash], a Lean run of [Steps (clightModel empty_byte
      r) (Clight1FunctionEntry empty_byte r)] from the call of
      [.internal emptyByteFunction] on [[.int v.toUInt32]] to a call of the
      external function [lean_internal_panic_unreachable] with no
      arguments.  The premise is applied at the program [empty_byte]
      ([Lean.eq_refl] is the input premise, by conversion).
    - [empty_byte_reaches_panic_compcert]: the same run in CompCert's
      [Smallstep.star step1] of [cp], from the call of [emptyByte] from
      [Kstop] in [m0] to the [Callstate] of the panic function with no
      arguments, with the empty trace, under one named contract:
      [runtime_noreturn r panic_external], the runtime has no call of
      [lean_internal_panic_unreachable] at the signature [void (void)] the
      program declares (the function aborts; [no_call_runtime_noreturn]: a
      runtime meets it).  It is [callstate_init_lean_of_calls] (Initial.v)
      at the call set [empty_byte_allowed] ([emptyByte] and the panic
      function), with [step1_lean_matched_noreturn] at the panic function.

    The Lean premise is the imported statement; Lean's proof
    [BridgeCompose.emptyByteReachesPanic] is not imported. *)
From Stdlib Require Import ZArith List.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
From compcert Require Smallstep.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call Bridge.Layout
  Bridge.External Bridge.Emitted Bridge.KeepOpt Bridge.Initial Bridge.ClightEq.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LCalling p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling (CM p r)).
Local Abbreviation LInitialMemory := L.LeanCodegen_CompCert_V318_Concrete_Global_initialMemory.
Local Abbreviation LEntry p r := (L.LeanCodegen_CompCert_V318_Concrete_Laws_Clight1FunctionEntry p r).
Local Abbreviation LValueInt := L.LeanCodegen_CompCert_V318_Concrete_Value_int.
Local Abbreviation LComposites := L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment.
Local Abbreviation LLayoutError := L.LeanCodegen_CompCert_V318_Concrete_LayoutError.
Local Abbreviation LBuild := L.LeanCodegen_CompCert_V318_Concrete_buildCompositeEnvironment.
Local Abbreviation LTypes := L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes.
Local Abbreviation LEmptyByteFundef :=
  (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal L.BridgeCompose_emptyByteFunction).
Local Abbreviation LExternal ef tys ty cc := (L.LeanCodegen_CompCert_V318_Clight_Fundef_external ef tys ty cc).
Local Abbreviation LExternalOf n sg := (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg).
Local Abbreviation LStop p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop (CM p r)).
Local Abbreviation LFindFunction u :=
  (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunctionPointer
     (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u)).
Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation LExternalFunction := L.LeanCodegen_CompCert_V318_Clight_ExternalFunction.
Local Abbreviation LMem := L.LeanCodegen_CompCert_V318_Concrete_Memory_State.
Local Abbreviation LExternalCall r := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall r).

(** * The checked program, as [tone_of] (Emitted.v) *)

Definition empty_byte_input : L.LeanCodegen_CompCert_V318_Clight_ProgramInput := L.BridgeCompose_emptyByteInput.

Lemma empty_byte_composite_env :
  exists ce, build_composite_env (list_of_lean composite_of_lean (LTypes empty_byte_input)) = OK ce.
Proof.
  destruct (build_composite_env (list_of_lean composite_of_lean (LTypes empty_byte_input))) as [ce|e] eqn:B;
    [exists ce; reflexivity|].
  exfalso. first
    [ match type of B with ?l = ?r => let l' := eval hnf in l in change (l' = r) in B end; discriminate B
    | lazy in B; discriminate B ].
Qed.

Lemma empty_byte_build_ok : exists c, LBuild (LTypes empty_byte_input) = L.Except_ok_inst3 _ _ c.
Proof.
  destruct empty_byte_composite_env as [ce B].
  pose proof (addCompositeDefinitions_match (list_of_lean composite_of_lean (LTypes empty_byte_input))
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (PTree.empty composite)
    composites_match_empty) as H.
  rewrite (list_to_of _ _ composite_to_of) in H. unfold build_composite_env in B. rewrite B in H.
  change (exists c, L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes empty_byte_input) =
    L.Except_ok_inst3 _ _ c).
  destruct (L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes empty_byte_input)) as [e|c];
    [exact (False_ind _ H) | exists c; reflexivity].
Qed.

Definition empty_byte_composites : LComposites :=
  match LBuild (LTypes empty_byte_input) with
  | L.Except_ok_inst3 _ _ c => c
  | L.Except_error_inst3 _ _ _ => L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty
  end.

Lemma empty_byte_build_eq :
  LBuild (LTypes empty_byte_input) = L.Except_ok_inst3 LLayoutError LComposites empty_byte_composites.
Proof. unfold empty_byte_composites. destruct empty_byte_build_ok as [c E]. rewrite E. reflexivity. Qed.

Lemma empty_byte_check :
  Lean.eq (LBuild (LTypes empty_byte_input)) (L.Except_ok_inst3 LLayoutError LComposites empty_byte_composites).
Proof. rewrite <- empty_byte_build_eq. exact (Lean.eq_refl _). Qed.

Definition empty_byte : L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram :=
  L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_mk empty_byte_input empty_byte_composites empty_byte_check.

Theorem empty_byte_program : exists cp, program_of_lean (LInput empty_byte) = OK cp.
Proof.
  destruct (program_of_lean (LInput empty_byte)) as [cp|e] eqn:P; [exists cp; reflexivity|].
  exfalso. apply make_program_error in P. destruct empty_byte_composite_env as [ce B].
  change (build_composite_env (list_of_lean composite_of_lean (LTypes empty_byte_input)) = Error e) in P.
  rewrite B in P. discriminate P.
Qed.

(** * The initial memory and the function [emptyByte] *)

(** The definitions of the program are those of the input. *)
Lemma empty_byte_defmap cp : program_of_lean (LInput empty_byte) = OK cp ->
  prog_defmap cp = PTree_Properties.of_list (list_of_lean entry_of_lean (Bridge.ImportStep.definitions empty_byte_input)).
Proof.
  intros P. apply make_program_fields in P. destruct P as (_ & D & _).
  unfold AST.prog_defmap. change (PTree_Properties.of_list (Ctypes.prog_defs cp) =
    PTree_Properties.of_list (list_of_lean entry_of_lean (Bridge.ImportStep.definitions empty_byte_input))).
  rewrite D. reflexivity.
Qed.

(** [Genv.init_mem] succeeds at the program of [empty_byte]: [globals_init_b]
    (ClightEq.v) of its 97 definitions, computed by [lazy]. *)
Theorem empty_byte_init_mem cp : program_of_lean (LInput empty_byte) = OK cp -> exists m0, Genv.init_mem cp = Some m0.
Proof.
  intros P. apply init_mem_of_globals_init_b. apply make_program_fields in P. destruct P as (_ & D & _).
  change (globals_init_b (Ctypes.prog_defs cp) = true). rewrite D. lazy. reflexivity.
Qed.

(** The identifiers of [lp_leanCodegen_LeanCodegen_EndToEnd_EmptyByte_emptyByte]
    and of [lean_internal_panic_unreachable] in the program. *)
Definition empty_byte_id : positive := 1185213870697213250872739220804489920996244273343551874858200953294066514400019597728342034856439676786382398298991231034749982379837245070562263597743462901392762020888592762827504721999691546551376370047005336265682490737876298421367250877292913532027820811251736156945208954424231791642292250830673914222100563538012016940761926317514618770653184%positive.
Definition panic_id : positive := 22629711241645788967520716149614075450361013285768173990205725498742670965098539547534806772924267252416274186901082393998928758179922431928010718939679852144028904110675526045099220863153164877824%positive.

(** The definition at [empty_byte_id] is the import of [.internal
    emptyByteFunction]. *)
Lemma empty_byte_defmap_function cp : program_of_lean (LInput empty_byte) = OK cp ->
  (prog_defmap cp) ! empty_byte_id = Some (Gfun (fundef_of_lean LEmptyByteFundef)).
Proof. intros P. rewrite (empty_byte_defmap cp P). reflexivity. Qed.

(** The symbol [empty_byte_id] has a block, at which CompCert's
    [Genv.find_funct_ptr] and Lean's [findFunctionPointer] find the import
    of [.internal emptyByteFunction]. *)
Theorem empty_byte_function_lean cp : program_of_lean (LInput empty_byte) = OK cp ->
  exists b, Genv.find_symbol (Genv.globalenv cp) empty_byte_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LEmptyByteFundef) /\
    LFindFunction (LInput empty_byte) (positive_to_lean b) = L.Option_some_inst1 _ LEmptyByteFundef.
Proof.
  intros P.
  destruct (proj1 (Genv.find_def_symbol cp empty_byte_id (Gfun (fundef_of_lean LEmptyByteFundef)))
    (empty_byte_defmap_function cp P)) as (b & Hb & Hd).
  assert (Hf : Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LEmptyByteFundef))
    by exact (proj2 (Genv.find_funct_ptr_iff _ b _) Hd).
  exists b. refine (conj Hb (conj Hf _)).
  pose proof (findFunctionPointer_match _ _ b P) as Fp. rewrite Hf in Fp.
  destruct (LFindFunction (LInput empty_byte) (positive_to_lean b)) as [|fdl]; [discriminate Fp|].
  injection Fp as Fd. rewrite (fundef_of_lean_injective fdl LEmptyByteFundef Fd). reflexivity.
Qed.

(** * The imported statement at [empty_byte] *)

Theorem empty_byte_reaches_panic_of_lean r :
  Box L.BridgeCompose_EmptyByteReachesPanic ->
  exists cp m0 s,
    program_of_lean (LInput empty_byte) = OK cp /\ Genv.init_mem cp = Some m0 /\
    LInitialMemory (LInput empty_byte) = L.Option_some_inst1 _ s /\ mem_match s m0 /\
    forall v k, Box (StrictProp.Squash (exists Es sg tys ty cc k' s',
      Box (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM empty_byte r) (LEntry empty_byte r)
        (LCalling empty_byte r LEmptyByteFundef
          (L.List_cons_inst1 _ (LValueInt (L.UInt8_toUInt32 v)) (L.List_nil_inst1 _)) k s) Es
        (LCalling empty_byte r (LExternal (LExternalOf L.BridgeCompose_panicName sg) tys ty cc)
          (L.List_nil_inst1 _) k' s')))).
Proof.
  intros [H]. destruct empty_byte_program as [cp P]. destruct (empty_byte_init_mem cp P) as [m0 Hm].
  destruct (init_mem_lean _ _ _ P Hm) as (s & Es0 & Ms).
  exists cp, m0, s. refine (conj P (conj Hm (conj Es0 (conj Ms _)))).
  intros v k. apply box.
  destruct (H empty_byte (Lean.eq_refl _) r v s k) as [Es X].
  destruct X as [sg X]. destruct X as [tys X]. destruct X as [ty X]. destruct X as [cc X].
  destruct X as [k' X]. destruct X as [s' X].
  apply StrictProp.squash.
  exists Es, sg, tys, ty, cc, k', s'. exact (box _ X).
Qed.

(** * The CompCert run to the call of the panic function *)

(** The signature that the program declares for
    [lean_internal_panic_unreachable] ([void (void)], the default calling
    convention), and the Lean external function at it. *)
Definition panic_signature := signature_to_lean (mksignature nil Xvoid cc_default).
Definition panic_external : LExternalFunction := LExternalOf L.BridgeCompose_panicName panic_signature.

(** The functions a run from the call of [emptyByte] may call: the one at
    [empty_byte_id], and the external function [panic_external]. *)
Definition empty_byte_allowed (cp : Clight.program) (fd : fundef) : Prop :=
  (prog_defmap cp) ! empty_byte_id = Some (Gfun fd) \/
  exists tys ty cc, fd = External (ef_of_lean panic_external) tys ty cc.

(** [emptyByte] is an internal function whose body
    ([lean_internal_panic_unreachable();] under a label) is in
    [stmt_fragment] and whose one call is of the panic function. *)
Lemma empty_byte_lookup cp : program_of_lean (LInput empty_byte) = OK cp ->
  exists f, (prog_defmap cp) ! empty_byte_id = Some (Gfun (Internal f)) /\ stmt_fragment f (fn_body f) /\
    stmt_calls (Clight.globalenv cp) (empty_byte_allowed cp) env_in f (fn_body f).
Proof.
  intros P. pose proof (empty_byte_defmap cp P) as D.
  rewrite D. eexists. split; [reflexivity|].
  split; [lazy; fragment_trivial|].
  lazy -[Clight.globalenv empty_byte_allowed env_in call_ok]; repeat first [exact I | split].
  apply call_ok_of_defmap; [| reflexivity |].
  - lazy. intros H. repeat (destruct H as [H|H]; [discriminate H|]). exact H.
  - intros fd F. right. rewrite D in F. lazy in F. injection F as <-. eexists _, _, _. reflexivity.
Qed.

(** The internal function of [empty_byte_allowed] is [emptyByte]. *)
Lemma empty_byte_internal cp : program_of_lean (LInput empty_byte) = OK cp ->
  forall f, empty_byte_allowed cp (Internal f) ->
  stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) (empty_byte_allowed cp) env_in f (fn_body f).
Proof.
  intros P f [D | (tys & ty & cc & E)]; [|discriminate E].
  destruct (empty_byte_lookup cp P) as (g & G & F1 & F2).
  rewrite G in D. injection D as D. subst f. exact (conj F1 F2).
Qed.

(** The contract of a function that does not return: the runtime [r] has
    no call of the Lean external function [ef].
    [lean_internal_panic_unreachable] is such a function (it aborts). *)
Definition runtime_noreturn (r : LRuntime) (ef : LExternalFunction) : Prop :=
  forall args (s : LMem) E v s', Box (LExternalCall r ef args s E v s') -> False.

(** The contract [runtime_noreturn] at [panic_external] is satisfiable:
    it holds at [no_runtime] (External.v), the runtime with no external
    calls. *)
Example no_call_runtime_noreturn : runtime_noreturn no_runtime panic_external.
Proof. intros args s E v s' [C]. destruct C. Qed.

(** From Lean to CompCert at a function that does not return:
    [step1_lean_matched] holds at its [Callstate], since the Lean model
    has no step there ([external_call_compcert] holds vacuously). *)
Lemma step1_lean_matched_noreturn p r cp ef tys ty cc vargs k m :
  runtime_noreturn r ef -> step1_lean_matched p r cp (Callstate (External (ef_of_lean ef) tys ty cc) vargs k m).
Proof.
  intros N. apply step1_lean_matched_external.
  intros vargs' s m' E v s' _ C. destruct (N _ _ _ _ _ C).
Qed.

(** The premise of [star_step1_lean_of_calls] at [empty_byte_allowed]:
    [step1_lean_matched] at the [Callstate] of each external function in
    it, that is of the panic function, under [runtime_noreturn]. *)
Theorem empty_byte_lean_external r cp :
  runtime_noreturn r panic_external ->
  program_of_lean (LInput empty_byte) = OK cp ->
  forall ef tys ty cc vargs k m, empty_byte_allowed cp (External ef tys ty cc) ->
    step1_lean_matched empty_byte r cp (Callstate (External ef tys ty cc) vargs k m).
Proof.
  intros N P ef tys ty cc vargs k m [D | (tys' & ty' & cc' & E)].
  - destruct (empty_byte_lookup cp P) as (g & G & _). rewrite G in D. discriminate D.
  - injection E as Ee Et Ety Ec. subst ef tys ty cc.
    exact (step1_lean_matched_noreturn empty_byte r cp panic_external tys' ty' cc' vargs k m N).
Qed.

(** EmptyByte to CompCert: from the imported statement [Box
    L.BridgeCompose_EmptyByteReachesPanic] and the contract
    [runtime_noreturn r panic_external] (the runtime has no call of
    [lean_internal_panic_unreachable] at the signature the program
    declares), at the program [cp] of [empty_byte] ([empty_byte_program]
    gives it): [Genv.init_mem cp] gives a memory [m0], related to Lean's
    [Global.initialMemory] [s]; the symbol of [emptyByte] has a block [b]
    at which [Genv.find_funct_ptr] finds the import of [.internal
    emptyByteFunction]; and for every imported [v : UInt8], under
    [StrictProp.Squash], the Lean run of the premise from the call of
    [emptyByte] on [[.int v.toUInt32]] from [stop] in [s] to a call of
    [lean_internal_panic_unreachable] with no arguments has [n] empty
    traces, and CompCert's [Smallstep.star step1] of [cp] goes from the
    call of the same function on [[Vint]] of [v.toUInt32] from [Kstop] in
    [m0], with the empty trace, to the [Callstate] of the same external
    function with no arguments, with a related continuation and memory. *)
Theorem empty_byte_reaches_panic_compcert r cp :
  Box L.BridgeCompose_EmptyByteReachesPanic ->
  runtime_noreturn r panic_external ->
  program_of_lean (LInput empty_byte) = OK cp ->
  exists m0 b s,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) empty_byte_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LEmptyByteFundef) /\
    LInitialMemory (LInput empty_byte) = L.Option_some_inst1 _ s /\ mem_match s m0 /\
    forall v, Box (StrictProp.Squash (exists Es sg tys ty cc k' s',
      Box (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM empty_byte r) (LEntry empty_byte r)
        (LCalling empty_byte r LEmptyByteFundef
          (L.List_cons_inst1 _ (LValueInt (L.UInt8_toUInt32 v)) (L.List_nil_inst1 _)) (LStop empty_byte r) s) Es
        (LCalling empty_byte r (LExternal (LExternalOf L.BridgeCompose_panicName sg) tys ty cc)
          (L.List_nil_inst1 _) k' s')) /\
      (exists n, Es = empty_traces empty_byte r n) /\
      exists k'' m',
        Smallstep.star step1 (Clight.globalenv cp)
          (Callstate (fundef_of_lean LEmptyByteFundef) (Vint (uint32_of_lean (L.UInt8_toUInt32 v)) :: nil) Kstop m0)
          E0
          (Callstate (fundef_of_lean (LExternal (LExternalOf L.BridgeCompose_panicName sg) tys ty cc)) nil k'' m') /\
        cont_match empty_byte r k' k'' /\ mem_match s' m')).
Proof.
  intros [H] N P.
  destruct (empty_byte_init_mem cp P) as [m0 Hm].
  destruct (empty_byte_function_lean cp P) as (b & Hb & Hf & Ef).
  destruct (init_mem_lean _ _ _ P Hm) as (s & Es0 & Ms).
  exists m0, b, s. refine (conj Hm (conj Hb (conj Hf (conj Es0 (conj Ms _))))).
  intros v.
  destruct (callstate_init_lean_of_calls empty_byte r cp (empty_byte_allowed cp) env_in m0 b
    (fundef_of_lean LEmptyByteFundef) (Vint (uint32_of_lean (L.UInt8_toUInt32 v)) :: nil) P
    (empty_byte_internal cp P) (function_entry1_env_in (Clight.globalenv cp)) (empty_byte_lean_external r cp N P)
    Hm Hf (or_introl (empty_byte_defmap_function cp P))) as (fdl & s1 & Ef1 & Ei1 & T).
  rewrite Ef in Ef1. injection Ef1 as Ef1. subst fdl.
  rewrite Es0 in Ei1. injection Ei1 as Ei1. subst s1.
  apply box.
  destruct (H empty_byte (Lean.eq_refl _) r v s (LStop empty_byte r)) as [Es X].
  destruct X as [sg X]. destruct X as [tys X]. destruct X as [ty X]. destruct X as [cc X].
  destruct X as [k' X]. destruct X as [s' X].
  assert (B : Box (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM empty_byte r) (LEntry empty_byte r)
    (LCalling empty_byte r LEmptyByteFundef
      (list_to_lean val_to_lean (Vint (uint32_of_lean (L.UInt8_toUInt32 v)) :: nil)) (LStop empty_byte r) s) Es
    (LCalling empty_byte r (LExternal (LExternalOf L.BridgeCompose_panicName sg) tys ty cc)
      (L.List_nil_inst1 _) k' s'))).
  { rewrite tone_of_arguments_lean. exact (box _ X). }
  destruct (T Es _ B) as [Q]. destruct Q as [[Hn (S' & St & M')]].
  destruct S' as [f s2 k e le m | fd args k m | v' k m]; cbn [state_match] in M'; try contradiction.
  destruct M' as (Fd & Ea & Ck & Mm). subst fd.
  destruct args as [|a args]; [|discriminate Ea].
  apply StrictProp.squash.
  exists Es, sg, tys, ty, cc, k', s'.
  refine (conj (box _ X) (conj Hn _)).
  exists k, m. exact (conj St (conj Ck Mm)).
Qed.

Print Assumptions Bridge.EmptyByteCompose.empty_byte_program.
Print Assumptions Bridge.EmptyByteCompose.empty_byte_init_mem.
Print Assumptions Bridge.EmptyByteCompose.empty_byte_function_lean.
Print Assumptions Bridge.EmptyByteCompose.empty_byte_reaches_panic_of_lean.
Print Assumptions Bridge.EmptyByteCompose.no_call_runtime_noreturn.
Print Assumptions Bridge.EmptyByteCompose.empty_byte_lean_external.
Print Assumptions Bridge.EmptyByteCompose.empty_byte_reaches_panic_compcert.
Print L.BridgeCompose_EmptyByteReachesPanic.
