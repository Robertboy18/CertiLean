(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The initial states (README.md, S7): the memory of [Genv.init_mem] and
    the call of a function from [Kstop] in it, related to Lean's
    [Global.initialMemory] and the Lean call, and CompCert's
    [initial_state] related to Lean's [ClightSemantics.InitialState].

    - [init_mem_lean]: for every input [u] that translates to a Clight
      program [cp], if [Genv.init_mem cp] gives the memory [m0], then
      Lean's [Global.initialMemory u] gives a state related to [m0] by
      [mem_match] ([initialMemory_match]).
    - [callstate_init_match]: for every checked program [p] whose input
      translates to [cp], the call from [Kstop] in the memory of
      [Genv.init_mem cp] of a function that [Genv.find_funct_ptr] finds at
      a block, with any arguments, is related by [state_match] to the Lean
      call, from [stop] in the memory of [Global.initialMemory], of the
      function that [findFunctionPointer] finds at the image of the block.
    - [initial_state_match]: every CompCert [initial_state] of [cp] is
      related by [state_match] to a Lean [InitialState] of the model at
      the input.
    - [keep_opt_init_star]: S7 from CompCert to Lean at the emitted
      program [keep_opt] of KeepOpt.v from the call of [keepOpt] in the
      memory of [Genv.init_mem], under the two hypotheses of
      [keep_opt_star_match].  The input of [keepOpt] has no [main], so
      CompCert has no [initial_state] for it, and the call of [keepOpt]
      from [Kstop] is where its executions start.
    - [callstate_init_lean_of_calls]: S7 from Lean to CompCert from the
      call of a function in [A] from [Kstop] in the memory of
      [Genv.init_mem], under the hypotheses of [star_step1_lean_of_calls];
      [returning_stop_match]: a Lean return to [stop] is related only to a
      CompCert [Returnstate] to [Kstop].
    - [tone_of_init_lean], [tone_of_init_returns]: its instance at the
      emitted program [tone_of] of Emitted.v from the call of [toneOf],
      with no hypothesis on external functions, and the return of a run
      to [stop]; [tone_of_init_mem_lean], [tone_of_init_mem_returns] (at
      the end) also discharge [Genv.init_mem] and the block of [toneOf].
    - [keep_opt_init_lean]: its instance at [keep_opt] from the call of
      [keepOpt], under the hypotheses of [keep_opt_lean_external] at
      [lean_inc] (KeepOpt.v); [keep_opt_init_mem_lean] at the end too.
    - [state_allowed_star], [callstate_init_calls]: every [Callstate] that
      a CompCert run from the call of a function of [A] from [Kstop]
      reaches is the call of a function of [A]; [tone_of_init_calls],
      [keep_opt_init_calls]: from the call of [toneOf] the runs reach only
      [tone] and [toneOf], from the call of [keepOpt] only [keepOpt] and
      [lean_inc].
    - [tone_of_block], [keep_opt_block]: the symbol of the exported
      function has a block at which [Genv.find_funct_ptr] finds it, an
      internal function; [tone_of_no_initial_state],
      [keep_opt_no_initial_state]: CompCert has no [initial_state] for
      either program (no definition is at the [prog_main] identifier).
    - The last sections: [Genv.init_mem] succeeds at both programs, and a
      [main] with parameters has no [initial_state]; [Print Assumptions]. *)
From Stdlib Require Import ZArith List.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
From compcert Require Smallstep.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call Bridge.Layout
  Bridge.External Bridge.Emitted Bridge.KeepOpt Bridge.ClightEq.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LState p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State (CM p r)).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LCalling p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling (CM p r)).
Local Abbreviation LStop p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop (CM p r)).
Local Abbreviation LInitial p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_InitialState (CM p r) (LInput p)).
Local Abbreviation LFE1 p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1 (CM p r) (L.LeanCodegen_CompCert_V318_Concrete_allocator p r)).
Local Abbreviation LSteps p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM p r) (LFE1 p r)).
Local Abbreviation LIncIncludes := L.BridgeEmitted_IncIncludes.
Local Abbreviation LFindFunction u :=
  (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findFunctionPointer
     (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u)).
Local Abbreviation LInitialMemory := L.LeanCodegen_CompCert_V318_Concrete_Global_initialMemory.
Local Abbreviation LReturning p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning (CM p r)).

(** * The initial memory and the call from [Kstop] *)

Corollary init_mem_lean u cp m0 :
  program_of_lean u = OK cp -> Genv.init_mem cp = Some m0 ->
  exists s, LInitialMemory u = L.Option_some_inst1 _ s /\ mem_match s m0.
Proof.
  intros P Hm. pose proof (initialMemory_match u cp P) as Mm. rewrite Hm in Mm.
  destruct (LInitialMemory u) as [|s]; [destruct Mm|].
  exists s. exact (conj eq_refl Mm).
Qed.

Theorem callstate_init_match p r cp b fd vargs m0 :
  program_of_lean (LInput p) = OK cp ->
  Genv.init_mem cp = Some m0 -> Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd ->
  exists fdl s,
    LFindFunction (LInput p) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput p) = L.Option_some_inst1 _ s /\
    state_match p r (LCalling p r fdl (list_to_lean val_to_lean vargs) (LStop p r) s) (Callstate fd vargs Kstop m0).
Proof.
  intros P Hm Hf.
  destruct (init_mem_lean _ _ _ P Hm) as (s & Es & Ms).
  pose proof (findFunctionPointer_match _ _ b P) as Fp. rewrite Hf in Fp.
  destruct (LFindFunction (LInput p) (positive_to_lean b)) as [|fdl] eqn:Ef; [discriminate Fp|].
  injection Fp as Fd. exists fdl, s.
  refine (conj eq_refl (conj Es _)).
  exact (conj Fd (conj eq_refl (conj I Ms))).
Qed.

(** * CompCert's initial state and Lean's [InitialState] *)

Theorem initial_state_match p r cp S' :
  program_of_lean (LInput p) = OK cp ->
  initial_state cp S' -> exists S, Box (LInitial p r S) /\ state_match p r S S'.
Proof.
  intros P I0. case I0. intros b fd m0 ge0 Hm Hb Hf Ht.
  destruct (callstate_init_match p r cp b fd nil m0 P Hm Hf) as (fdl & s & Ef & Es & M).
  pose proof (globalenv_symbols_match _ _ P (L.main (LInput p))) as Sy.
  pose proof (make_program_fields _ _ _ _ _ P) as (_ & _ & _ & Pm & _).
  assert (Sb : L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findSymbol
      (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram (LInput p)) (L.main (LInput p)) =
    L.Option_some_inst1 _ (positive_to_lean b)).
  { rewrite Sy, <- Pm. change (Genv.find_symbol (Genv.globalenv cp) (prog_main cp) = Some b) in Hb.
    rewrite Hb. reflexivity. }
  exists (LCalling p r fdl (list_to_lean val_to_lean nil) (LStop p r) s). split; [|exact M].
  apply box. econstructor;
    first [exact (L.eq_to_leq _ _ Es) | exact (L.eq_to_leq _ _ Sb) | exact (L.eq_to_leq _ _ Ef) | idtac].
  apply L.eq_to_leq. destruct M as (Fd & _).
  rewrite <- (type_to_of (L.LeanCodegen_CompCert_V318_ClightSemantics_fundefType fdl)), <- fundefType_of_lean, Fd, Ht.
  reflexivity.
Qed.

(** * The emitted program of the [keepOpt] certificate *)

Theorem keep_opt_init_star r cp m0 b fd vargs t S'' :
  Box (LIncIncludes r) ->
  contract_sound external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  Genv.init_mem cp = Some m0 ->
  Genv.find_symbol (Genv.globalenv cp) keep_opt_id = Some b ->
  Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd ->
  Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) t S'' ->
  t = E0 /\ exists fdl s n L',
    LFindFunction (LInput keep_opt) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput keep_opt) = L.Option_some_inst1 _ s /\
    Box (LSteps keep_opt r (LCalling keep_opt r fdl (list_to_lean val_to_lean vargs) (LStop keep_opt r) s)
      (empty_traces keep_opt r n) L') /\
    state_match keep_opt r L' S''.
Proof.
  intros Hi Hs P Hm Hb Hf H.
  destruct (keep_opt_lookup cp P) as (f & D & _).
  destruct (proj1 (Genv.find_def_symbol cp keep_opt_id (Gfun (Internal f))) D) as (b' & Hb' & Hd).
  rewrite Hb in Hb'. injection Hb' as <-.
  apply Genv.find_funct_ptr_iff in Hd. rewrite Hd in Hf. injection Hf as <-.
  destruct (callstate_init_match keep_opt r cp b (Internal f) vargs m0 P Hm Hd) as (fdl & s & Ef & Es & M).
  destruct (keep_opt_star_match r cp _ _ t S'' Hi Hs P (keep_opt_callstate_allowed cp f vargs m0 P D) M H)
    as (-> & n & L' & B & M').
  split; [reflexivity|]. exists fdl, s, n, L'. exact (conj Ef (conj Es (conj B M'))).
Qed.

(** * From Lean to CompCert from the call of a function from [Kstop] *)

(** S7 from Lean to CompCert from the call, from [Kstop] in the memory
    of [Genv.init_mem cp], of a function [fd] in [A] that
    [Genv.find_funct_ptr] finds at a block [b], under the hypotheses of
    [star_step1_lean_of_calls]: Lean's [findFunctionPointer] finds a
    function [fdl] at the image of [b], Lean's [Global.initialMemory] gives
    a memory [s], and every Lean [Steps] from the Lean call of [fdl] from
    [stop] in [s], at the image of the arguments, has empty traces and is
    matched by [Smallstep.star step1] with the empty trace from the
    CompCert call to a related state, under [StrictProp.Squash]. *)
Theorem callstate_init_lean_of_calls p r cp A E m0 b fd vargs :
  program_of_lean (LInput p) = OK cp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  Genv.init_mem cp = Some m0 -> Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd -> A fd ->
  exists fdl s,
    LFindFunction (LInput p) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput p) = L.Option_some_inst1 _ s /\
    forall Es L',
      Box (LSteps p r (LCalling p r fdl (list_to_lean val_to_lean vargs) (LStop p r) s) Es L') ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces p r n) /\
        exists S', Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) E0 S' /\
          state_match p r L' S')).
Proof.
  intros P Pa Pe Px Hm Hf Afd.
  destruct (callstate_init_match p r cp b fd vargs m0 P Hm Hf) as (fdl & s & Ef & Em & M).
  exists fdl, s. refine (conj Ef (conj Em _)). intros Es L' H.
  assert (Z : state_allowed (Clight.globalenv cp) A E (Callstate fd vargs Kstop m0)).
  { cbn [state_allowed state_fragment state_calls cont_fragment cont_calls].
    split; [split; [|exact (fun _ => I)] | exact (conj Afd (fun _ => I))].
    destruct fd as [f | ef tys ty cc]; [exact (proj1 (Pa f Afd)) | exact I]. }
  exact (star_step1_lean_of_calls p r cp A E _ _ Es L' P Pa Pe Px Z M H).
Qed.

(** A Lean state that returns the image of [v] to [stop] is related only
    to a CompCert [Returnstate] of [v] to [Kstop]. *)
Lemma returning_stop_match p r v s S :
  state_match p r (LReturning p r (val_to_lean v) (LStop p r) s) S ->
  exists m, S = Returnstate v Kstop m /\ mem_match s m.
Proof.
  intros Mf.
  destruct S as [f s1 k e le m | fd args k m | v' k' m]; cbn [state_match] in Mf; try contradiction.
  destruct Mf as (Ev & Ck & Mm).
  apply (f_equal val_of_lean) in Ev. rewrite !val_of_to in Ev. subst v'.
  destruct k'; cbn [cont_match] in Ck; try contradiction.
  exists m. exact (conj eq_refl Mm).
Qed.

(** At the emitted program [tone_of] (Emitted.v), from the call of
    [toneOf]: [callstate_init_lean_of_calls] at [tone_of_allowed] and
    [env_in].  [tone] and [toneOf] are internal and call no external
    function, so no hypothesis on an external function remains (the runs
    reach none that the program declares).  [tone_of_init_mem_lean] below discharges [Genv.init_mem]
    and the block [b] of [toneOf]; [program_of_lean] (true at one [cp]) and the Lean run [LSteps] remain. *)
Theorem tone_of_init_lean r cp m0 b fd vargs :
  program_of_lean (LInput tone_of) = OK cp ->
  Genv.init_mem cp = Some m0 ->
  Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b ->
  Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd ->
  exists fdl s,
    LFindFunction (LInput tone_of) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput tone_of) = L.Option_some_inst1 _ s /\
    forall Es L',
      Box (LSteps tone_of r (LCalling tone_of r fdl (list_to_lean val_to_lean vargs) (LStop tone_of r) s) Es L') ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces tone_of r n) /\
        exists S', Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) E0 S' /\
          state_match tone_of r L' S')).
Proof.
  intros P Hm Hb Hf.
  apply (callstate_init_lean_of_calls tone_of r cp (tone_of_allowed cp) env_in m0 b fd vargs P
    (tone_of_internal cp P) (function_entry1_env_in (Clight.globalenv cp))
    (fun ef tys ty cc vargs k m A => False_ind _ (tone_of_no_external cp P ef tys ty cc A)) Hm Hf).
  right. apply (proj2 (Genv.find_def_symbol cp tone_of_id (Gfun fd))).
  exists b. exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b fd) Hf)).
Qed.

(** The Lean runs of [tone_of_init_lean] that return a value [v] to
    [stop]: the CompCert call of [toneOf] returns [v] to [Kstop], with the
    empty trace, in a memory related to the Lean final memory. *)
Corollary tone_of_init_returns r cp m0 b fd vargs :
  program_of_lean (LInput tone_of) = OK cp ->
  Genv.init_mem cp = Some m0 ->
  Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b ->
  Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd ->
  exists fdl s,
    LFindFunction (LInput tone_of) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput tone_of) = L.Option_some_inst1 _ s /\
    forall Es v s',
      Box (LSteps tone_of r (LCalling tone_of r fdl (list_to_lean val_to_lean vargs) (LStop tone_of r) s) Es
        (LReturning tone_of r (val_to_lean v) (LStop tone_of r) s')) ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces tone_of r n) /\
        exists m', Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) E0
          (Returnstate v Kstop m') /\ mem_match s' m')).
Proof.
  intros P Hm Hb Hf.
  destruct (tone_of_init_lean r cp m0 b fd vargs P Hm Hb Hf) as (fdl & s & Ef & Em & T).
  exists fdl, s. refine (conj Ef (conj Em _)). intros Es v s' H.
  destruct (T _ _ H) as [Q]. apply box. destruct Q as [Q]. apply StrictProp.squash.
  destruct Q as [N (S' & St & M')]. split; [exact N|].
  destruct (returning_stop_match _ _ _ _ _ M') as (m' & -> & Mm). exists m'. exact (conj St Mm).
Qed.

(** At the emitted program [keep_opt] (KeepOpt.v), from the call of
    [keepOpt]: [callstate_init_lean_of_calls] at [keep_opt_allowed] and
    [env_in], under the two hypotheses of [keep_opt_lean_external] at
    [lean_inc], the one external function that the runs reach. *)
Theorem keep_opt_init_lean r cp m0 b fd vargs :
  runtime_only r inc_external inc_rule ->
  contract_admits external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  Genv.init_mem cp = Some m0 ->
  Genv.find_symbol (Genv.globalenv cp) keep_opt_id = Some b ->
  Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd ->
  exists fdl s,
    LFindFunction (LInput keep_opt) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput keep_opt) = L.Option_some_inst1 _ s /\
    forall Es L',
      Box (LSteps keep_opt r (LCalling keep_opt r fdl (list_to_lean val_to_lean vargs) (LStop keep_opt r) s) Es L') ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces keep_opt r n) /\
        exists S', Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) E0 S' /\
          state_match keep_opt r L' S')).
Proof.
  intros Hr Hc P Hm Hb Hf.
  apply (callstate_init_lean_of_calls keep_opt r cp (keep_opt_allowed cp) env_in m0 b fd vargs P
    (keep_opt_internal cp P) (function_entry1_env_in (Clight.globalenv cp)) (keep_opt_lean_external r cp Hr Hc P)
    Hm Hf).
  left. apply (proj2 (Genv.find_def_symbol cp keep_opt_id (Gfun fd))).
  exists b. exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b fd) Hf)).
Qed.

(** * The functions that the CompCert runs from the call reach *)

(** [Smallstep.star step1] preserves [state_allowed] under the hypotheses
    of [state_allowed_step]. *)
Lemma state_allowed_star (ge : genv) A E S t S' :
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls ge A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 ge f vargs m e le m' -> E f e) ->
  Smallstep.star step1 ge S t S' -> state_allowed ge A E S -> state_allowed ge A E S'.
Proof.
  intros Pa Pe H. induction H as [s | s1 t1 s2 t2 s3 t St _ IH _]; intros Z;
    [exact Z | exact (IH (state_allowed_step ge A E s1 t1 s2 Pa Pe St Z))].
Qed.

(** Under the hypotheses of [state_allowed_step], every [Callstate] that a
    CompCert run from the call of a function of [A] from [Kstop] reaches is
    the call of a function of [A]. *)
Corollary callstate_init_calls cp A E fd vargs m0 t fd' vargs' k m :
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  A fd ->
  Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) t (Callstate fd' vargs' k m) -> A fd'.
Proof.
  intros Pa Pe Afd H.
  assert (Z : state_allowed (Clight.globalenv cp) A E (Callstate fd vargs Kstop m0)).
  { cbn [state_allowed state_fragment state_calls cont_fragment cont_calls].
    split; [split; [|exact (fun _ => I)] | exact (conj Afd (fun _ => I))].
    destruct fd as [f | ef tys ty cc]; [exact (proj1 (Pa f Afd)) | exact I]. }
  exact (proj1 (proj2 (state_allowed_star _ _ _ _ _ _ Pa Pe H Z))).
Qed.

(** At [tone_of], from the call of [toneOf]: every [Callstate] that a
    CompCert run reaches is the call of [tone] or [toneOf], an internal
    function; the runs reach no external function that the program
    declares. *)
Theorem tone_of_init_calls cp b fd vargs m0 t fd' vargs' k m :
  program_of_lean (LInput tone_of) = OK cp ->
  Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b ->
  Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd ->
  Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) t (Callstate fd' vargs' k m) ->
  tone_of_allowed cp fd' /\ exists f, fd' = Internal f.
Proof.
  intros P Hb Hf H.
  assert (A' : tone_of_allowed cp fd').
  { apply (callstate_init_calls cp (tone_of_allowed cp) env_in fd vargs m0 t fd' vargs' k m
      (tone_of_internal cp P) (function_entry1_env_in (Clight.globalenv cp))); [|exact H].
    right. apply (proj2 (Genv.find_def_symbol cp tone_of_id (Gfun fd))).
    exists b. exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b fd) Hf)). }
  split; [exact A'|].
  destruct fd' as [f | ef tys ty cc]; [exists f; reflexivity | destruct (tone_of_no_external cp P ef tys ty cc A')].
Qed.

(** At [keep_opt], from the call of [keepOpt]: every [Callstate] that a
    CompCert run reaches is the call of [keepOpt] or of the external
    function [lean_inc]; of the external functions that the program
    declares, the runs reach only [lean_inc]. *)
Theorem keep_opt_init_calls cp b fd vargs m0 t fd' vargs' k m :
  program_of_lean (LInput keep_opt) = OK cp ->
  Genv.find_symbol (Genv.globalenv cp) keep_opt_id = Some b ->
  Genv.find_funct_ptr (Genv.globalenv cp) b = Some fd ->
  Smallstep.star step1 (Clight.globalenv cp) (Callstate fd vargs Kstop m0) t (Callstate fd' vargs' k m) ->
  keep_opt_allowed cp fd'.
Proof.
  intros P Hb Hf H.
  apply (callstate_init_calls cp (keep_opt_allowed cp) env_in fd vargs m0 t fd' vargs' k m
    (keep_opt_internal cp P) (function_entry1_env_in (Clight.globalenv cp))); [|exact H].
  left. apply (proj2 (Genv.find_def_symbol cp keep_opt_id (Gfun fd))).
  exists b. exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b fd) Hf)).
Qed.

(** * The exported function has a block; CompCert has no [initial_state] *)

(** CompCert has no [initial_state] for the program of [tone_of]: no
    definition of its input is at its [prog_main] identifier. *)
Lemma tone_of_no_initial_state cp S : program_of_lean (LInput tone_of) = OK cp -> ~ initial_state cp S.
Proof.
  intros P I0. destruct I0 as [b f m0 ge0 _ Hb Hf _].
  assert (D : (prog_defmap cp) ! (Ctypes.prog_main cp) = Some (Gfun f)).
  { apply (proj2 (Genv.find_def_symbol cp (Ctypes.prog_main cp) (Gfun f))). exists b.
    exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b f) Hf)). }
  pose proof P as P'. apply make_program_fields in P'. destruct P' as (_ & _ & _ & Em & _).
  rewrite (tone_of_defmap cp P), Em in D. lazy in D. discriminate D.
Qed.

(** The symbol [tone_of_id] has a block, at which [Genv.find_funct_ptr]
    finds the internal function [toneOf]. *)
Lemma tone_of_block cp : program_of_lean (LInput tone_of) = OK cp ->
  exists b f, Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (Internal f).
Proof.
  intros P. destruct (tone_of_lookup cp P) as (f & D & _).
  destruct (proj1 (Genv.find_def_symbol cp tone_of_id (Gfun (Internal f))) D) as (b & Hb & Hd).
  exists b, f. exact (conj Hb (proj2 (Genv.find_funct_ptr_iff _ b (Internal f)) Hd)).
Qed.

(** CompCert has no [initial_state] for the program of [keep_opt]: no
    definition of its input is at its [prog_main] identifier. *)
Lemma keep_opt_no_initial_state cp S : program_of_lean (LInput keep_opt) = OK cp -> ~ initial_state cp S.
Proof.
  intros P I0. destruct I0 as [b f m0 ge0 _ Hb Hf _].
  assert (D : (prog_defmap cp) ! (Ctypes.prog_main cp) = Some (Gfun f)).
  { apply (proj2 (Genv.find_def_symbol cp (Ctypes.prog_main cp) (Gfun f))). exists b.
    exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b f) Hf)). }
  pose proof P as P'. apply make_program_fields in P'. destruct P' as (_ & _ & _ & Em & _).
  rewrite (checked_defmap keep_opt_input keep_opt_composite_env cp P), Em in D. lazy in D. discriminate D.
Qed.

(** The symbol [keep_opt_id] has a block, at which [Genv.find_funct_ptr]
    finds the internal function [keepOpt]. *)
Lemma keep_opt_block cp : program_of_lean (LInput keep_opt) = OK cp ->
  exists b f, Genv.find_symbol (Genv.globalenv cp) keep_opt_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (Internal f).
Proof.
  intros P. destruct (keep_opt_lookup cp P) as (f & D & _).
  destruct (proj1 (Genv.find_def_symbol cp keep_opt_id (Gfun (Internal f))) D) as (b & Hb & Hd).
  exists b, f. exact (conj Hb (proj2 (Genv.find_funct_ptr_iff _ b (Internal f)) Hd)).
Qed.

(** * The initial memory of the two emitted programs *)

(** [Genv.init_mem_exists] asks, of every global variable of a program,
    that its initializers are aligned from offset [0] and that every
    [Init_addrof] in them names a symbol of the program.  ClightEq.v's
    [globals_init_b] checks both over the list [prog_defs], and its
    [init_mem_of_globals_init_b] is the soundness lemma.  At [tone_of] and
    [keep_opt] the check is decided by [lazy] over the concrete [prog_defs]
    (each input has one global variable, whose initializer is
    [[Init_int8 0]]). *)

(** [Genv.init_mem] succeeds at the program of [tone_of] (Emitted.v, the
    input [BridgeEmitted.toneOfInput]): [globals_init_b] of its
    definitions, computed by [lazy]. *)
Theorem tone_of_init_mem cp : program_of_lean (LInput tone_of) = OK cp -> exists m0, Genv.init_mem cp = Some m0.
Proof.
  intros P. apply init_mem_of_globals_init_b. apply make_program_fields in P. destruct P as (_ & D & _).
  change (globals_init_b (Ctypes.prog_defs cp) = true). rewrite D. lazy. reflexivity.
Qed.

(** [Genv.init_mem] succeeds at the program of [keep_opt] (KeepOpt.v, the
    input [BridgeEmitted.keepOptInput]). *)
Theorem keep_opt_init_mem cp : program_of_lean (LInput keep_opt) = OK cp -> exists m0, Genv.init_mem cp = Some m0.
Proof.
  intros P. apply init_mem_of_globals_init_b. apply make_program_fields in P. destruct P as (_ & D & _).
  change (globals_init_b (Ctypes.prog_defs cp) = true). rewrite D. lazy. reflexivity.
Qed.

(** * From the call of the exported function in the initial memory *)

(** [tone_of_init_lean] with its hypotheses on the memory and the block
    discharged ([tone_of_init_mem], [tone_of_block]): at the program [cp]
    of [tone_of], for every Lean run from the call of [toneOf] in
    [Global.initialMemory], the CompCert call of [toneOf] from [Kstop] in
    the memory [m0] of [Genv.init_mem cp] reaches a related state with the
    empty trace.  [program_of_lean] holds at exactly one [cp]
    ([tone_of_program]). *)
Theorem tone_of_init_mem_lean r cp vargs :
  program_of_lean (LInput tone_of) = OK cp ->
  exists m0 b f fdl s,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (Internal f) /\
    LFindFunction (LInput tone_of) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput tone_of) = L.Option_some_inst1 _ s /\
    forall Es L',
      Box (LSteps tone_of r (LCalling tone_of r fdl (list_to_lean val_to_lean vargs) (LStop tone_of r) s) Es L') ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces tone_of r n) /\
        exists S', Smallstep.star step1 (Clight.globalenv cp) (Callstate (Internal f) vargs Kstop m0) E0 S' /\
          state_match tone_of r L' S')).
Proof.
  intros P. destruct (tone_of_init_mem cp P) as [m0 Hm]. destruct (tone_of_block cp P) as (b & f & Hb & Hf).
  destruct (tone_of_init_lean r cp m0 b (Internal f) vargs P Hm Hb Hf) as (fdl & s & Ef & Ei & T).
  exists m0, b, f, fdl, s. exact (conj Hm (conj Hb (conj Hf (conj Ef (conj Ei T))))).
Qed.

(** [tone_of_init_returns] with the memory and the block discharged: a
    Lean run from the call of [toneOf] that returns [v] to [stop] is
    matched by a CompCert run from [Callstate] of [toneOf] in [m0] that
    returns [v] to [Kstop], with the empty trace, in a related memory. *)
Theorem tone_of_init_mem_returns r cp vargs :
  program_of_lean (LInput tone_of) = OK cp ->
  exists m0 b f fdl s,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (Internal f) /\
    LFindFunction (LInput tone_of) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput tone_of) = L.Option_some_inst1 _ s /\
    forall Es v s',
      Box (LSteps tone_of r (LCalling tone_of r fdl (list_to_lean val_to_lean vargs) (LStop tone_of r) s) Es
        (LReturning tone_of r (val_to_lean v) (LStop tone_of r) s')) ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces tone_of r n) /\
        exists m', Smallstep.star step1 (Clight.globalenv cp) (Callstate (Internal f) vargs Kstop m0) E0
          (Returnstate v Kstop m') /\ mem_match s' m')).
Proof.
  intros P. destruct (tone_of_init_mem cp P) as [m0 Hm]. destruct (tone_of_block cp P) as (b & f & Hb & Hf).
  destruct (tone_of_init_returns r cp m0 b (Internal f) vargs P Hm Hb Hf) as (fdl & s & Ef & Ei & T).
  exists m0, b, f, fdl, s. exact (conj Hm (conj Hb (conj Hf (conj Ef (conj Ei T))))).
Qed.

(** [keep_opt_init_lean] with the memory and the block discharged
    ([keep_opt_init_mem], [keep_opt_block]), under its two hypotheses
    [runtime_only] and [contract_admits] at [lean_inc] (KeepOpt.v). *)
Theorem keep_opt_init_mem_lean r cp vargs :
  runtime_only r inc_external inc_rule ->
  contract_admits external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  exists m0 b f fdl s,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) keep_opt_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (Internal f) /\
    LFindFunction (LInput keep_opt) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
    LInitialMemory (LInput keep_opt) = L.Option_some_inst1 _ s /\
    forall Es L',
      Box (LSteps keep_opt r (LCalling keep_opt r fdl (list_to_lean val_to_lean vargs) (LStop keep_opt r) s) Es L') ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces keep_opt r n) /\
        exists S', Smallstep.star step1 (Clight.globalenv cp) (Callstate (Internal f) vargs Kstop m0) E0 S' /\
          state_match keep_opt r L' S')).
Proof.
  intros Hr Hc P. destruct (keep_opt_init_mem cp P) as [m0 Hm]. destruct (keep_opt_block cp P) as (b & f & Hb & Hf).
  destruct (keep_opt_init_lean r cp m0 b (Internal f) vargs Hr Hc P Hm Hb Hf) as (fdl & s & Ef & Ei & T).
  exists m0, b, f, fdl, s. exact (conj Hm (conj Hb (conj Hf (conj Ef (conj Ei T))))).
Qed.

(** [keep_opt_init_star] (CompCert to Lean) with the memory and the block
    discharged, under the two hypotheses of [keep_opt_star_match]. *)
Theorem keep_opt_init_mem_star r cp vargs :
  Box (LIncIncludes r) ->
  contract_sound external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  exists m0 b f,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) keep_opt_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (Internal f) /\
    forall t S'', Smallstep.star step1 (Clight.globalenv cp) (Callstate (Internal f) vargs Kstop m0) t S'' ->
      t = E0 /\ exists fdl s n L',
        LFindFunction (LInput keep_opt) (positive_to_lean b) = L.Option_some_inst1 _ fdl /\
        LInitialMemory (LInput keep_opt) = L.Option_some_inst1 _ s /\
        Box (LSteps keep_opt r (LCalling keep_opt r fdl (list_to_lean val_to_lean vargs) (LStop keep_opt r) s)
          (empty_traces keep_opt r n) L') /\
        state_match keep_opt r L' S''.
Proof.
  intros Hi Hs P. destruct (keep_opt_init_mem cp P) as [m0 Hm]. destruct (keep_opt_block cp P) as (b & f & Hb & Hf).
  exists m0, b, f. refine (conj Hm (conj Hb (conj Hf _))). intros t S'' H.
  exact (keep_opt_init_star r cp m0 b (Internal f) vargs t S'' Hi Hs P Hm Hb Hf H).
Qed.

(** * The entry point: a [main] with parameters has no [initial_state] *)

(** CompCert's [initial_state] (cfrontend/Clight.v) calls the function at
    [prog_main] with no arguments and asks its type to be
    [Tfunction nil type_int32s cc_default]. *)
Lemma initial_state_main_type p S : initial_state p S ->
  exists fd, (prog_defmap p) ! (Ctypes.prog_main p) = Some (Gfun fd) /\
    type_of_fundef fd = Tfunction nil type_int32s cc_default.
Proof.
  intros I0. destruct I0 as [b f m0 ge0 _ Hb Hf Ht]. exists f. split; [|exact Ht].
  apply (proj2 (Genv.find_def_symbol p (Ctypes.prog_main p) (Gfun f))). exists b.
  exact (conj Hb (proj1 (Genv.find_funct_ptr_iff _ b f) Hf)).
Qed.

(** Every Clight program whose definition at [prog_main] is an internal
    function with a parameter has no [initial_state]: the condition of
    [initial_state] that fails is [type_of_fundef f = Tfunction nil
    type_int32s cc_default], whose parameter list is empty. *)
Theorem no_initial_state_of_params p f :
  (prog_defmap p) ! (Ctypes.prog_main p) = Some (Gfun (Internal f)) ->
  fn_params f <> nil -> ~ exists S, initial_state p S.
Proof.
  intros D Np [S I0]. destruct (initial_state_main_type p S I0) as (fd & D' & Ht).
  rewrite D in D'. injection D' as E. subst fd.
  cbn [type_of_fundef] in Ht. unfold type_of_function in Ht. injection Ht as Hp _ _.
  apply Np. unfold type_of_params in Hp. destruct (fn_params f) as [|a l]; [reflexivity|].
  cbn [map] in Hp. discriminate Hp.
Qed.

(** The entry of LeanCodegen's C ([mainDefinition], EmitC/Main.lean, the
    C function [int main(int argc, char **argv)]; [MainOccurrence.parameterCount]
    in Program/Adapter.lean: two parameters): at every Clight program whose
    definition at [prog_main] is an internal function of type
    [int (int, targv)], for any [targv] (as [char **]) and calling
    convention, CompCert has no [initial_state]. *)
Corollary no_initial_state_of_argc_argv p f targv cc :
  (prog_defmap p) ! (Ctypes.prog_main p) = Some (Gfun (Internal f)) ->
  type_of_function f = Tfunction (type_int32s :: targv :: nil) type_int32s cc ->
  ~ exists S, initial_state p S.
Proof.
  intros D Ht. apply (no_initial_state_of_params p f D). intros E.
  unfold type_of_function, type_of_params in Ht. rewrite E in Ht. cbn [map] in Ht. discriminate Ht.
Qed.

(** * The identifications at [toneOf] (README.md, "G1 and G2")

    The export has, besides the step roots, the literal
    [BridgeEmitted.toneOfFunction] of lean/Emitted.lean (Lean's kernel
    proves [toneOfFunction_eq]: it is
    [EndToEnd.ToneOf.toneOfLowered.function]), the abbreviation
    [Laws.Clight1FunctionEntry] of the Lean execution theorems,
    [UInt8.toUInt32] and [EndToEnd.ToneOf.toneWord]. *)

Local Abbreviation LToneOfFundef :=
  (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal L.BridgeEmitted_toneOfFunction).
Local Abbreviation LEntry p r := (L.LeanCodegen_CompCert_V318_Concrete_Laws_Clight1FunctionEntry p r).
Local Abbreviation LValueInt := L.LeanCodegen_CompCert_V318_Concrete_Value_int.
Local Abbreviation LToneWord := L.LeanCodegen_EndToEnd_ToneOf_toneWord.

(** Every imported checked program whose input is [tone_of_input] (the
    import of [BridgeEmitted.toneOfInput], which Lean's kernel proves equal
    to [EndToEnd.ToneOf.checked.input]) is [tone_of]: the check fixes the
    composite environment, and the check itself is a proof. *)
Lemma tone_of_checked_unique p : LInput p = tone_of_input -> p = tone_of.
Proof.
  destruct p as [i c h]. cbn. intros ->.
  pose proof (lean_eq_eq _ _ h) as E. rewrite tone_of_build_eq in E. injection E as <-.
  reflexivity.
Qed.

(** [Laws.Clight1FunctionEntry], the function entry of the Lean execution
    theorems, is the entry [FunctionEntry1] at [allocator] of the bridge. *)
Lemma clight1_function_entry p r : LEntry p r = LFE1 p r.
Proof. reflexivity. Qed.

(** The definition at [tone_of_id] is the internal function
    [BridgeEmitted.toneOfFunction]. *)
Lemma tone_of_defmap_function cp : program_of_lean (LInput tone_of) = OK cp ->
  (prog_defmap cp) ! tone_of_id = Some (Gfun (fundef_of_lean LToneOfFundef)).
Proof. intros P. rewrite (tone_of_defmap cp P). reflexivity. Qed.

(** The function at the block of [tone_of_id] is the import of
    [.internal toneOfFunction], in CompCert's global environment through
    [fundef_of_lean] and in Lean's through [findFunctionPointer]. *)
Theorem tone_of_function_lean cp b :
  program_of_lean (LInput tone_of) = OK cp ->
  Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b ->
  Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LToneOfFundef) /\
  LFindFunction (LInput tone_of) (positive_to_lean b) = L.Option_some_inst1 _ LToneOfFundef.
Proof.
  intros P Hb.
  destruct (proj1 (Genv.find_def_symbol cp tone_of_id (Gfun (fundef_of_lean LToneOfFundef)))
    (tone_of_defmap_function cp P)) as (b' & Hb' & Hd).
  rewrite Hb in Hb'. injection Hb' as <-.
  assert (Hf : Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LToneOfFundef))
    by exact (proj2 (Genv.find_funct_ptr_iff _ b _) Hd).
  split; [exact Hf|].
  pose proof (findFunctionPointer_match _ _ b P) as Fp. rewrite Hf in Fp.
  destruct (LFindFunction (LInput tone_of) (positive_to_lean b)) as [|fdl]; [discriminate Fp|].
  injection Fp as Fd. rewrite (fundef_of_lean_injective fdl LToneOfFundef Fd). reflexivity.
Qed.

(** A Lean [Value.int u] is the image of the CompCert [Vint] of [u]. *)
Lemma val_int_lean u : val_to_lean (Vint (uint32_of_lean u)) = LValueInt u.
Proof. exact (f_equal LValueInt (uint32_to_of u)). Qed.

(** The Lean argument list [[.int u]] is the image of [[Vint]] of [u]. *)
Lemma tone_of_arguments_lean u :
  list_to_lean val_to_lean (Vint (uint32_of_lean u) :: nil) =
  L.List_cons_inst1 _ (LValueInt u) (L.List_nil_inst1 _).
Proof. cbn [list_to_lean]. rewrite val_int_lean. reflexivity. Qed.

(** S7 at [tone_of] in the shape of the Lean execution theorems: the Lean
    state is [.calling (.internal toneOfFunction) [.int u] .stop s] with
    [s] Lean's [Global.initialMemory] of the input, the steps are those of
    [Steps (clightModel tone_of r) (Clight1FunctionEntry tone_of r)], and
    a Lean run that returns [.int w] to [stop] is matched by the CompCert
    call of [toneOf] from [Kstop] in the memory of [Genv.init_mem cp] with
    the arguments [[Vint]] of [u], returning [Vint] of [w] to [Kstop] with
    the empty trace in a related memory.  The memory, the block and the
    function are discharged; the Lean run is the premise. *)
Theorem tone_of_call_returns r cp :
  program_of_lean (LInput tone_of) = OK cp ->
  exists m0 b s,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LToneOfFundef) /\
    LFindFunction (LInput tone_of) (positive_to_lean b) = L.Option_some_inst1 _ LToneOfFundef /\
    LInitialMemory (LInput tone_of) = L.Option_some_inst1 _ s /\
    forall u w Es s',
      Box (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM tone_of r) (LEntry tone_of r)
        (LCalling tone_of r LToneOfFundef (L.List_cons_inst1 _ (LValueInt u) (L.List_nil_inst1 _))
          (LStop tone_of r) s) Es
        (LReturning tone_of r (LValueInt w) (LStop tone_of r) s')) ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces tone_of r n) /\
        exists m', Smallstep.star step1 (Clight.globalenv cp)
          (Callstate (fundef_of_lean LToneOfFundef) (Vint (uint32_of_lean u) :: nil) Kstop m0) E0
          (Returnstate (Vint (uint32_of_lean w)) Kstop m') /\ mem_match s' m')).
Proof.
  intros P. destruct (tone_of_init_mem cp P) as [m0 Hm]. destruct (tone_of_block cp P) as (b & f & Hb & Hf).
  destruct (tone_of_function_lean cp b P Hb) as [Hf' Ef'].
  destruct (init_mem_lean _ _ _ P Hm) as (s & Es0 & _).
  exists m0, b, s. refine (conj Hm (conj Hb (conj Hf' (conj Ef' (conj Es0 _))))).
  intros u w Es s' H.
  destruct (tone_of_init_returns r cp m0 b (Internal f) (Vint (uint32_of_lean u) :: nil) P Hm Hb Hf)
    as (fdl & s1 & Ef & Ei & T).
  rewrite Ef' in Ef. injection Ef as Ef. subst fdl.
  rewrite Es0 in Ei. injection Ei as Ei. subst s1.
  rewrite Hf in Hf'. injection Hf' as Hif. subst f.
  refine (T Es (Vint (uint32_of_lean w)) s' _).
  rewrite tone_of_arguments_lean, val_int_lean. exact H.
Qed.

(** [tone_of_call_returns] at the arguments and the result of
    [EndToEnd.ToneOf.returns]: [u] is the import of [v.toUInt32] and [w]
    of [toneWord v], for every imported [v : UInt8]. *)
Corollary tone_of_returns_lean r cp :
  program_of_lean (LInput tone_of) = OK cp ->
  exists m0 b s,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LToneOfFundef) /\
    LInitialMemory (LInput tone_of) = L.Option_some_inst1 _ s /\
    forall v Es s',
      Box (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM tone_of r) (LEntry tone_of r)
        (LCalling tone_of r LToneOfFundef
          (L.List_cons_inst1 _ (LValueInt (L.UInt8_toUInt32 v)) (L.List_nil_inst1 _)) (LStop tone_of r) s) Es
        (LReturning tone_of r (LValueInt (LToneWord v)) (LStop tone_of r) s')) ->
      Box (StrictProp.Squash ((exists n, Es = empty_traces tone_of r n) /\
        exists m', Smallstep.star step1 (Clight.globalenv cp)
          (Callstate (fundef_of_lean LToneOfFundef) (Vint (uint32_of_lean (L.UInt8_toUInt32 v)) :: nil) Kstop m0) E0
          (Returnstate (Vint (uint32_of_lean (LToneWord v))) Kstop m') /\ mem_match s' m')).
Proof.
  intros P. destruct (tone_of_call_returns r cp P) as (m0 & b & s & A & B & C & _ & E & T).
  exists m0, b, s. refine (conj A (conj B (conj C (conj E _)))).
  intros v. exact (T _ _).
Qed.

Print Assumptions Bridge.Initial.init_mem_lean.
Print Assumptions Bridge.Initial.callstate_init_match.
Print Assumptions Bridge.Initial.initial_state_match.
Print Assumptions Bridge.Initial.keep_opt_init_star.
Print Assumptions Bridge.Initial.callstate_init_lean_of_calls.
Print Assumptions Bridge.Initial.returning_stop_match.
Print Assumptions Bridge.Initial.tone_of_init_lean.
Print Assumptions Bridge.Initial.tone_of_init_returns.
Print Assumptions Bridge.Initial.keep_opt_init_lean.
Print Assumptions Bridge.Initial.state_allowed_star.
Print Assumptions Bridge.Initial.callstate_init_calls.
Print Assumptions Bridge.Initial.tone_of_init_calls.
Print Assumptions Bridge.Initial.keep_opt_init_calls.
Print Assumptions Bridge.Initial.tone_of_no_initial_state.
Print Assumptions Bridge.Initial.tone_of_block.
Print Assumptions Bridge.Initial.keep_opt_no_initial_state.
Print Assumptions Bridge.Initial.keep_opt_block.
Print Assumptions Bridge.Initial.tone_of_init_mem.
Print Assumptions Bridge.Initial.keep_opt_init_mem.
Print Assumptions Bridge.Initial.tone_of_init_mem_lean.
Print Assumptions Bridge.Initial.tone_of_init_mem_returns.
Print Assumptions Bridge.Initial.keep_opt_init_mem_lean.
Print Assumptions Bridge.Initial.keep_opt_init_mem_star.
Print Assumptions Bridge.Initial.initial_state_main_type.
Print Assumptions Bridge.Initial.no_initial_state_of_params.
Print Assumptions Bridge.Initial.no_initial_state_of_argc_argv.
Print Assumptions Bridge.Initial.tone_of_checked_unique.
Print Assumptions Bridge.Initial.clight1_function_entry.
Print Assumptions Bridge.Initial.tone_of_defmap_function.
Print Assumptions Bridge.Initial.tone_of_function_lean.
Print Assumptions Bridge.Initial.val_int_lean.
Print Assumptions Bridge.Initial.tone_of_arguments_lean.
Print Assumptions Bridge.Initial.tone_of_call_returns.
Print Assumptions Bridge.Initial.tone_of_returns_lean.
