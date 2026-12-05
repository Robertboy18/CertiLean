(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The entry theorem at a runtime that calls runtime functions

    [entry_runs_terminates] (ShortPath.v) holds at every runtime family.
    This file states it at runtimes whose external steps are the outcomes
    of CompCert contracts.

    - [contract_runtime T se]: the Lean runtime interface of a table [T]
      of CompCert contracts (one per name and signature, in the symbol
      environment [se]), with traces [unit].  A call of the external
      function [ef] from the Lean memory [s] to [s'] with result [v] is a
      step of it when, from every CompCert memory related to [s] and every
      CompCert argument list whose image is the Lean one, [T] has an
      outcome at [ef] with the empty trace whose result has [v] as image,
      to a memory related to [s'] (on a Lean memory with no related
      CompCert memory the condition is empty).  Every table and symbol
      environment.
    - [table_allows T ef]: CompCert's [external_functions_sem] allows
      ([allows], HelperBodies.v) every outcome of [T] at the name and
      signature of [ef], if [ef] is an [EF_external] ([True] otherwise:
      [table_at] gives no outcome there).
    - [step1_lean_matched_table]: [step1_lean_matched] at the [Callstate]
      of every external function [ef] at [contract_runtime T
      (Clight.globalenv cp)], from [table_allows T ef]: the analogue of
      [step1_lean_matched_no_runtime] (External.v).  Every program, table
      and external function.
    - [main_runs_behaves_at]: for every input [i],
      identifier [x], zero-parameter function [main], word [w], external
      check [R] and table [T], whose input has CompCert's composite
      environment, from [table_allows T] at the external functions that
      [R] admits, [bridge_check _ R] at every translation [cq] of [i] with
      [main] appended and the imported statement [MainRunsAt i x main w
      (contract_runtime T (Clight.globalenv cq))], the Asm conclusion with
      the word [w].  One application of [main_runs_terminates]; the field
      entry of an object-returning function is it at its own [main].
    - [main_runs_behaves_records]: [main_runs_behaves_at] at
      [record_table inits init_run mark_run io_error
      external_functions_sem], from the three records.
    - [entry_runs_behaves_at]: for every entry [e], external check [R]
      and table [T], whose input has CompCert's composite environment,
      from [table_allows T] at the external functions that [R] admits
      (the externals a run of a program that passes [bridge_check _ R]
      can call, not the whole table), [bridge_check _ R] at every
      translation [cq] of the entry program and the imported statement
      [Entry.RunsAt e (contract_runtime T (Clight.globalenv cq))]
      (compose/GeneralEntryStatement.lean; Lean's kernel proves it from
      [Entry.PremisesAt] by [Entry.runs_at], from
      [EndToEnd.entryProgram_runs_atCalls]), [entry_behaves e].
      [main_runs_behaves_at] at the C0 wrapper of [e].
    - [entry_runs_behaves_records]: [entry_behaves e] at the runtime of
      [record_table inits init_run mark_run io_error
      external_functions_sem] (HelperAlloc.v: every field of the three
      contract records [LeanRuntimeContracts], [ModuleInitializerContracts
      inits] and [LeanRuntimeHelperContracts init_run mark_run io_error],
      among them [lean_alloc_ctor]), from the three records at
      [external_functions_sem] ([record_table_allows]).  Every entry, check,
      list of initializers and helper relations.  [main_runs_behaves_records]
      at the C0 wrapper of [e].

    What a run may call: [contract_runtime T] constrains a call only from a
    Lean memory that matches a CompCert memory ([mem_match]) and at an
    argument list that is [list_to_lean val_to_lean] of a CompCert list
    (every Lean list is one: [val_to_lean] is a bijection, rocq/Value.v).
    From a Lean memory that no CompCert memory matches, every call is a
    step: the premise is vacuous.  The composition is sound because the
    simulation carries [mem_match] ([step1_lean_matched_table]): along a
    run that starts from matched memories, the Lean memory of each call
    matches the CompCert memory of the call, where the step of
    [contract_runtime T] is an outcome of [T] at the external function's
    name and signature.  [record_table] has a step at [lean_alloc_ctor],
    the oracle's [answer_alloc_init ctor_spec], the outcome that
    [contract_alloc_ctor] grants, and only within the bounds that lean.h
    asserts:
    - [record_table_alloc_ctor_bounds]: an outcome of [record_table] at
      [lean_alloc_ctor] on [Vint tag :: Vint no :: Vint ss :: nil] has
      [tag <= 243], [no < 256] and [ss < 1024].  Every initializer list,
      helper relation, semantics, signature and memory.
    - [contract_alloc_ctor_bounds]: the same at the Lean runtime interface
      [contract_runtime (record_table ...) se], from every Lean memory
      that matches a CompCert memory.  Lean's generated runtime bounds the
      arguments the same way: its allocation step
      ([ConstructorRuntimeLayer.Call.allocation],
      LeanCodegen/Simulation/Concrete/Layers.lean:81-90) exists only at a
      tag of at most 243 ([tagFit]), fewer than 256 object fields
      ([objectFieldsFit]) and a scalar size below 1024 ([scalarBytesFit]),
      and has no outcome at other arguments.  So this upper bound excludes
      no outcome of the generated runtime.

    Lower bounds at the three externals that [WrapOf.wrapOf] calls (the
    steps that [contract_runtime (record_table ...) se] has, the
    Rocq side of [GeneratedRuntime.IncludesOn] there, with the upper bound
    [contract_alloc_ctor_bounds]):
    - [store_list_writable], [answer_alloc_ctor_some]: CompCert's
      [answer_alloc_init ctor_spec] has an outcome, the pointer to the
      next block, from every memory, within lean.h's bounds.
    - [contract_alloc_ctor_includes]: a step of [lean_alloc_ctor] within
      lean.h's bounds, from every Lean memory [s] to every [s'] that
      matches the CompCert outcome from every memory that matches [s].
    - [contract_box_uint32_includes]: a step of [lean_box_uint32] at every
      argument, memory unchanged, result [2 n + 1].
    - [contract_ctor_set_includes]: a step of [lean_ctor_set] at every
      object in a non-volatile block, index and value, to the memory of
      Lean's [assignLocation] at the field offset.
    Every initializer list, helper relation, semantics and symbol
    environment.  [contract_assign_includes] is the step that
    the last one instantiates: a step of [contract_runtime T se] at every
    Lean assignment of a non-[By_copy] type whose CompCert assignment
    ([Bridge.Access.assign_value]) is an outcome of [T], every table.

    The store setters of lean.h: [lean_setters], the nine
    externals whose lean.h body is one store into the object
    ([lean_ctor_set_float], [_float32], [_uint8], [_uint16], [_uint32],
    [_uint64] at offset [8 + i], [lean_ctor_set_usize] at the field
    offset, [lean_ctor_set_tag] into the tag byte of the header and
    [lean_closure_set] at [24 + 8 i]), one record [setter] each;
    [runtime_table], [record_table] with the setters' outcomes (the
    Clight assignment of each body, asserts off).
    - [runtime_table_allows] (no [SetterContracts] premise): every
      outcome of [runtime_table] is a setter's Clight assignment at its
      name and signature or, at a name that is no setter's, an outcome of
      [sem], from the three records and no setter name in [inits]
      ([setter_not_init]: every list of initializer names), every [sem].
    - [contract_setter_includes]: a step of [contract_runtime
      (runtime_table ...) se] at every setter of [lean_setters], at every
      object in a non-volatile block, index and value, to the memory of
      Lean's [assignLocation] at the setter's type, offset and bitfield.
    - [setter_table_meets], [setters_ok_table]: every outcome
      of [setter_table] at a setter is one of its body after SimplLocals
      ([Internalize.body_meets] under [function_entry2]), at every
      function that runs through the body and so at every program that
      passes [HelperSetters.setters_ok].
    Every setter, initializer list, helper relation, semantics and symbol
    environment.

    The rules and the assembly theorem at [WrapOf.wrapOf]:
    - [contract_box_rule], [contract_alloc_rule], [contract_set_rule]:
      [BridgeWrapOf.BoxRule], [AllocRule] and [SetRule] (the generated
      runtime's rules at the three externals, written out over literal
      externals in compose/WrapOfEntryStatement.lean) at
      [contract_runtime (record_table ...) se], from the three lower
      bounds (their argument inversion is [contract_runtime_step]); premise [P] of [contract_alloc_ctor_includes] from
      [AllocCtorMatch.alloc_ctor_fields_match]
      (audit/compcert/AllocCtorMatch.v); the setter rule where no block of
      [se] is volatile.  Every initializer list, helper relation, semantics
      and symbol environment.
    - [program_of_lean_not_volatile]: no block of the global environment of
      a converted program is volatile when its converted definitions pass
      [globdef_not_volatile].  Every program.
    - [wrapof_field_behaves]: under CompCert's simulation and determinacy
      as premises (an Asm program [tp] that [lean_forward_simulation]
      relates to the translation of [WrapOf.wrapOf]'s field entry, with
      [determinate (Asm.semantics tp)]), the three record premises and the
      imported Lean statement [BridgeWrapOf.FieldRunsOfRules], [tp]
      behaves as [Terminates E0 x] and has no other behavior.  Lean proves
      the statement as [BridgeWrapOf.fieldRunsOfRules]; the proof is not
      imported, and compose/run.sh binds the imported statement to it
      (audit/bridge/scripts/bind_statement.py: the theorem's type is
      [FieldRunsOfRules], whose closure is, declaration for declaration,
      the one that Rocq imports).  One program, every word; the externals
      [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set].
    Still open: the inclusion at every program that certify certifies
    ([GeneratedRuntime.IncludesOn (CalledExternals ...)]: the rules of every
    external of the generated runtime and their Rocq lower bounds; the
    rules of the setters are not imported, and the eight reference-count
    externals, the four allocating boxes, [lean_is_scalar] and
    [lean_alloc_closure] have no contract record here: only the
    single-threaded branches of the reference counts are plain stores (the
    others call the runtime's [lean_inc_ref_huge_n], [lean_dec_ref_cold]
    and [lean_free_object] or use C11 atomics), the boxes and the closure
    allocation need a match of Lean's allocation memory, and
    [lean_is_scalar]'s pointer test needs the adapted header), and a
    Rocq check of the Lean proof of [FieldRunsOfRules].  That proof goes
    through the certificate [WrapOf.checked] and the run fact
    [WrapOf.wrapOfEntry_runs], and both reach [String.toList], Lean core's
    UTF-8 decoding and [LP64ClightContext.context] on their own (through
    [EndToEnd.Config.lp64] and [LP64ClightContext.sourceIdentifier]), so no
    restatement of the bridge statement avoids them
    (audit/bridge/scripts/Closure.lean). *)

From Stdlib Require Import String.
From Stdlib Require StrictProp.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Clight Globalenvs Events.
From compcert Require Smallstep Behaviors Asm SimplLocals.
From LeanImport Require Lean.
Require Bridge.ImportStep Bridge.Call Bridge.AllocCtorMatch.
Require Import Bridge.Types Bridge.Stmt Bridge.Function Bridge.Value Bridge.Program Bridge.EvalExpr Bridge.Memory Bridge.Statement
  Bridge.Layout Bridge.External Bridge.BridgeCheck Bridge.ShortPath.
Require Bridge.KeepOpt Bridge.Internalize Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers Bridge.HelperBodies
  Bridge.HelperAlloc.
Require Import Bridge.HelperSetters.

Module L := Bridge.ImportStep.

Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation LExternalFunction := L.LeanCodegen_CompCert_V318_Clight_ExternalFunction.
Local Abbreviation LEInput := L.BridgeGeneralEntry_Entry_input.
Local Abbreviation LZero := L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram.

(** A table of contracts: at each name and signature, in each symbol
    environment, the outcomes that the contract grants. *)
Definition contract_table := string -> signature -> Senv.t -> Bridge.Internalize.contract.

(** The table at a Lean external function, with the empty trace: at
    [external name sg] the outcomes of [T name sg se]; none at another
    external function. *)
Definition table_at (T : contract_table) (se : Senv.t) (ef : LExternalFunction)
    (vargs : list val) (m : mem) (vres : val) (m' : mem) : Prop :=
  match ef_of_lean ef with
  | EF_external name sg => T name sg se vargs m E0 vres m'
  | _ => False
  end.

(** The Lean runtime interface of [T] in [se], with traces [unit]. *)
Definition contract_runtime (T : contract_table) (se : Senv.t) : LRuntime :=
  L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_mk unit tt (fun ef args s _ v s' =>
    StrictProp.Squash (forall m vargs, mem_match s m -> args = list_to_lean val_to_lean vargs ->
      exists vres m', table_at T se ef vargs m vres m' /\ v = val_to_lean vres /\ mem_match s' m')).

(** CompCert's semantics of the external functions allows every outcome
    of [T] at the name and signature of [ef]; [True] at an [ef] that is
    not an [EF_external], where [table_at] has no outcome. *)
Definition table_allows (T : contract_table) (ef : external_function) : Prop :=
  match ef with
  | EF_external name sg => Bridge.HelperBodies.allows external_functions_sem name sg (T name sg)
  | _ => True
  end.

(** [step1_lean_matched] at the [Callstate] of every external function
    [ef] at [contract_runtime T (Clight.globalenv cp)], when CompCert's
    semantics of the external functions allows every outcome of [T] at
    [ef] ([table_allows T ef]). *)
Theorem step1_lean_matched_table p cp T ef tys ty cc vargs k m :
  table_allows T ef ->
  step1_lean_matched p (contract_runtime T (Clight.globalenv cp)) cp (Callstate (External ef tys ty cc) vargs k m).
Proof.
  intros A L E L' M B. pose proof M as M0.
  destruct L as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
  pose proof (proj1 M) as Ef.
  destruct fdl as [fi | efl tysl tyl ccl]; cbn [fundef_of_lean] in Ef; [discriminate Ef|].
  injection Ef as Ee _ _ _. subst ef.
  refine (step1_lean_matched_external p _ cp efl tys ty cc vargs k m _ _ E L' M0 B).
  intros vargs' s0 m0 E' v s' Mm [X].
  destruct (box_squash _ (box _ X) m0 vargs' Mm eq_refl) as (vres & m' & Tb & -> & M').
  exists E0, vres, m'. split; [| split; [reflexivity | split; [split; [destruct E'; reflexivity | reflexivity] | exact M']]].
  unfold table_at in Tb. unfold table_allows in A. destruct (ef_of_lean efl); try contradiction.
  exact (A _ _ _ _ _ _ Tb).
Qed.

(** THE ASSEMBLY BEHAVIOUR AT EVERY ZERO-PARAMETER MAIN AND TABLE, at
    every imported input [i], identifier [x], function [main], word [w],
    external check [R] and table [T] (all instances, not one example)
    whose input has CompCert's composite environment, at a run that may
    call the externals where [T] has outcomes: from [table_allows T] at
    each external function that [R] admits, [bridge_check _ R] at every
    translation [cq] of the program [LZero i x main] ([i] with [main]
    appended as its [main]) and the imported statement [MainRunsAt i x
    main w (contract_runtime T (Clight.globalenv cq))]
    (compose/GeneralEntryStatement.lean), that program translates to a
    [cq], and at every Asm program [tp] with the project's simulation
    record [lean_forward_simulation (Clight.semantics1 cq) (Asm.semantics
    tp)] and [determinate (Asm.semantics tp)], [Terminates E0
    (uint32_of_lean w)] is a behaviour of [Asm.semantics tp] and its only
    behaviour.  [main_runs_terminates] (ShortPath.v) at the runtime family
    [fun cq => contract_runtime T (Clight.globalenv cq)], then
    [asm_behaves_of_terminates].  [entry_runs_behaves_at] is it at the C0
    wrapper of an entry; an entry that reads a field of the object its
    call returns (WrapOf.wrapOfEntry_runs, LeanCodegen/EndToEnd/WrapOf/
    IncludesFor.lean) is it at its own [main]. *)
Theorem main_runs_behaves_at i x main w R T
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) :
  (forall ef tys ty cc, R ef tys ty cc = true -> table_allows T ef) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   Box (L.BridgeGeneralEntry_MainRunsAt i x main w (contract_runtime T (Clight.globalenv cq)))) ->
  exists cq, program_of_lean (LZero i x main) = OK cq /\
  forall tp,
  Bridge.BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cq) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh ->
     beh = Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros A B H.
  destruct (main_runs_terminates i x main w R (fun cq => contract_runtime T (Clight.globalenv cq)) C B
    (fun cq _ ef tys ty cc vargs k m Rt => step1_lean_matched_table _ cq T ef tys ty cc vargs k m (A ef tys ty cc Rt)) H)
    as (cq & P & Tm).
  exists cq. split; [exact P|]. intros tp. exact (asm_behaves_of_terminates cq tp _ Tm).
Qed.

(** [main_runs_behaves_at] at the table [record_table inits init_run
    mark_run io_error external_functions_sem] (HelperAlloc.v), at every
    input, identifier, [main], word, check, list of module initializers
    and helper relations: from the three contract records at CompCert's
    [external_functions_sem] ([record_table_allows] gives [table_allows]
    at every external function), [bridge_check _ R] at every translation
    [cq] and the imported statement [MainRunsAt i x main w
    (contract_runtime (record_table ...) (Clight.globalenv cq))].  At
    [WrapOf.wrapOf]'s field entry the Lean premise holds at this runtime
    by the three rules ([wrapof_field_behaves] below). *)
Theorem main_runs_behaves_records i x main w R inits init_run mark_run io_error
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes i)) = OK ce) :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall cq, program_of_lean (LZero i x main) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (LZero i x main) = OK cq ->
   Box (L.BridgeGeneralEntry_MainRunsAt i x main w (contract_runtime
     (Bridge.HelperAlloc.record_table inits init_run mark_run io_error external_functions_sem)
     (Clight.globalenv cq)))) ->
  exists cq, program_of_lean (LZero i x main) = OK cq /\
  forall tp,
  Bridge.BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cq) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean w)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh ->
     beh = Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean w)).
Proof.
  intros Rc Mi Rh.
  apply (main_runs_behaves_at i x main w R _ C). intros [] _ _ _ _; cbn [table_allows]; try exact I.
  exact (Bridge.HelperAlloc.record_table_allows _ _ _ _ _ Rc Mi Rh _ _).
Qed.

(** [entry_behaves e] at every entry [e], external check [R] and table
    [T] (all instances, not one example) whose input has CompCert's
    composite environment, at a run that may call the externals where [T]
    has outcomes: from [table_allows T] at each external function that [R]
    admits, [bridge_check _ R] at every translation [cq] of the entry
    program, and the imported statement [Entry.RunsAt e (contract_runtime
    T (Clight.globalenv cq))] there.  [main_runs_behaves_at] at the
    input, entry identifier, C0 wrapper [entry_function e] and word of [e]
    ([Entry.RunsAt e] is [MainRunsAt] there). *)
Corollary entry_runs_behaves_at e R T
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes (LEInput e))) = OK ce) :
  (forall ef tys ty cc, R ef tys ty cc = true -> table_allows T ef) ->
  (forall cq, program_of_lean (L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq ->
   Box (L.BridgeGeneralEntry_Entry_RunsAt e (contract_runtime T (Clight.globalenv cq)))) ->
  entry_behaves e.
Proof.
  exact (main_runs_behaves_at (LEInput e) (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)
    (L.BridgeGeneralEntry_Entry_word e) R T C).
Qed.

(** [entry_behaves e] at every entry [e], external check [R], list of
    module initializers [inits] and helper relations [init_run],
    [mark_run] and [io_error], at a run that may call every external
    function of the three contract records: from the records
    [LeanRuntimeContracts], [ModuleInitializerContracts inits] and
    [LeanRuntimeHelperContracts init_run mark_run io_error] at CompCert's
    [external_functions_sem], [bridge_check _ R] at every translation [cq]
    of the entry program, and the imported statement [Entry.RunsAt e
    (contract_runtime T (Clight.globalenv cq))] at the table [T :=
    record_table inits init_run mark_run io_error external_functions_sem]
    (HelperBodies.v: the outcomes of the oracle [contract_answer] at the
    externals of the first two records, among them [lean_alloc_ctor],
    [lean_ctor_set], [lean_box_uint32] and [lean_dec_ref], and the helper
    relations of the third).  [main_runs_behaves_records] at the input,
    entry identifier, C0 wrapper [entry_function e] and word of [e]. *)
Corollary entry_runs_behaves_records e R inits init_run mark_run io_error
  (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes (LEInput e))) = OK ce) :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  (forall cq, program_of_lean (L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq -> bridge_check cq R = true) ->
  (forall cq, program_of_lean (L.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram (LEInput e)
     (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)) = OK cq ->
   Box (L.BridgeGeneralEntry_Entry_RunsAt e (contract_runtime
     (Bridge.HelperAlloc.record_table inits init_run mark_run io_error external_functions_sem)
     (Clight.globalenv cq)))) ->
  entry_behaves e.
Proof.
  exact (main_runs_behaves_records (LEInput e) (L.BridgeGeneralEntry_Entry_entry e) (entry_function e)
    (L.BridgeGeneralEntry_Entry_word e) R inits init_run mark_run io_error C).
Qed.

(** * The bounds of [lean_alloc_ctor] at the contract runtime of the records *)

(** THE BOUNDS OF [lean_alloc_ctor] IN THE RECORDED CONTRACTS, at every
    initializer list, helper relation, external semantics, signature,
    symbol environment and memory: an outcome of [record_table]
    (HelperAlloc.v) at [lean_alloc_ctor] on [Vint tag :: Vint no :: Vint
    ss :: nil] has the bounds that lean.h asserts ([tag <= 243], [no <
    256], [ss < 1024], LeanHeaderConstants.v).  The oracle answers only
    within them ([ctor_spec], LeanRuntimeContracts.v) and the helper table
    has no entry at the name. *)
Lemma record_table_alloc_ctor_bounds inits init_run mark_run io_error sem sg se tag no ss m t v m' :
  Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem "lean_alloc_ctor"%string sg se
    (Vint tag :: Vint no :: Vint ss :: nil) m t v m' ->
  Int.unsigned tag <= Bridge.LeanHeaderConstants.lean_max_ctor_tag /\
  Int.unsigned no < Bridge.LeanHeaderConstants.lean_max_ctor_fields /\
  Int.unsigned ss < Bridge.LeanHeaderConstants.lean_max_ctor_scalars_size.
Proof.
  intros [A|A].
  - unfold Bridge.HelperAlloc.answer_out, Bridge.LeanRuntimeContracts.contract_answer,
      Bridge.LeanRuntimeContracts.uint_answer in A.
    cbn - [Bridge.LeanRuntimeContracts.answer_alloc_init Bridge.LeanRuntimeContracts.ctor_spec] in A.
    destruct (signature_eq sg Bridge.LeanRuntimeContracts.sig_alloc_ctor); [|discriminate].
    unfold Bridge.LeanRuntimeContracts.answer_alloc_init, Bridge.LeanRuntimeContracts.ctor_spec in A.
    destruct (Z.leb (Int.unsigned tag) Bridge.LeanHeaderConstants.lean_max_ctor_tag) eqn:T; [|discriminate].
    destruct (Z.ltb (Int.unsigned no) Bridge.LeanHeaderConstants.lean_max_ctor_fields) eqn:N; [|discriminate].
    destruct (Z.ltb (Int.unsigned ss) Bridge.LeanHeaderConstants.lean_max_ctor_scalars_size) eqn:S;
      [|discriminate].
    apply Z.leb_le in T. apply Z.ltb_lt in N. apply Z.ltb_lt in S. auto.
  - unfold Bridge.HelperAlloc.helper_record_table, Bridge.HelperAlloc.table_entry in A. cbn in A. destruct A.
Qed.

(** [record_table_alloc_ctor_bounds] at the Lean runtime interface
    [contract_runtime (record_table ...) se], at every external function
    [ef] that translates to [lean_alloc_ctor] and every Lean memory [s]
    that matches a CompCert memory: a call on the arguments [tag], [no]
    and [ss] has lean.h's bounds.  Lean's rule of the generated runtime
    ([ConstructorRuntimeLayer.Call.allocation],
    LeanCodegen/Simulation/Concrete/Layers.lean:81) has the same bounds
    ([tagFit], [objectFieldsFit] and [scalarBytesFit], :88-90), so this
    upper bound excludes no outcome of the generated runtime;
    [contract_alloc_ctor_includes] is the lower bound at the same
    bounds. *)
Corollary contract_alloc_ctor_bounds inits init_run mark_run io_error sem se ef sg tag no ss s m tr v s' :
  ef_of_lean ef = EF_external "lean_alloc_ctor"%string sg ->
  mem_match s m ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se) ef
    (list_to_lean val_to_lean (Vint tag :: Vint no :: Vint ss :: nil)) s tr v s') ->
  Int.unsigned tag <= Bridge.LeanHeaderConstants.lean_max_ctor_tag /\
  Int.unsigned no < Bridge.LeanHeaderConstants.lean_max_ctor_fields /\
  Int.unsigned ss < Bridge.LeanHeaderConstants.lean_max_ctor_scalars_size.
Proof.
  intros E M [X].
  destruct (box_squash _ (box _ X) m _ M eq_refl) as (vres & m' & Tb & _ & _).
  unfold table_at in Tb. rewrite E in Tb.
  exact (record_table_alloc_ctor_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tb).
Qed.


(** * The contract runtime of the records at the three externals of [WrapOf.wrapOf]

    The lemmas below give outcomes of [contract_runtime (record_table ...)
    se] (lower bounds: the runtime has at least these steps).  With
    [contract_alloc_ctor_bounds] above (an upper bound: no step outside
    lean.h's bounds) they are the Rocq side of
    [GeneratedRuntime.IncludesOn] at the generated runtime's rules for
    [lean_box_uint32], [lean_ctor_set] and the bounded [lean_alloc_ctor].
    Neither direction says anything about CompCert's
    [external_functions_sem] beyond [table_allows]: the records grant the
    table's outcomes and do not rule out others. *)

(** Stores into a block at offsets in a writable range, each aligned for
    its chunk, succeed.  Every memory, block, range and store list. *)
Lemma store_list_writable b lo hi : forall l m,
  Mem.range_perm m b lo hi Cur Writable ->
  (forall c o v, In (c, o, v) l -> lo <= o /\ o + size_chunk c <= hi /\ (align_chunk c | o)) ->
  exists m', Bridge.LeanRuntimeContracts.store_list m b l = Some m'.
Proof.
  induction l as [|[[c o] v] l IH]; intros m P H; [exists m; reflexivity|].
  destruct (H c o v (or_introl eq_refl)) as (Lo & Hi & Al).
  destruct (Mem.valid_access_store m c b o v) as [m1 ST].
  { split; [intros z Z; apply P; lia | exact Al]. }
  cbn [Bridge.LeanRuntimeContracts.store_list]. rewrite ST. apply IH.
  - intros z Z. exact (Mem.perm_store_1 _ _ _ _ _ _ ST _ _ _ _ (P z Z)).
  - intros c' o' v' I. exact (H c' o' v' (or_intror I)).
Qed.

(** THE ORACLE ANSWERS [lean_alloc_ctor] WITHIN lean.h's BOUNDS, at every
    tag, field count and scalar size that [ctor_spec] accepts and every
    memory: [answer_alloc_init ctor_spec] has an outcome, the pointer to
    offset 0 of the fresh block [Mem.nextblock m].  A lower bound on the
    contract's outcomes. *)
Lemma answer_alloc_ctor_some tag no ss m :
  Int.unsigned tag <= Bridge.LeanHeaderConstants.lean_max_ctor_tag ->
  Int.unsigned no < Bridge.LeanHeaderConstants.lean_max_ctor_fields ->
  Int.unsigned ss < Bridge.LeanHeaderConstants.lean_max_ctor_scalars_size ->
  exists m2, Bridge.LeanRuntimeContracts.answer_alloc_init Bridge.LeanRuntimeContracts.ctor_spec
    (Vint tag :: Vint no :: Vint ss :: nil) m = Some (E0, Vptr (Mem.nextblock m) Ptrofs.zero, m2).
Proof.
  intros T N S.
  unfold Bridge.LeanRuntimeContracts.answer_alloc_init, Bridge.LeanRuntimeContracts.ctor_spec.
  rewrite (proj2 (Z.leb_le _ _) T), (proj2 (Z.ltb_lt _ _) N), (proj2 (Z.ltb_lt _ _) S). cbn [andb].
  unfold Bridge.LeanHeaderConstants.lean_max_ctor_fields, Bridge.LeanHeaderConstants.lean_max_ctor_scalars_size in *.
  set (sz0 := Bridge.LeanHeaderConstants.lean_ctor_object_size + 8 * Int.unsigned no + Int.unsigned ss).
  pose proof (Int.unsigned_range no) as Rn. pose proof (Int.unsigned_range ss) as Rs.
  assert (Hsz : 8 <= sz0 <= 3071)
    by (unfold sz0, Bridge.LeanHeaderConstants.lean_ctor_object_size; lia).
  assert (Ho : sz0 <= Bridge.LeanRuntimeContracts.object_size sz0 <= sz0 + 7
            /\ (8 | Bridge.LeanRuntimeContracts.object_size sz0)).
  { unfold Bridge.LeanRuntimeContracts.object_size, Bridge.LeanHeaderConstants.lean_object_size_delta.
    split; [split|].
    - apply align_le; lia.
    - unfold align. pose proof (Z.mul_div_le (sz0 + 8 - 1) 8 ltac:(lia)). lia.
    - apply align_divides; lia. }
  assert (Hmax : Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  rewrite Ptrofs.unsigned_repr by lia.
  destruct (Mem.alloc m (- size_chunk Mptr) (Bridge.LeanRuntimeContracts.object_size sz0)) as [m1 b] eqn:AL.
  pose proof (Mem.alloc_result _ _ _ _ _ AL); subst b.
  rewrite Bridge.LeanRuntimeContracts.store_list_x_eq.
  destruct (store_list_writable (Mem.nextblock m) (- size_chunk Mptr) (Bridge.LeanRuntimeContracts.object_size sz0)
    (Bridge.LeanRuntimeContracts.object_stores (Ptrofs.repr (Bridge.LeanRuntimeContracts.object_size sz0))
      (Bridge.LeanRuntimeContracts.padding_stores sz0 ++
       Bridge.LeanRuntimeContracts.header_stores (Bridge.LeanRuntimeContracts.object_size sz0)
         (Int.unsigned no) (Int.unsigned tag))) m1) as [m2 ST].
  - intros z Z. eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eauto | constructor].
  - intros c o v I.
    unfold Bridge.LeanRuntimeContracts.object_stores, Bridge.LeanRuntimeContracts.padding_stores,
      Bridge.LeanRuntimeContracts.header_stores, Bridge.LeanHeaderConstants.lean_object_m_rc_offset,
      Bridge.LeanHeaderConstants.lean_header_word_offset in I.
    assert (Sc : size_chunk Mptr = 8) by reflexivity. assert (Ac : align_chunk Mptr = 8) by reflexivity.
    destruct Ho as ((Ho1 & Ho2) & Hd).
    destruct (Z.ltb sz0 (Bridge.LeanRuntimeContracts.object_size sz0)) eqn:Pd; cbn [app In] in I;
      repeat destruct I as [I|I]; try contradiction; injection I as <- <- <-;
      rewrite ?Sc, ?Ac; cbn [size_chunk align_chunk]; repeat split; try lia;
      try solve [apply Z.divide_sub_r; [exact Hd | exists 1; reflexivity]];
      try (exists (-1); reflexivity); try (exists 0; reflexivity); try (exists 1; reflexivity).
  - exists m2. rewrite ST. reflexivity.
Qed.

(** A STEP OF [contract_runtime T se] AT ONE CompCert ARGUMENT LIST: the
    call of [ef] on [list_to_lean val_to_lean vargs] from the Lean memory
    [s] that returns [val_to_lean vres] in [s'] is a step of the runtime
    when, from every CompCert memory [m] that matches [s], [T] at [ef] has
    the outcome [vres] at some [m'] that matches [s'].  The argument
    inversion ([val_to_lean] is injective, rocq/Value.v) that the three
    lower bounds below share.  Every table, symbol environment, external
    function, argument list, result and pair of memories. *)
Lemma contract_runtime_step T se ef vargs vres s s' :
  (forall m, mem_match s m -> exists m', table_at T se ef vargs m vres m' /\ mem_match s' m') ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime T se) ef (list_to_lean val_to_lean vargs) s tt (val_to_lean vres) s').
Proof.
  intros H. apply box. cbn. apply StrictProp.squash. intros m vargs' M A.
  assert (vargs' = vargs) as ->.
  { rewrite <- (list_of_to val_to_lean val_of_lean val_of_to vargs'), <- A.
    exact (list_of_to val_to_lean val_of_lean val_of_to vargs). }
  destruct (H m M) as (m' & Tm & M').
  exists vres, m'. split; [exact Tm | split; [reflexivity | exact M']].
Qed.

(** [contract_runtime (record_table ...) se] HAS THE BOUNDED ALLOCATIONS:
    at every external function that translates to [lean_alloc_ctor] at
    [sig_alloc_ctor], every tag, field count and scalar size within lean.h's
    bounds and every Lean memory [s], a call to a Lean memory [s'] that
    matches the oracle's memory from every CompCert memory that matches [s]
    is a step of the runtime, with the pointer to offset 0 of [s]'s next
    block as result.  The lower bound that [GeneratedRuntime.IncludesOn]
    needs at the bounded rule.  At the two fields of the rule's transition
    [ConstructorAllocationMemory s s' tag objectFields usizeFields
    scalarBytes] (LeanCodegen/Runtime/Concrete/Alloc.lean:487), premise [P]
    is [AllocCtorMatch.alloc_ctor_fields_match]
    (audit/compcert/AllocCtorMatch.v), used by [contract_alloc_rule]
    below. *)
Theorem contract_alloc_ctor_includes inits init_run mark_run io_error sem se ef tag no ss s s' :
  ef_of_lean ef = EF_external "lean_alloc_ctor"%string Bridge.LeanRuntimeContracts.sig_alloc_ctor ->
  Int.unsigned tag <= Bridge.LeanHeaderConstants.lean_max_ctor_tag ->
  Int.unsigned no < Bridge.LeanHeaderConstants.lean_max_ctor_fields ->
  Int.unsigned ss < Bridge.LeanHeaderConstants.lean_max_ctor_scalars_size ->
  forall (P : forall m m2, mem_match s m ->
     Bridge.LeanRuntimeContracts.answer_alloc_init Bridge.LeanRuntimeContracts.ctor_spec
       (Vint tag :: Vint no :: Vint ss :: nil) m = Some (E0, Vptr (Mem.nextblock m) Ptrofs.zero, m2) ->
     mem_match s' m2),
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se) ef
    (list_to_lean val_to_lean (Vint tag :: Vint no :: Vint ss :: nil)) s tt
    (val_to_lean (Vptr (positive_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_nextBlock s))
      Ptrofs.zero)) s').
Proof.
  intros E T N S P. apply contract_runtime_step. intros m M.
  rewrite (proj1 M).
  destruct (answer_alloc_ctor_some tag no ss m T N S) as (m2 & Ans).
  exists m2. split; [| exact (P m m2 M Ans)].
  unfold table_at. rewrite E. left.
  unfold Bridge.HelperAlloc.answer_out, Bridge.LeanRuntimeContracts.contract_answer,
    Bridge.LeanRuntimeContracts.uint_answer.
  cbn - [Bridge.LeanRuntimeContracts.answer_alloc_init Bridge.LeanRuntimeContracts.ctor_spec].
  exact Ans.
Qed.

(** [contract_runtime (record_table ...) se] HAS EVERY [lean_box_uint32]
    CALL: at every external function that translates to [lean_box_uint32]
    at [sig_box_uint32], every [n] and every Lean memory [s], the call on
    [n] that returns [2n+1] as a [long] and leaves [s] unchanged is a step
    of the runtime.  The lower bound that [GeneratedRuntime.IncludesOn]
    needs at [ScalarBoxingRuntimeLayer.Call.uint32], for all arguments.
    Lean's result [.long (taggedWord n.toNat)]
    (LeanCodegen/Simulation/Concrete/Layers.lean:371) is this
    one by [contract_box_rule] below. *)
Theorem contract_box_uint32_includes inits init_run mark_run io_error sem se ef n s :
  ef_of_lean ef = EF_external "lean_box_uint32"%string Bridge.LeanRuntimeContracts.sig_box_uint32 ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se) ef
    (list_to_lean val_to_lean (Vint n :: nil)) s tt
    (val_to_lean (Vlong (Int64.repr (2 * Int.unsigned n + 1)))) s).
Proof.
  intros E. apply contract_runtime_step. intros m M.
  exists m. split; [| exact M].
  unfold table_at. rewrite E. left.
  unfold Bridge.HelperAlloc.answer_out, Bridge.LeanRuntimeContracts.contract_answer,
    Bridge.LeanRuntimeContracts.uint_answer.
  cbn - [Int64.repr Int.unsigned]. reflexivity.
Qed.

(** A STEP OF [contract_runtime T se] AT EVERY LEAN ASSIGNMENT THAT THE
    TABLE GRANTS: at every table, symbol environment, external function
    [ef], composite environment, C type [ty] not accessed by copy, block
    [b], offset [o], bit field [bf], value [x] and CompCert argument list
    [vargs], when [T] at [ef] has the outcome [Vundef] at every CompCert
    assignment [assign_value ty m b o bf x = Some m'], Lean's assignment
    [assignLocation] of [x] at [type_to_lean ty] from [s] to [s'] is a step
    of the runtime on [vargs] ([assign_match], rocq/Access.v, relates the
    two assignments).  The lower bound of every setter:
    [contract_ctor_set_includes] and [contract_setter_includes] are its
    instances. *)
Lemma contract_assign_includes T se ef comp ty b o bf x vargs s s' :
  access_mode ty <> By_copy ->
  (forall m m', Bridge.Access.assign_value ty m b o bf x = Some m' -> table_at T se ef vargs m Vundef m') ->
  L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
    (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf) (val_to_lean x) = L.Option_some_inst1 _ s' ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime T se) ef (list_to_lean val_to_lean vargs) s tt (val_to_lean Vundef) s').
Proof.
  intros NC H As. apply contract_runtime_step. intros m M.
  pose proof (Bridge.Access.assign_match comp s m ty b o bf x M NC) as O. rewrite As in O.
  destruct (Bridge.Access.assign_value ty m b o bf x) as [m'|] eqn:AV; cbn in O; [|contradiction].
  exists m'. split; [exact (H m m' AV) | exact O].
Qed.

(** [contract_runtime (record_table ...) se] HAS EVERY [lean_ctor_set]
    CALL THAT LEAN's ASSIGNMENT MAKES: at every external function that
    translates to [lean_ctor_set] at [sig_ctor_set], every block [b] that
    is not volatile in [se], field [i], value [x], type [ty] read by value
    at [Mptr] and Lean memory [s], the call on the pointer to offset 0 of
    [b], [i] and [x] to the memory [s'] of Lean's assignment of [x] at the
    field offset of [i] is a step of the runtime ([assign_match],
    rocq/Access.v).  For all arguments; the lower bound that
    [GeneratedRuntime.IncludesOn] needs at [ConstructorRuntimeLayer.Call.setter].
    Lean's rule assigns at [objectPointerType ids] and
    [constructorObjectFieldOffset index]
    (LeanCodegen/Simulation/Concrete/Layers.lean:107); [contract_set_rule]
    below matches them to [type_to_lean ty] and [field_offset i].
    [contract_assign_includes] at the oracle's store. *)
Theorem contract_ctor_set_includes inits init_run mark_run io_error sem se ef comp ty b i x s s' :
  ef_of_lean ef = EF_external "lean_ctor_set"%string Bridge.LeanRuntimeContracts.sig_ctor_set ->
  access_mode ty = By_value Mptr ->
  Senv.block_is_volatile se b = false ->
  L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
    (positive_to_lean b) (ofs_to_lean (Bridge.LeanRuntimeContracts.field_offset i)) (bitfield_to_lean Full)
    (val_to_lean x) = L.Option_some_inst1 _ s' ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se) ef
    (list_to_lean val_to_lean (Vptr b Ptrofs.zero :: Vint i :: x :: nil)) s tt (val_to_lean Vundef) s').
Proof.
  intros E Ty V As.
  apply (contract_assign_includes _ se ef comp ty b (Bridge.LeanRuntimeContracts.field_offset i) Full x _ s s');
    [rewrite Ty; discriminate | | exact As].
  intros m m' AV. unfold Bridge.Access.assign_value in AV. rewrite Ty in AV.
  unfold table_at. rewrite E. left.
  unfold Bridge.HelperAlloc.answer_out, Bridge.LeanRuntimeContracts.contract_answer,
    Bridge.LeanRuntimeContracts.uint_answer.
  cbn - [Bridge.LeanRuntimeContracts.answer_ctor_set].
  destruct (signature_eq Bridge.LeanRuntimeContracts.sig_ctor_set Bridge.LeanRuntimeContracts.sig_ctor_set)
    as [_|n]; [|congruence].
  unfold Bridge.LeanRuntimeContracts.answer_ctor_set. cbv beta iota. rewrite V, Ptrofs.add_zero_l, Bridge.ClightExec.storev_x_eq, AV.
  reflexivity.
Qed.

(** * The rules of [BridgeWrapOf] at the contract runtime of the records

    [BridgeWrapOf.BoxRule], [AllocRule] and [SetRule]
    (compose/WrapOfEntryStatement.lean) are the generated runtime's rules at
    the three externals of [WrapOf.wrapOf] ([ScalarBoxingRuntimeLayer.Call.uint32],
    [ConstructorRuntimeLayer.Call.allocation] with lean.h's bounds, and
    [ConstructorRuntimeLayer.Call.setter]), written out over the literal
    externals.  Lean proves that a runtime with the three rules includes the
    generated runtime at the three externals, at every checked program
    ([BridgeWrapOf.rulesOn_calledExternal]).  The lemmas below prove the three
    rules at [contract_runtime (record_table ...) se] from the lower bounds
    above; the allocation rule with premise [P] of
    [contract_alloc_ctor_includes] at the two fields of the Lean transition
    from [AllocCtorMatch.alloc_ctor_fields_match]
    (audit/compcert/AllocCtorMatch.v), the setter rule where no block of [se]
    is volatile ([program_of_lean_not_volatile]). *)

(** Lean's [Nat.le] as [N.le]. *)
Lemma lean_nat_le_N (a b : Lean.Nat) :
  Lean.Nat_le a b -> (Lean.N_of_Nat a <= Lean.N_of_Nat b)%N.
Proof. intros h. apply Lean.Nat_le_nat_le' in h. unfold Lean.N_of_Nat. lia. Qed.

(** [UInt32.ofNat n] below [2 ^ 32] is the word of value [n]. *)
Lemma uint32_ofNat_unsigned (n : Lean.Nat) :
  Z.of_N (Lean.N_of_Nat n) < Int.modulus ->
  Int.unsigned (Bridge.Expr.uint32_of_lean (L.UInt32_ofNat n)) = Z.of_N (Lean.N_of_Nat n).
Proof. intros B. rewrite uint32_ofNat_match. apply Int.unsigned_repr. unfold Int.max_unsigned. lia. Qed.

(** [contract_runtime (record_table ...) se] HAS [BoxRule], at every
    initializer list, helper relation, semantics and symbol environment:
    [contract_box_uint32_includes] at the literal external, where Lean's
    result [.long (taggedWord value.toNat)] is [Vlong (Int64.repr (2n+1))]. *)
Lemma contract_box_rule inits init_run mark_run io_error sem se :
  Box (L.BridgeWrapOf_BoxRule
    (contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se)).
Proof.
  apply box. intros value s.
  pose proof (contract_box_uint32_includes inits init_run mark_run io_error sem se
    L.BridgeWrapOf_boxUInt32External (Bridge.Expr.uint32_of_lean value) s
    ltac:(first [reflexivity | with_strategy transparent [Archi.ptr64] lazy; reflexivity])) as B.
  cbn [list_to_lean val_to_lean] in B. rewrite Bridge.Expr.uint32_to_of in B.
  assert (Tw : L.LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord (L.UInt32_toNat value) =
    Bridge.Expr.uint64_to_lean (Int64.repr (2 * Int.unsigned (Bridge.Expr.uint32_of_lean value) + 1))).
  { unfold L.LeanCodegen_CompCert_V318_Concrete_Runtime_taggedWord.
    rewrite <- (Bridge.Expr.uint64_to_of (L.UInt64_ofNat _)), uint64_ofNat_match. f_equal. f_equal.
    rewrite N_of_Nat_hadd, N_of_Nat_hmul. numerals. rewrite <- uint32_toNat_match. lia. }
  rewrite <- Tw in B. destruct B as [B]. exact B.
Qed.

(** [contract_runtime (record_table ...) se] HAS [AllocRule], at every
    initializer list, helper relation, semantics and symbol environment:
    [contract_alloc_ctor_includes] at the literal external, with Lean's
    bounds [tag <= 243], [objectFields < 256] and
    [8 * usizeFields + scalarBytes < 1024] as lean.h's, and its premise [P]
    (the oracle's memory matches the Lean transition's final memory) from
    [AllocCtorMatch.alloc_ctor_fields_match] at the two fields of the
    transition ([BridgeWrapOf.AllocRule] states them without the structure
    [ConstructorAllocationMemoryCore], whose import carries an
    unsafe-hierarchy flag). *)
Lemma contract_alloc_rule inits init_run mark_run io_error sem se :
  Box (L.BridgeWrapOf_AllocRule
    (contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se)).
Proof.
  apply box. intros tagN noN uf sb s rcm s' carrier Ht Hn Hs R1 Ld Sh.
  pose proof (lean_nat_le_N _ _ Ht) as Zt. pose proof (Nat_lt_N _ _ Hn) as Zn.
  pose proof (Nat_lt_N _ _ Hs) as Zs. revert Zt Zn Zs. numerals. intros Zt Zn Zs.
  assert (Ss : Z.of_N (Lean.N_of_Nat (L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorScalarBytes uf sb)) =
    8 * Z.of_N (Lean.N_of_Nat uf) + Z.of_N (Lean.N_of_Nat sb)).
  { unfold L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorScalarBytes.
    rewrite N_of_Nat_hadd, N_of_Nat_hmul. numerals. lia. }
  assert (Ut := uint32_ofNat_unsigned tagN ltac:(change Int.modulus with 4294967296; lia)).
  assert (Un := uint32_ofNat_unsigned noN ltac:(change Int.modulus with 4294967296; lia)).
  assert (Us := uint32_ofNat_unsigned (L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorScalarBytes uf sb)
    ltac:(change Int.modulus with 4294967296; lia)).
  rewrite Ss in Us.
  pose proof (contract_alloc_ctor_includes inits init_run mark_run io_error sem se
    L.BridgeWrapOf_allocCtorExternal
    (Bridge.Expr.uint32_of_lean (L.UInt32_ofNat tagN)) (Bridge.Expr.uint32_of_lean (L.UInt32_ofNat noN))
    (Bridge.Expr.uint32_of_lean (L.UInt32_ofNat
      (L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorScalarBytes uf sb))) s s'
    ltac:(first [reflexivity | with_strategy transparent [Archi.ptr64] lazy; reflexivity])
    ltac:(rewrite Ut; unfold Bridge.LeanHeaderConstants.lean_max_ctor_tag; lia)
    ltac:(rewrite Un; unfold Bridge.LeanHeaderConstants.lean_max_ctor_fields; lia)
    ltac:(rewrite Us; unfold Bridge.LeanHeaderConstants.lean_max_ctor_scalars_size; lia)
    (fun m m2 => Bridge.AllocCtorMatch.alloc_ctor_fields_match s s' rcm carrier tagN noN uf sb _ _ _ m m2
      Ut Un Us
      (lean_eq_eq _ _ R1) (lean_eq_eq _ _ Ld) (lean_eq_eq _ _ Sh))) as A.
  cbn [list_to_lean val_to_lean] in A. rewrite !Bridge.Expr.uint32_to_of, positive_to_of in A.
  rewrite (eq_sym Bridge.Call.offset_zero_eq : Bridge.Expr.uint64_to_lean (Ptrofs.to_int64 Ptrofs.zero) =
    L.LeanCodegen_CompCert_V318_Concrete_Offset_zero) in A.
  destruct A as [A]. exact A.
Qed.

(** [contract_runtime (record_table ...) se] HAS [SetRule] where no block of
    [se] is volatile, at every initializer list, helper relation and
    semantics: [contract_ctor_set_includes] at the literal external, the
    type [Tpointer (Tstruct objectComposite noattr) noattr] (read by value
    at [Mptr]) and the word [index], whose [field_offset] is Lean's
    [8 + 8 * index]. *)
Lemma contract_set_rule inits init_run mark_run io_error sem (se : Senv.t) :
  (forall b, Senv.block_is_volatile se b = false) ->
  Box (L.BridgeWrapOf_SetRule
    (contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se)).
Proof.
  intros V. apply box. intros comp oc blk idx arg s s' As.
  pose proof (lean_eq_eq _ _ As) as Ae.
  pose proof (Int.unsigned_range (Bridge.Expr.uint32_of_lean idx)) as R.
  change Int.modulus with 4294967296 in R.
  pose proof (uint32_toNat_match idx) as T.
  match type of Ae with
  | context [L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation _ _ _ _ ?o _ _] =>
    replace o with (ofs_to_lean (Bridge.LeanRuntimeContracts.field_offset (Bridge.Expr.uint32_of_lean idx)))
      in Ae
  end.
  2: { unfold ofs_to_lean. rewrite <- (Bridge.Expr.uint64_to_of (L.UInt64_ofNat _)), uint64_ofNat_match.
       f_equal. rewrite N_of_Nat_hadd, N_of_Nat_hmul. numerals.
       unfold Ptrofs.to_int64, Bridge.LeanRuntimeContracts.field_offset,
         Bridge.LeanHeaderConstants.lean_ctor_object_m_objs_offset.
       rewrite Ptrofs.unsigned_repr; [f_equal; lia|].
       unfold Ptrofs.max_unsigned. rewrite ptrofs_modulus_eq. lia. }
  rewrite <- (positive_to_of oc), <- (positive_to_of blk), <- (val_to_of arg) in Ae.
  pose proof (contract_ctor_set_includes inits init_run mark_run io_error sem se
    L.BridgeWrapOf_ctorSetExternal comp (Tpointer (Tstruct (positive_of_lean oc) noattr) noattr)
    (positive_of_lean blk) (Bridge.Expr.uint32_of_lean idx) (val_of_lean arg) s s'
    ltac:(first [reflexivity | with_strategy transparent [Archi.ptr64] lazy; reflexivity])
    ltac:(reflexivity) (V _) Ae) as C.
  cbn [list_to_lean val_to_lean] in C.
  rewrite positive_to_of, Bridge.Expr.uint32_to_of, val_to_of in C.
  rewrite (eq_sym Bridge.Call.offset_zero_eq : Bridge.Expr.uint64_to_lean (Ptrofs.to_int64 Ptrofs.zero) =
    L.LeanCodegen_CompCert_V318_Concrete_Offset_zero) in C.
  destruct C as [C]. exact C.
Qed.

(** A global definition that is not a volatile variable. *)
Definition globdef_not_volatile (d : ident * globdef fundef type) : bool :=
  match snd d with
  | Gfun _ => true
  | Gvar v => negb (gvar_volatile v)
  end.

(** NO BLOCK OF A PROGRAM IS VOLATILE WHEN NO VARIABLE OF IT IS: at every
    Clight program [q] whose definitions are all [globdef_not_volatile] (a
    boolean over [prog_defs q]), [Senv.block_is_volatile (globalenv q) b =
    false] at every block [b].  Every program: [block_is_volatile] reads
    [gvar_volatile] of the variable at [b] ([Genv.find_def_inversion] puts
    it in [prog_defs q]) and is [false] at a block without one. *)
Lemma no_volatile_sound (q : Clight.program) :
  forallb globdef_not_volatile (Ctypes.prog_defs q) = true ->
  forall b, Senv.block_is_volatile (Clight.globalenv q) b = false.
Proof.
  intros F b. change (Genv.block_is_volatile (Genv.globalenv q) b = false).
  unfold Genv.block_is_volatile, Genv.find_var_info.
  destruct (Genv.find_def (Genv.globalenv q) b) as [[f|g]|] eqn:D; [reflexivity| |reflexivity].
  destruct (Genv.find_def_inversion _ _ D) as [id I].
  change (In (id, Gvar g) (Ctypes.prog_defs q)) in I.
  rewrite forallb_forall in F. specialize (F _ I). revert F. cbn.
  destruct (gvar_volatile g); intros F; [discriminate F | reflexivity].
Qed.

(** NO BLOCK OF A CONVERTED PROGRAM IS VOLATILE WHEN NO VARIABLE OF ITS
    INPUT IS: at every Lean program input [u] with [program_of_lean u = OK
    cq] whose converted definitions are all [globdef_not_volatile] (a
    boolean over the input), [Senv.block_is_volatile (globalenv cq) b =
    false] at every block [b].  Every program: [no_volatile_sound] at [cq],
    whose definitions are the converted definitions of [u]
    ([make_program_fields]). *)
Lemma program_of_lean_not_volatile u cq :
  program_of_lean u = OK cq ->
  forallb globdef_not_volatile (list_of_lean entry_of_lean (L.definitions u)) = true ->
  forall b, Senv.block_is_volatile (Clight.globalenv cq) b = false.
Proof.
  intros P F. apply no_volatile_sound.
  unfold program_of_lean in P. apply make_program_fields in P. destruct P as (_ & Ed & _).
  rewrite <- Ed in F. exact F.
Qed.

(** * The store setters of lean.h at a table of their contracts

    The generated runtime's rules at the six scalar setters,
    [lean_ctor_set_usize], [lean_ctor_set_tag] and [lean_closure_set]
    ([BridgeWrapOf.ScalarSetRule], [UsizeSetRule], [SetTagRule] and
    [ClosureSetRule], compose/WrapOfEntryStatement.lean) are, as
    [lean_ctor_set]'s, one assignment of lean.h's body.  One family covers
    the nine, and [record_table] has none of them:
    - [setter], [lean_setters] (audit/compcert/HelperSetters.v):
      a store setter of lean.h (its name, its parameter types, the C type
      and bit field of the l-value of its one assignment, the l-value's
      byte offset from the object at the index or offset argument, and its
      argument list), and the nine (lean.h:865-974).  Their bodies are
      proved there: [HelperSetters.setter_meets], one theorem for every
      setter [s] of [lean_setters], says that the body after SimplLocals
      meets [setter_out s] under [function_entry2] (no event, [Vundef], and
      exactly the memory of the Clight assignment of a value of the
      parameter type at the setter's l-value), and compose/run.sh's
      [CheckSetters.setters_export_meet] is its instance at ccomp-cert's
      export of the nine, with no premise.
    - No premise that [sem] allows the nine assignments
      ([SetterContracts], a lower bound on CompCert's Parameter
      [external_functions_sem]).  The release route does not
      call the nine as externals: compose/SetterMain.v runs them as these
      bodies ([SetterMain.main_runs_terminates_setters]).
    - [setter_table], [runtime_table]: the nine's outcomes, and
      [record_table] with them; [runtime_table_allows]: every outcome is
      a setter's assignment or, at a name that is no setter's, an
      outcome of [sem] ([record_table_setter]: [record_table] has no
      outcome at a setter's name that is no initializer's).
    - [contract_setter_includes]: at every setter of [lean_setters], a step
      of [contract_runtime (runtime_table ...) se] at every Lean assignment
      of a value of the parameter type that its body makes on a block that
      is not volatile, by [contract_assign_includes].
    - [setter_table_meets]: at every setter [s] and every
      function that runs through its body ([HelperSetters.setter_runs]),
      every outcome of [setter_table] at [s] is an outcome of the body
      under [function_entry2] ([Internalize.body_meets]);
      [setters_ok_table]: so at every program after SimplLocals that
      passes [HelperSetters.setters_ok], and compose/run.sh's
      [CheckSetterTable.setters_export_table] at ccomp-cert's export of
      the nine, with no premise.  The bodies side of the internalization;
      the run side is compose/SetterMain.v's.
    These are the lower bounds of the nine rules; the rules themselves, in
    the form of compose/WrapOfEntryStatement.lean, need the import of the
    rule table (open). *)

(** The outcomes of the nine setters at their names and signatures. *)
Definition setter_table (name : string) (sg : signature) (se : Senv.t) : Bridge.Internalize.contract :=
  fun vargs m t v m' => exists s b o i x, In s lean_setters /\ set_name s = name /\ set_sig s = sg /\
    vargs = set_args s (Vptr b o) i x /\ Senv.block_is_volatile se b = false /\ Cop.val_casted x (set_vty s) /\
    t = E0 /\ v = Vundef /\
    Bridge.Access.assign_value (set_type s) m b (Ptrofs.add o (set_ofs s i)) (set_bf s) x = Some m'.

(** [record_table] with the nine setters. *)
Definition runtime_table inits init_run mark_run io_error sem : contract_table :=
  fun name sg se vargs m t v m' =>
    Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem name sg se vargs m t v m' \/
    setter_table name sg se vargs m t v m'.

(** No setter name is the name of a function of [LeanRuntimeContracts.lean_runtime_names]
    (by evaluation at each of the nine). *)
Lemma setter_not_runtime s : In s lean_setters ->
  ~ In (set_name s) LeanRuntimeContracts.lean_runtime_names.
Proof.
  intros I N.
  assert (E: existsb (String.eqb (set_name s)) LeanRuntimeContracts.lean_runtime_names = true)
    by (apply existsb_exists; exists (set_name s); split; [exact N | apply String.eqb_refl]).
  revert E. clear N.
  cbn [lean_setters In] in I.
  repeat destruct I as [<-|I]; try contradiction; vm_compute; intros E; discriminate E.
Qed.

(** [HelperAlloc.helper_record_table] has no outcome at a setter name: every signature, symbol
    environment, helper relation and semantics (by evaluation at each of the nine). *)
Lemma helper_record_table_setter init_run mark_run io_error sem s sg se vargs m t v m' :
  In s lean_setters ->
  ~ Bridge.HelperAlloc.helper_record_table init_run mark_run io_error sem (set_name s) sg se vargs m t v m'.
Proof.
  intros I. cbn [lean_setters In] in I.
  repeat destruct I as [<-|I]; try contradiction; vm_compute; intros [].
Qed.

(** The oracle [LeanRuntimeContracts.contract_answer] has no outcome at a setter name that is
    not an initializer's: every signature, symbol environment, arguments and memory. *)
Lemma contract_answer_setter se inits s sg vargs m r :
  In s lean_setters -> ~ In (set_name s) inits ->
  LeanRuntimeContracts.contract_answer se inits (set_name s) sg vargs m <> Some r.
Proof.
  intros I NI A.
  destruct (LeanRuntimeContracts.contract_answer_some _ _ _ _ _ _ _ A) as [N|N].
  - exact (setter_not_runtime s I N).
  - exact (NI N).
Qed.

(** [HelperAlloc.record_table] has no outcome at a setter name that is not an initializer's. *)
Lemma record_table_setter inits init_run mark_run io_error sem s sg se vargs m t v m' :
  In s lean_setters -> ~ In (set_name s) inits ->
  ~ Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem (set_name s) sg se vargs m t v m'.
Proof.
  intros I NI [A|A].
  - exact (contract_answer_setter se inits s sg vargs m (t, v, m') I NI A).
  - exact (helper_record_table_setter init_run mark_run io_error sem s sg se vargs m t v m' I A).
Qed.

(** NO SETTER NAME IS AN INITIALIZER's: at every list [inits] of names that begin with
    [initialize_] (the names of Lean's module initializers, as in
    [Satisfiable.es_initializer_contracts]) no setter of [lean_setters] has a name in [inits]
    (by evaluation at each of the nine).  Every such list; the premise of
    [runtime_table_allows] on [inits]. *)
Lemma setter_not_init inits : Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  forall s, In s lean_setters -> ~ In (set_name s) inits.
Proof.
  intros F s I N. rewrite Forall_forall in F. specialize (F _ N). revert F. clear N.
  cbn [lean_setters In] in I.
  repeat destruct I as [<-|I]; try contradiction; vm_compute; intros E; discriminate E.
Qed.

(** EVERY OUTCOME OF [runtime_table] IS A SETTER's CLIGHT ASSIGNMENT OR AN OUTCOME OF [sem]
    (no [SetterContracts] premise that [sem] allows the setters' assignments): from the three
    records at [sem]
    and no setter name in [inits], every outcome of [runtime_table] at a name and signature
    is either the outcome of a setter [s] of [lean_setters] of that name and signature, on
    [set_args s (Vptr b o) i x] with [x] of the parameter type, with no event and [Vundef],
    into the memory of the Clight assignment of [x] at the setter's l-value in every
    composite environment ([Access.assign_value_sound]), or, at a name that is no setter's,
    an outcome of [sem] ([HelperAlloc.record_table_allows]; at a setter's name
    [record_table] has none, [record_table_setter]).  Every initializer list with no setter
    name (every list of initializer names, [setter_not_init]), helper relation and
    semantics.  The conclusion is this disjunction (a setter's assignment, or an outcome of
    [sem] at a name that is no setter's), not that every outcome of
    [runtime_table] is an outcome of [sem], which is not proved without that premise.
    On the release route the setters are not externals:
    [SetterMain.runtime_table_out] is this theorem at [external_functions_sem], and
    [SetterMain.main_runs_terminates_setters] runs them as Clight bodies. *)
Theorem runtime_table_allows inits init_run mark_run io_error sem :
  LeanRuntimeContracts.LeanRuntimeContracts sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  (forall s, In s lean_setters -> ~ In (set_name s) inits) ->
  forall name sg se vargs m t v m',
  runtime_table inits init_run mark_run io_error sem name sg se vargs m t v m' ->
  (exists s b o i x, In s lean_setters /\ set_name s = name /\ set_sig s = sg /\
     vargs = set_args s (Vptr b o) i x /\ Cop.val_casted x (set_vty s) /\ t = E0 /\ v = Vundef /\
     forall ce, assign_loc ce (set_type s) m b (Ptrofs.add o (set_ofs s i)) (set_bf s) x m') \/
  ((forall s, In s lean_setters -> set_name s <> name) /\ sem name sg se vargs m t v m').
Proof.
  intros Rc Mi Rh NI name sg se vargs m t v m'
    [A|(s & b & o & i & x & I & N & G & VA & _ & VC & T & V & AV)].
  - right. split.
    + intros s I <-.
      exact (record_table_setter inits init_run mark_run io_error sem s sg se vargs m t v m' I (NI s I) A).
    + exact (Bridge.HelperAlloc.record_table_allows inits init_run mark_run io_error sem Rc Mi Rh name sg
        se vargs m t v m' A).
  - left. exists s, b, o, i, x.
    refine (conj I (conj N (conj G (conj VA (conj VC (conj T (conj V _))))))).
    intros ce. exact (Bridge.Access.assign_value_sound ce _ _ _ _ _ _ _ AV).
Qed.

(** [contract_runtime (runtime_table ...) se] HAS EVERY SETTER CALL THAT
    LEAN's ASSIGNMENT MAKES: at every setter [s] of [lean_setters], every
    external function that translates to it, every block [b] that is not
    volatile in [se], index or offset [i], value [x] of the parameter type,
    composite environment and Lean memory [st], the call on [set_args s (Vptr b 0) i x] to the
    memory [st'] of Lean's assignment of [x] at the setter's l-value is a
    step of the runtime.  Every initializer list, helper relation,
    semantics and symbol environment; the lower bound that
    [GeneratedRuntime.IncludesOn] needs at [ScalarSetRuntimeLayer.Call]
    and [ClosureRuntimeLayer.Call.setter], whose Lean assignments are at
    [clightValueType], [sizeType], the header's tag bit field and
    [closureArgumentOffset]. *)
Theorem contract_setter_includes inits init_run mark_run io_error sem se s ef comp b i x st st' :
  In s lean_setters -> Cop.val_casted x (set_vty s) ->
  ef_of_lean ef = EF_external (set_name s) (set_sig s) ->
  Senv.block_is_volatile se b = false ->
  L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean (set_type s)) st
    (positive_to_lean b) (ofs_to_lean (set_ofs s i)) (bitfield_to_lean (set_bf s)) (val_to_lean x) =
    L.Option_some_inst1 _ st' ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (contract_runtime (runtime_table inits init_run mark_run io_error sem) se) ef
    (list_to_lean val_to_lean (set_args s (Vptr b Ptrofs.zero) i x)) st tt (val_to_lean Vundef) st').
Proof.
  intros I VC E V As.
  apply (contract_assign_includes _ se ef comp (set_type s) b (set_ofs s i) (set_bf s) x _ st st');
    [| | exact As].
  - cbn [lean_setters In] in I. repeat destruct I as [<-|I]; cbn; (discriminate || contradiction).
  - intros m m' AV. unfold table_at, runtime_table. rewrite E. right.
    exists s, b, Ptrofs.zero, i, x. rewrite Ptrofs.add_zero_l. repeat split; assumption.
Qed.

(** THE NINE BODIES HAVE THE OUTCOMES OF [setter_table] (the
    [Access.assign_value] form): at every setter [s] of [lean_setters], symbol environment
    [se], global environment [ge] and function [f] that runs through its body
    ([HelperSetters.setter_runs]), every outcome of [setter_table] at [s]'s name and signature
    is an outcome of [f]'s body under [function_entry2] ([Internalize.body_meets]): the call
    returns [Vundef] with no event, in the memory of the assignment.  [setter_name_inj] picks
    [s] from the name, [Access.assign_value_sound] gives the Clight assignment.  Every setter,
    every function that runs; the form of the body premise of [Internalize.ion_body] at the
    contract [setter_table]. *)
Theorem setter_table_meets s se ge f :
  In s lean_setters -> setter_runs ge s f ->
  Bridge.Internalize.body_meets Clight.function_entry2 (setter_table (set_name s) (set_sig s) se) f ge.
Proof.
  intros I R vargs m t v m' k (s' & b & o & i & x & I' & N & _ & -> & _ & VC & -> & -> & AV) K.
  pose proof (setter_name_inj s' s I' I N) as E. subst s'.
  exact (R b o i x k m m' VC (Bridge.Access.assign_value_sound _ _ _ _ _ _ _ _ AV) K).
Qed.

(** THE NINE BODIES OF EVERY PROGRAM THAT PASSES THE CHECK HAVE THE OUTCOMES OF
    [setter_table]: at every program [p] with [HelperSetters.setters_ok] [true], every
    SimplLocals output [tp] of [p] (with [debug_ok] of SimplLocals' debug wrapper, true at every
    global environment by HelperExports.v's [debug_ok_simpl]) and every symbol environment
    [se], each of the nine setters of [l] is at its symbol in [tp] a function whose body has
    every outcome of [setter_table] at the setter's name and signature, under
    [function_entry2].  [HelperSetters.setters_ok_includes] and [setter_table_meets].  Every
    program after SimplLocals that passes the check. *)
Corollary setters_ok_table p tp o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt
    l se :
  setters_ok p o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf objs cptr tc tctor po pt l = true ->
  SimplLocals.transf_program p = OK tp ->
  Bridge.HelperBodies.debug_ok (Clight.globalenv tp) SimplLocals.add_debug_params ->
  Forall2 (fun s e => let '(id, _, _) := e in exists f', at_sym (Clight.globalenv tp) id f' /\
      Bridge.Internalize.body_meets Clight.function_entry2 (setter_table (set_name s) (set_sig s) se) f'
        (Clight.globalenv tp))
    lean_setters l.
Proof.
  intros C T DBG.
  apply (forall2_in _ _ _ _ _ _ (setters_ok_includes p tp o t1 obj cobj clo rc cs other tag chdr hdr fn ar nf
    objs cptr tc tctor po pt l C T DBG)).
  intros s [[id i] v] I P. cbv beta iota in P |- *.
  destruct P as (f' & A & R). exists f'. split; [exact A | exact (setter_table_meets s se _ f' I R)].
Qed.

(** * A run that calls the runtime: WrapOf.wrapOf's field entry *)

(** THE ASSEMBLY THEOREM OF A PROGRAM THAT CALLS THE RUNTIME, UNDER
    COMPCERT'S SIMULATION AND DETERMINACY: at every argument [x], list of
    module initializers and helper relations, under the three record
    premises (the named allocator and helper contracts) and the imported
    Lean statement [BridgeWrapOf.FieldRunsOfRules], the translation [cq] of
    [WrapOf.wrapOf]'s field entry exists, and every Asm program [tp] with
    [lean_forward_simulation (semantics1 cq) (Asm.semantics tp)] (the
    simulation that CompCert's correctness gives, a premise) and
    [determinate (Asm.semantics tp)] (a premise) behaves as [Terminates E0
    x] and has no other behavior.  The program is
    [BridgeWrapOf.wrapOfInput] (the assembled program of
    LeanCodegen.EndToEnd.WrapOf, by [BridgeWrapOf.wrapOf_checked_input],
    compose/WrapOfEntryStatement.lean) with the field wrapper
    [BridgeWrapOf.wrapOfFieldMain x] as [main] (it calls [wrapOf x], whose
    object [lean_alloc_ctor] allocates, and returns the field read back).
    One application of [main_runs_behaves_records] at the check that admits
    every external function: [bridge_check] is [entry_check] at the input
    ([entry_bridge_check], rocq/EntryCheck.v), at every [x] the check with
    the argument constant erased ([entry_check_at_erase]), by evaluation
    ([lazy]); its Lean premise, [MainRunsAt] at the contract runtime of
    [record_table], is [FieldRunsOfRules] at the three rules there
    ([contract_box_rule], [contract_alloc_rule], and [contract_set_rule]
    where no block of the converted program is volatile:
    [program_of_lean_not_volatile] at the input's definitions, by
    evaluation).  [FieldRunsOfRules] is [WrapOfFieldRunsAt] at every
    runtime with the three rules [BoxRule], [AllocRule] and [SetRule] (the
    table's rules at [wrapOf]'s three externals, [RulesOn] there: a
    requirement on the runtime, not its implementation).  It is a premise
    here ([Box L.BridgeWrapOf_FieldRunsOfRules]), a bound statement
    (bind_statement.py), not an imported proof: Lean's kernel proves
    [BridgeWrapOf.fieldRunsOfRules] (compose/run.sh checks its axioms), and
    compose/run.sh checks that the imported statement is that theorem's
    type; the proof is not imported into Rocq.  One program,
    every word; the externals [lean_box_uint32], [lean_alloc_ctor] and
    [lean_ctor_set]. *)
Theorem wrapof_field_behaves x inits init_run mark_run io_error :
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits external_functions_sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  Box L.BridgeWrapOf_FieldRunsOfRules ->
  exists cq, program_of_lean (LZero L.BridgeWrapOf_wrapOfInput L.BridgeShortPath_entryIdentifier
    (L.BridgeWrapOf_wrapOfFieldMain x)) = OK cq /\
  forall tp,
  Bridge.BackendCertificateSemantics.lean_forward_simulation (Clight.semantics1 cq) (Asm.semantics tp) ->
  Smallstep.determinate (Asm.semantics tp) ->
  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean x)) /\
  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh ->
     beh = Behaviors.Terminates E0 (Bridge.Expr.uint32_of_lean x)).
Proof.
  intros Rc Mi Rh [F].
  assert (C : exists ce, build_composite_env (list_of_lean composite_of_lean
    (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes L.BridgeWrapOf_wrapOfInput)) = OK ce)
    by Bridge.KeepOpt.composite_env_exists.
  refine (main_runs_behaves_records _ _ _ x (fun _ _ _ _ => true) inits init_run mark_run io_error C Rc Mi Rh _ _).
  - intros cq Q. destruct (Bridge.KeepOpt.checked_program _ C) as [cp P].
    refine (Bridge.EntryCheck.entry_bridge_check (Bridge.KeepOpt.checked_of _ C) cp _
      L.BridgeShortPath_entryIdentifier (L.BridgeWrapOf_wrapOfFieldMain x) cq P _ Q).
    unfold Bridge.EntryCheck.entry_check. rewrite <- Bridge.EntryCheck.entry_check_at_erase.
    with_strategy transparent [Archi.ptr64] lazy. reflexivity.
  - intros cq Q.
    destruct (contract_box_rule inits init_run mark_run io_error external_functions_sem (Clight.globalenv cq))
      as [Bx].
    destruct (contract_alloc_rule inits init_run mark_run io_error external_functions_sem (Clight.globalenv cq))
      as [Al].
    destruct (contract_set_rule inits init_run mark_run io_error external_functions_sem (Clight.globalenv cq)
      (program_of_lean_not_volatile _ _ Q ltac:(with_strategy transparent [Archi.ptr64] lazy; reflexivity)))
      as [St].
    exact (box _ (F _ Bx Al St x)).
Qed.
