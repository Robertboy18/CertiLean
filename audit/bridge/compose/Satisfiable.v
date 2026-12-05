(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The contract premises of the release route at one semantics

    This file gives one concrete interpretation [ES inits] of CompCert's external functions and
    proves, at it, the premises of the release route that are stated about the external
    semantics, the helper record or a contract table (audit/bridge/compose/PREMISES.md lists
    every premise of the route with its status).
    - [ES inits] is the model of LeanRuntimeHelpers.v ([helper_model inits]: the nine helpers,
      the [lean.h] scalar functions of [uint_functions], the twelve runtime functions and the
      initializers [inits]); [es_table] states it as one table [es_rows inits] of rows
      (name, signature, kind) over [never], the semantics with no outcome; [table_ok] gives
      CompCert's [extcall_properties] at every table from one lemma per row, so [es_properties]
      is [extcall_properties (ES inits name sg) sg] at every name and signature.
    - [es_helper_contracts]: [LeanRuntimeHelperContracts init_box0 mark_scalar io_error] at
      [ES inits], every field at once, at every [inits] and [io_error]; [es_runtime_contracts]
      and [es_initializer_contracts]: the two other records of [ContractEntry.runtime_table_allows]
      (its fourth premise, no setter name in [inits], is [ContractEntry.setter_not_init] at every
      list of initializer names; [SetterMain.runtime_premises_es] states the four at [ES inits]).
    - A premise that names [external_functions_sem] (through [external_call]) is restated over a
      semantics [sem] with its use at [external_functions_sem] ([ext_sem_use], [meets_at_use],
      [allows_at_use], [row_at_use], [table_allows_at_use], [rename_at_use], each an
      equivalence) and proved at [ES]: [es_table_allows] (ContractEntry.table_allows at
      HelperAlloc.record_table, every external function), [es_helper_rows] (Transport.row_ok
      at both rows of Transport.alloc_box_rows, the upper bound included, at every pair of
      programs) and [es_rename] (Globals.ext_rename_at at
      the two functions of Transport.alloc_box_rows, every renaming).
    - [satisfiable]: one semantics with all of these at once, at every list of Lean initializer
      names.
    - [table_ok_at] ([FrontendEntry.table_ok] over a semantics) and [table_ok_at_use]: this
      file is the one copy of the external-semantics rows ([ext_sem], [meets_at],
      [allows_at], [row_at], [rename_at], [table_ok_at] and their [_use] lemmas) that
      FrontendTable.v and FrontendApproved.v use.  compose/run.sh compiles it in the Bridge
      library; frontend/c5.sh's row world (C5_APPROVED=1) compiles it in the Frontend library,
      after that world's own FrontendEntry, from a copy whose four lines that name this file or
      FrontendEntry with the library prefix Bridge name them with the prefix Frontend (that
      world's Bridge directory has a FrontendEntry compiled against the compose's front end,
      which it cannot load).
    CompCert's files are only Required, as compiled libraries; no text of them is copied here. *)
From Stdlib Require Import String List.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Events Ctypes Clight.
Require Import Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.Internalize Bridge.HelperBodies Bridge.HelperAlloc Bridge.ContractEntry.
From Frontend Require Internalize Globals Transport.
Require Bridge.FrontendEntry.
Import ListNotations.

(** ** Tables of rows *)

(** A row: a name, a signature and the semantics of that name at that signature. *)
Definition row : Type := (string * signature * extcall_sem)%type.

(** The semantics of a list of rows over [rest]: the first row of the name, at its signature
    (and no outcome at another signature), or [rest] when no row has the name. *)
Fixpoint table (rows : list row) (rest : string -> signature -> extcall_sem)
    (name : string) (sg : signature) : extcall_sem :=
  match rows with
  | nil => rest name sg
  | (n, s, sem) :: rs => runtime_entry name n sg s sem (table rs rest name sg)
  end.

(** The semantics with no outcome at any name and signature. *)
Definition never : string -> signature -> extcall_sem := fun _ _ => empty_sem.

(** A row meets CompCert's [extcall_properties] at its own signature. *)
Definition row_props (r : row) : Prop := extcall_properties (snd r) (snd (fst r)).

(** [extcall_properties] at every name and signature of a table, from one proof per row and
    one for [rest]. *)
Lemma table_ok : forall rows rest, Forall row_props rows ->
  (forall name sg, extcall_properties (rest name sg) sg) ->
  forall name sg, extcall_properties (table rows rest name sg) sg.
Proof.
  induction rows as [|[[n s] sem] rows IH]; intros rest F R name sg; cbn [table].
  - apply R.
  - inversion F as [|? ? H F']; subst. apply runtime_entry_ok; [exact H | apply IH; assumption].
Qed.

Lemma table_app : forall l1 l2 rest name sg,
  table (l1 ++ l2) rest name sg = table l1 (table l2 rest) name sg.
Proof.
  induction l1 as [|[[n s] sem] l1 IH]; intros; cbn [table app]; [reflexivity | rewrite IH; reflexivity].
Qed.

(** The row of a [lean.h] scalar function of [uint_functions]. *)
Definition uint_row (e : string * uint_function) : row :=
  (fst e, uint_function_sig (snd e), readonly_sem (uint_function_result (snd e))).

Lemma table_uint : forall l rest name sg,
  table (map uint_row l) rest name sg =
  match option_map snd (find (fun e => String.eqb name (fst e)) l) with
  | Some f => if signature_eq sg (uint_function_sig f) then readonly_sem (uint_function_result f)
              else empty_sem
  | None => rest name sg
  end.
Proof.
  induction l as [|[n f] l IH]; intros; cbn [map table find uint_row fst snd].
  - reflexivity.
  - unfold runtime_entry. destruct (String.eqb name n); [reflexivity | apply IH].
Qed.

(** The row of a module initializer. *)
Definition init_row (n : string) : row :=
  (n, sig_module_initializer, alloc_init_sem initializer_spec).

Lemma table_inits : forall l name sg,
  table (map init_row l) never name sg =
  if in_dec string_dec name l then
    (if signature_eq sg sig_module_initializer then alloc_init_sem initializer_spec else empty_sem)
  else empty_sem.
Proof.
  induction l as [|n l IH]; intros name sg; cbn [map table init_row].
  - destruct (in_dec string_dec name nil) as [[]|_]; reflexivity.
  - unfold runtime_entry. rewrite IH.
    destruct (String.eqb name n) eqn:E.
    + apply String.eqb_eq in E. subst n.
      destruct (in_dec string_dec name (name :: l)) as [_|NI]; [reflexivity|].
      exfalso. apply NI. left. reflexivity.
    + apply String.eqb_neq in E.
      destruct (in_dec string_dec name (n :: l)) as [[I|I]|NI];
        destruct (in_dec string_dec name l) as [I'|NI'];
        try reflexivity; try (exfalso; apply E; symmetry; assumption); try contradiction.
      exfalso. apply NI. right. exact I'.
Qed.

(** ** The semantics [ES] *)

(** The nine helpers of LeanRuntimeHelpers.v's model, in its order. *)
Definition helper_rows9 : list row := [
  ("lean_dec_ref_cold"%string, sig_ptr_void, dec_ref_sem);
  ("lean_alloc_object"%string, sig_alloc_object, alloc_init_sem alloc_object_spec);
  ("lean_alloc_small_object_core"%string, sig_alloc_small_object_core,
     alloc_init_sem alloc_small_object_spec);
  ("lean_obj_once_cold"%string, sig_obj_once_cold, once_model_sem);
  ("lean_io_result_show_error"%string, sig_ptr_void, readonly_sem (void_result 1));
  ("lean_internal_panic_unreachable"%string, sig_void, empty_sem);
  ("lean_inc_heartbeat"%string, sig_void, readonly_sem (void_result 0));
  ("mi_malloc"%string, sig_alloc_object, alloc_init_sem alloc_object_spec);
  ("lean_internal_panic_out_of_memory"%string, sig_void, empty_sem)].

(** The [lean.h] scalar functions. *)
Definition uint_rows : list row := map uint_row uint_functions.

(** The twelve runtime functions of LeanRuntimeContracts.v's model, in its order. *)
Definition runtime_rows12 : list row := [
  ("lean_initialize"%string, sig_unproto_void, readonly_sem no_args_result);
  ("lean_initialize_runtime_module"%string, sig_unproto_void, readonly_sem no_args_result);
  ("lean_io_mark_end_initialization"%string, sig_void, readonly_sem no_args_result);
  ("lean_init_task_manager"%string, sig_void, readonly_sem no_args_result);
  ("lean_finalize_task_manager"%string, sig_void, readonly_sem no_args_result);
  ("lean_setup_args"%string, sig_setup_args, readonly_sem setup_args_result);
  ("lean_box_uint32"%string, sig_box_uint32, readonly_sem box_uint32_result);
  ("lean_mark_persistent"%string, sig_ptr_void, readonly_sem mark_persistent_result);
  ("lean_io_result_is_error"%string, sig_ptr_bool, readonly_sem (is_error_result Mem.loadv));
  ("lean_alloc_ctor"%string, sig_alloc_ctor, alloc_init_sem ctor_spec);
  ("lean_ctor_set"%string, sig_ctor_set, ctor_set_sem);
  ("lean_dec_ref"%string, sig_ptr_void, dec_ref_sem)].

(** All rows of [ES inits]. *)
Definition es_rows (inits : list string) : list row :=
  helper_rows9 ++ uint_rows ++ runtime_rows12 ++ map init_row inits.

(** The one external semantics of this file: LeanRuntimeHelpers.v's [helper_model]. *)
Definition ES (inits : list string) : string -> signature -> extcall_sem := helper_model inits.

(** [ES inits] is the table [es_rows inits] over [never], at every name and signature. *)
Lemma es_table : forall inits name sg, ES inits name sg = table (es_rows inits) never name sg.
Proof.
  intros inits name sg. unfold es_rows.
  rewrite table_app. cbn [table helper_rows9].
  rewrite table_app. unfold uint_rows. rewrite table_uint.
  rewrite table_app. cbn [table runtime_rows12].
  rewrite table_inits. reflexivity.
Qed.

Ltac row_ok :=
  hnf; cbn [fst snd];
  first [ apply empty_sem_ok
        | apply dec_ref_sem_ok; reflexivity
        | apply alloc_object_ok; reflexivity
        | apply alloc_small_object_ok; reflexivity
        | apply once_model_sem_ok; reflexivity
        | apply void_result_ok; reflexivity
        | apply no_args_result_ok; reflexivity
        | apply setup_args_result_ok; reflexivity
        | apply box_uint32_result_ok; reflexivity
        | apply mark_persistent_result_ok; reflexivity
        | apply is_error_result_ok; reflexivity
        | apply ctor_alloc_ok; reflexivity
        | apply ctor_set_sem_ok; reflexivity ].

(** Every row of [ES inits] meets [extcall_properties] at its signature, each by the lemma of
    its kind. *)
Lemma es_rows_ok : forall inits, Forall row_props (es_rows inits).
Proof.
  intros inits. unfold es_rows.
  apply Forall_app; split; [|apply Forall_app; split; [|apply Forall_app; split]].
  - unfold helper_rows9. repeat (apply Forall_cons; [row_ok|]). apply Forall_nil.
  - apply Forall_forall. intros r I. unfold uint_rows in I. apply in_map_iff in I.
    destruct I as (e & <- & _). unfold row_props, uint_row; cbn [fst snd]. apply uint_function_ok.
  - unfold runtime_rows12. repeat (apply Forall_cons; [row_ok|]). apply Forall_nil.
  - apply Forall_forall. intros r I. apply in_map_iff in I.
    destruct I as (n & <- & _). unfold row_props, init_row; cbn [fst snd].
    apply initializer_alloc_ok; reflexivity.
Qed.

(** CompCert's [extcall_properties] at every name and signature of [ES inits], from the rows
    ([es_rows_ok]) and [never] ([empty_sem_ok]). *)
Theorem es_properties : forall inits name sg, extcall_properties (ES inits name sg) sg.
Proof.
  intros inits name sg. rewrite es_table.
  apply table_ok; [apply es_rows_ok | intros; apply empty_sem_ok].
Qed.

(** ** The records at [ES] *)

(** Every field of the helper record at [ES inits], with [init_box0] and [mark_scalar], at
    every [inits] and [io_error]. *)
Theorem es_helper_contracts : forall inits io_error,
  LeanRuntimeHelperContracts init_box0 mark_scalar io_error (ES inits).
Proof. intros. apply helper_model_contracts. Qed.

(** The runtime record at [ES inits], at every [inits]. *)
Theorem es_runtime_contracts : forall inits, LeanRuntimeContracts (ES inits).
Proof. intros. apply helper_model_runtime_contracts. Qed.

(** The initializer record at [ES inits], at every list of Lean initializer names. *)
Theorem es_initializer_contracts : forall inits,
  Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  ModuleInitializerContracts inits (ES inits).
Proof.
  intros inits I. apply helper_model_initializers;
    [apply initializers_disjoint_initializers | apply helpers_disjoint_initializers]; exact I.
Qed.

(** ** Premises that name [external_functions_sem], restated over a semantics *)

(** [external_call] with [sem] in place of [external_functions_sem]. *)
Definition ext_sem (sem : string -> signature -> extcall_sem) (ef : external_function) : extcall_sem :=
  match ef with EF_external name sg => sem name sg | _ => external_call ef end.

Lemma ext_sem_use : forall ef, ext_sem external_functions_sem ef = external_call ef.
Proof. destruct ef; reflexivity. Qed.

(** [Internalize.ext_meets] (the upper bound of a contract) over [sem]. *)
Definition meets_at (sem : string -> signature -> extcall_sem) (K : Frontend.Internalize.contract)
    (ef : external_function) (ge : genv) : Prop :=
  forall vargs m t v m', ext_sem sem ef ge vargs m t v m' -> K vargs m t v m'.

Lemma meets_at_use : forall K ef ge,
  meets_at external_functions_sem K ef ge <-> Frontend.Internalize.ext_meets K ef ge.
Proof. intros. unfold meets_at, Frontend.Internalize.ext_meets. rewrite ext_sem_use. tauto. Qed.

(** [Transport.ext_allows] (the lower bound of a contract) over [sem]. *)
Definition allows_at (sem : string -> signature -> extcall_sem) (K : Frontend.Internalize.contract)
    (ef : external_function) (ge : genv) : Prop :=
  forall vargs m t v m', K vargs m t v m' -> ext_sem sem ef ge vargs m t v m'.

Lemma allows_at_use : forall K ef ge,
  allows_at external_functions_sem K ef ge <-> Frontend.Transport.ext_allows K ef ge.
Proof. intros. unfold allows_at, Frontend.Transport.ext_allows. rewrite ext_sem_use. tauto. Qed.

(** [Transport.row_ok p q] over [sem]. *)
Definition row_at (sem : string -> signature -> extcall_sem) (p q : program)
    (r : external_function * extcall_sem) : Prop :=
  meets_at sem (snd r (globalenv p)) (fst r) (globalenv p) /\
  allows_at sem (snd r (globalenv q)) (fst r) (globalenv q) /\ Frontend.Transport.kind_inj p q (snd r).

Lemma row_at_use : forall p q r, row_at external_functions_sem p q r <-> Frontend.Transport.row_ok p q r.
Proof.
  intros p q r. unfold row_at, Frontend.Transport.row_ok, meets_at, allows_at,
    Frontend.Internalize.ext_meets, Frontend.Transport.ext_allows.
  rewrite ext_sem_use. tauto.
Qed.

(** [ContractEntry.table_allows] over [sem]. *)
Definition table_allows_at (sem : string -> signature -> extcall_sem)
    (T : Bridge.ContractEntry.contract_table) (ef : external_function) : Prop :=
  match ef with EF_external name sg => Bridge.HelperBodies.allows sem name sg (T name sg) | _ => True end.

Lemma table_allows_at_use : forall T ef,
  table_allows_at external_functions_sem T ef <-> Bridge.ContractEntry.table_allows T ef.
Proof. intros T ef. destruct ef; split; intro H; exact H. Qed.

(** ** The restated premises at [ES] *)

(** [ContractEntry.table_allows] at HelperAlloc.v's table of both records, at [ES inits] and
    every external function, from the three records ([HelperAlloc.record_table_allows]). *)
Theorem es_table_allows : forall inits, Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  forall io_error ef,
  table_allows_at (ES inits) (Bridge.HelperAlloc.record_table inits init_box0 mark_scalar io_error (ES inits)) ef.
Proof.
  intros inits I io_error ef. destruct ef; cbn [table_allows_at]; trivial.
  apply Bridge.HelperAlloc.record_table_allows;
    [apply es_runtime_contracts | apply es_initializer_contracts; exact I | apply es_helper_contracts].
Qed.

Lemma es_alloc_ctor : forall inits, ES inits "lean_alloc_ctor"%string sig_alloc_ctor = alloc_init_sem ctor_spec.
Proof.
  intros inits. unfold ES. rewrite helper_model_miss by reflexivity.
  unfold lean_runtime_model. rewrite uint_entry_miss by reflexivity.
  repeat (rewrite runtime_entry_miss by reflexivity). apply runtime_entry_hit.
Qed.

Lemma es_box_uint32 : forall inits,
  ES inits "lean_box_uint32"%string sig_box_uint32 = readonly_sem box_uint32_result.
Proof.
  intros inits. unfold ES. rewrite helper_model_miss by reflexivity.
  unfold lean_runtime_model. rewrite uint_entry_miss by reflexivity.
  repeat (rewrite runtime_entry_miss by reflexivity). apply runtime_entry_hit.
Qed.

(** [Transport.row_ok] at both rows of [Transport.alloc_box_rows] at [ES inits], at every pair of
    programs: the upper bound, the lower bound and
    the injection of the kind ([Transport.alloc_init_inj], [Transport.readonly_inj]). *)
Theorem es_helper_rows : forall inits p q, Forall (row_at (ES inits) p q) Frontend.Transport.alloc_box_rows.
Proof.
  intros inits p q. unfold Frontend.Transport.alloc_box_rows.
  apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]];
    unfold row_at, meets_at, allows_at; cbn [fst snd ext_sem].
  - rewrite es_alloc_ctor. split; [intros ? ? ? ? ? H; exact H | split; [intros ? ? ? ? ? H; exact H |]].
    apply Frontend.Transport.alloc_init_inj; [apply ctor_spec_args | apply ctor_spec_stores].
  - rewrite es_box_uint32. split; [intros ? ? ? ? ? H; exact H | split; [intros ? ? ? ? ? H; exact H |]].
    apply Frontend.Transport.readonly_inj. apply Frontend.Transport.box_uint32_inject.
Qed.

(** ** All at once *)

(** [Globals.ext_rename_at g P], stated over a semantics [sem] in place of
    [external_functions_sem]: at every pair of symbol environments renamed by [g] and every
    function [ef] with [P ef], each call of [ef] in [se] is a call in [se'] with the trace
    renamed. *)
Definition rename_at (sem : string -> signature -> extcall_sem) (g : ident -> ident)
    (P : external_function -> Prop) : Prop :=
  forall se se', Frontend.Globals.senv_rn g se se' -> forall ef, P ef ->
  forall vargs m t vres m', ext_sem sem ef se vargs m t vres m' ->
  ext_sem sem ef se' vargs m (Frontend.Globals.rtr g t) vres m'.

(** [rename_at] at [external_functions_sem] is [Globals.ext_rename_at]. *)
Lemma rename_at_use : forall g P,
  rename_at external_functions_sem g P <-> Frontend.Globals.ext_rename_at g P.
Proof.
  intros g P. unfold rename_at, Frontend.Globals.ext_rename_at.
  split; intros H se se' SR ef Pe vargs m t vres m' C;
    [rewrite <- ext_sem_use in C |- * | rewrite ext_sem_use in C |- *]; exact (H se se' SR ef Pe _ _ _ _ _ C).
Qed.

(** [FrontendEntry.table_ok T] (the rows of the table [T] at every pair of programs and the
    renaming of its externals at every renaming) stated over a semantics [ES]: [row_at] and
    [rename_at] at [ES].  FrontendTable.v and FrontendApproved.v use this one copy. *)
Definition table_ok_at (ES : string -> signature -> extcall_sem)
    (T : list (external_function * extcall_sem)) : Prop :=
  (forall p q, Forall (Bridge.Satisfiable.row_at ES p q) T) /\
  (forall g, Bridge.Satisfiable.rename_at ES g (fun ef => In ef (map fst T))).

(** [table_ok_at] at CompCert's [external_functions_sem] gives [FrontendEntry.table_ok]
    ([row_at_use], [rename_at_use]).  Every table of rows.  Moved here word for word from
    FrontendTable.v; FrontendApproved.v's [table_ok_sem_use] was its twin. *)
Lemma table_ok_at_use T : table_ok_at external_functions_sem T -> Bridge.FrontendEntry.table_ok T.
Proof.
  intros [R N]. split.
  - intros p q. eapply Forall_impl; [|exact (R p q)].
    intros r H. exact (proj1 (row_at_use p q r) H).
  - intros g. exact (proj1 (rename_at_use g _) (N g)).
Qed.

(** [rename_at] at [ES inits], at the two functions of [Transport.alloc_box_rows], for every
    renaming [g] and every [inits]: both semantics ignore the symbol environment and have the
    empty trace.  The witness of [FrontendEntry.entry_compiled_adm]'s premise
    [Globals.ext_rename_at] at every table [A] included in [map fst Transport.alloc_box_rows]. *)
Theorem es_rename : forall inits g,
  rename_at (ES inits) g (fun ef => In ef (map fst Frontend.Transport.alloc_box_rows)).
Proof.
  intros inits g se se' _ ef I vargs m t vres m' C.
  unfold Frontend.Transport.alloc_box_rows in I. cbn [map fst In] in I.
  destruct I as [<- | [<- | []]]; cbn [ext_sem] in C |- *.
  - rewrite es_alloc_ctor in C |- *. destruct C as [args sz l m0 m1 b m2 SP AL ST].
    rewrite Frontend.Globals.rtr_E0. econstructor; eassumption.
  - rewrite es_box_uint32 in C |- *. destruct C as [args m0 v0 F].
    rewrite Frontend.Globals.rtr_E0. constructor; exact F.
Qed.

(** One external semantics with CompCert's [extcall_properties] at every name and signature
    that meets, at every list [inits] of Lean initializer names: the helper record (every
    [io_error]), the runtime and initializer records, [ContractEntry.table_allows] at
    HelperAlloc.v's [record_table] (every [io_error] and external function), and
    [Transport.row_ok] at both rows of [Transport.alloc_box_rows] (every pair of programs) and
    [Globals.ext_rename_at] at their two functions (every renaming), each premise naming
    [external_functions_sem] stated over the semantics. *)
Theorem satisfiable : forall inits, Forall (fun n => String.prefix "initialize_"%string n = true) inits ->
  exists sem : string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sem name sg) sg) /\
    (forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error sem) /\
    LeanRuntimeContracts sem /\ ModuleInitializerContracts inits sem /\
    (forall io_error ef,
       table_allows_at sem (Bridge.HelperAlloc.record_table inits init_box0 mark_scalar io_error sem) ef) /\
    (forall p q, Forall (row_at sem p q) Frontend.Transport.alloc_box_rows) /\
    (forall g, rename_at sem g (fun ef => In ef (map fst Frontend.Transport.alloc_box_rows))).
Proof.
  intros inits I. exists (ES inits).
  split; [exact (es_properties inits)|]. split; [exact (es_helper_contracts inits)|].
  split; [exact (es_runtime_contracts inits)|]. split; [exact (es_initializer_contracts inits I)|].
  split; [exact (es_table_allows inits I)|]. split; [exact (es_helper_rows inits) | exact (es_rename inits)].
Qed.
