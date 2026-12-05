(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * CompCert's comparison premise for the WrapOf routes is false at ExportWrapOfWrap, word 7,
    and the front-end transport at the export's five externals

    [WrapOfInternalize.wrapof_field_route] and [wrapof_export_route] take the project's record
    [BackendCertificateSemantics.lean_forward_simulation], which has no public-symbol field, in
    place of CompCert's [forward_simulation (Clight.semantics1 cq) (Clight.semantics1 (ext_prog t
    E))], from the translation [cq] of wrapOf's field entry to the program [E] with the body of
    [lean_alloc_ctor] replaced by the external [ctor_ef].  This file proves two facts about the
    CompCert premise only: [comparison_public], for every [cq], every table [t] and every [E],
    says that it makes [ext_prog t E] and [cq] agree on [Genv.public_symbol] at every name
    ([fsim_public_preserved]); and [wrapof_export_comparison_false] says that it is false at
    one export and one word, at every [f]: [E] = [HelperExports.ExportWrapOfWrap.prog]
    (ccomp's export of WrapOfWrap.c), [cq] the translation of wrapOf's field entry at the word
    7, and the table that gives [lean_alloc_ctor] the external [ctor_ef] with the function
    [f], because the export's [main] is a public symbol and names no definition of [cq] (both
    computed).  Neither says anything about the record form that the routes take.

    The second part gives the front-end transport of frontend/rocq/Transport.v a table for the
    export's five externals ([wrapof_rows sel]: lean_internal_panic_out_of_memory,
    lean_inc_heartbeat, mi_malloc, lean_alloc_small_object_core, lean_internal_panic_overflow), each with its
    contract kind: [wrapof_rows_ok], for every [p] and [q], meets [Transport.row_ok] at each
    row, so [wrapof_ext_sim] gives [Transport.ext_sim] at each of the five
    ([Transport.ext_sim_rows], by [Transport.ext_sim_kind]), and [wrapof_silent] says the five
    kinds are silent.  Each kind's [Transport.kind_inj] is proved once: the empty kind
    ([Transport.empty_inj], both panics), the read-only answer ([Transport.answer_readonly_inj]
    at [no_args_result], heartbeat), mi_malloc's [alloc_init_sem (hdr_spec sel)]
    ([selected_inj]) and [core_out] ([core_inj], through [core_iff]), the last two by
    [Transport.alloc_init_inj].  mi_malloc's kind is the allocator contract
    [mi_malloc_selects]: ONE outcome per call, the fresh block with the header word [sel n] at
    the size [n], at every selector [sel] (each outcome is one of [header_alloc_out],
    [selected_header]).  The lower bounds are fields of
    [LeanRuntimeHelpers.LeanRuntimeHelperContracts] ([allows_ext]) except mi_malloc's, the
    premise [mi_malloc_selects] (the field [contract_mi_malloc] grants one header word per call
    without saying which); the upper bound of the out-of-memory panic is its [noreturn] field
    ([noreturn_meets]), the other four are premises [up_ok] (no record gives them; mi_malloc
    can also return NULL, which the kind leaves out).  The premises are about CompCert's
    Parameter [external_functions_sem].  [wrapof_premises_satisfiable]: one semantics, the
    helper model [LeanRuntimeHelpers.helper_model nil], has CompCert's [extcall_properties] at
    every name and signature and meets all of them (the record, [mi_malloc_selects] and the
    four upper bounds in every environment) at [sel = fun _ => Int.zero].  [wrapof_adm]: the
    table passes [TransportCheck.adm_ext_b] at [HelperExports.ExportWrapOfWrap.prog]
    (computed), the table's external-coverage check at one export (names and signatures, not
    the premises).  [rename_rows] (every table of rows whose kinds are, in every symbol
    environment, exactly the calls, silent and independent of the environment) gives
    [Globals.ext_rename_at] at the table, and [wrapof_rename] at the five (the upper bounds
    then in every environment): with [wrapof_rows_ok] these are the table premises of
    [FrontendEntry.entry_compiled_adm], met at this table under premises about
    [external_functions_sem] only, which [wrapof_premises_satisfiable] meets at one model. *)

From compcert Require Import Coqlib Maps Errors Integers Values AST Ctypes Clight Globalenvs Events
  Smallstep.
From compcert Require Archi Memory.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Stmt Bridge.Expr Bridge.Function Bridge.Program.
Require Bridge.CallsAdmitted.
Require HelperExports.ExportWrapOfWrap.
Require Bridge.LeanHeaderConstants Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Bridge.HelperBodies Bridge.HelperAlloc.
From Frontend Require Internalize Globals Transport TransportCheck.

(** ** The public symbols of a comparison *)

(** EVERY COMPARISON KEEPS THE PUBLIC SYMBOLS: if [Clight.semantics1 cq] is simulated by
    [Clight.semantics1 (ext_prog t E)] (CompCert's [forward_simulation]), the two programs have
    the same public symbols ([fsim_public_preserved]).  Every [cq], [t] and [E]. *)
Theorem comparison_public (cq E: Clight.program) t :
  forward_simulation (Clight.semantics1 cq) (Clight.semantics1 (CallsAdmitted.ext_prog t E)) ->
  forall id, Genv.public_symbol (Genv.globalenv (CallsAdmitted.ext_prog t E)) id =
    Genv.public_symbol (Genv.globalenv cq) id.
Proof.
  intros [index order ms FP] id. exact (@fsim_public_preserved _ _ _ _ _ FP id).
Qed.

Lemma not_in_existsb (x: ident) l : existsb (Pos.eqb x) l = false -> ~ In x l.
Proof.
  intros E I.
  assert (T: existsb (Pos.eqb x) l = true).
  { apply existsb_exists. exists x. split; [exact I | apply Pos.eqb_refl]. }
  congruence.
Qed.

(** THE COMPARISON IS FALSE AT THE WRAPOF EXPORT: at the translation [cq] of wrapOf's field
    entry at the word 7 ([WrapOfInternalize.wrapof_input (uint32_to_lean (Int.repr 7))],
    written out here), at ccomp's export [HelperExports.ExportWrapOfWrap.prog] and at every
    [f], [Clight.semantics1 cq] is not simulated by [Clight.semantics1] of the export with the
    external [ctor_ef] at [lean_alloc_ctor].  The export's [main] is public there and names no
    definition of [cq] (both computed). *)
Theorem wrapof_export_comparison_false cq f :
  program_of_lean (Bridge.ImportStep.LeanCodegen_EmitC_EntryPointClight_zeroParameterProgram
    Bridge.ImportStep.BridgeWrapOf_wrapOfInput Bridge.ImportStep.BridgeShortPath_entryIdentifier
    (Bridge.ImportStep.BridgeWrapOf_wrapOfFieldMain (uint32_to_lean (Int.repr 7)))) = OK cq ->
  ~ forward_simulation (Clight.semantics1 cq)
      (Clight.semantics1 (CallsAdmitted.ext_prog
        ((HelperExports.ExportWrapOfWrap._lean_alloc_ctor, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil)
        HelperExports.ExportWrapOfWrap.prog)).
Proof.
  intros Q FS.
  pose proof (comparison_public _ _ _ FS HelperExports.ExportWrapOfWrap._main) as P.
  assert (PE: Genv.public_symbol (Genv.globalenv (CallsAdmitted.ext_prog
      ((HelperExports.ExportWrapOfWrap._lean_alloc_ctor, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil)
      HelperExports.ExportWrapOfWrap.prog)) HelperExports.ExportWrapOfWrap._main = true)
    by (vm_compute; reflexivity).
  assert (PC: Genv.public_symbol (Genv.globalenv cq) HelperExports.ExportWrapOfWrap._main = false).
  { unfold Genv.public_symbol.
    destruct (Genv.find_symbol (Genv.globalenv cq) HelperExports.ExportWrapOfWrap._main) as [b|] eqn:F;
      [|reflexivity].
    exfalso. apply Genv.find_symbol_inversion in F.
    unfold program_of_lean in Q. apply make_program_fields in Q. destruct Q as (_ & D & _).
    change (In HelperExports.ExportWrapOfWrap._main (map fst (prog_defs cq))) in F.
    rewrite D in F. refine (not_in_existsb _ _ _ F).
    with_strategy transparent [Archi.ptr64] lazy. reflexivity. }
  rewrite PE, PC in P. discriminate P.
Qed.

(** ** The export's externals in the front-end transport *)

(** Every outcome that a field of the helper records allows ([HelperBodies.allows] at CompCert's
    [external_functions_sem]) is a call of the external of that name and signature, in every
    environment: the lower bound [Transport.ext_allows].  Every name, signature and kind. *)
Lemma allows_ext : forall name sg (K : extcall_sem) (ge : genv),
  Bridge.HelperBodies.allows external_functions_sem name sg K ->
  Transport.ext_allows (K ge) (EF_external name sg) ge.
Proof. intros name sg K ge A vargs m t v m' O. exact (A ge vargs m t v m' O). Qed.

(** A [LEAN_NORETURN] external ([LeanRuntimeHelpers.noreturn]) has no call, so its calls are
    outcomes of the empty kind: the upper bound [Internalize.ext_meets].  Every name,
    signature and environment. *)
Lemma noreturn_meets : forall name sg (ge : genv),
  Bridge.LeanRuntimeHelpers.noreturn external_functions_sem name ->
  Frontend.Internalize.ext_meets (Bridge.LeanRuntimeContracts.empty_sem ge) (EF_external name sg) ge.
Proof. intros name sg ge N vargs m t v m' C. exact (N sg ge vargs m t v m' C). Qed.

(** ** The allocator contract: one outcome per call *)

(** [hdr_spec sel], the arguments and stores of [alloc_init_sem] at mi_malloc: at the size
    [n], the 32-bit header word [sel n] at [lean_header_word_offset] (offset 4).  No size
    check: below [lean_object_size] the store at offset 4 fails ([selected_header]). *)
Definition hdr_spec (sel : int64 -> int) (args : list val)
    : option (ptrofs * list (memory_chunk * Z * val)) :=
  match args with
  | Vlong n :: nil =>
      Some (Ptrofs.of_int64 n, (Mint32, Bridge.LeanHeaderConstants.lean_header_word_offset, Vint (sel n)) :: nil)
  | _ => None
  end.

Lemma hdr_spec_args : forall sel args r, hdr_spec sel args = Some r -> Forall Bridge.LeanRuntimeContracts.numeric args.
Proof.
  intros sel args r E. unfold hdr_spec in E.
  destruct args as [|[] [|]]; cbv beta iota in E; try discriminate E. repeat constructor.
Qed.

Lemma hdr_spec_stores : forall sel args sz l, hdr_spec sel args = Some (sz, l) ->
  Bridge.LeanRuntimeContracts.stores_numeric l.
Proof.
  intros sel args sz l E. unfold hdr_spec in E.
  destruct args as [|[] [|]]; cbv beta iota in E; try discriminate E.
  injection E as E1 E2. subst l. repeat constructor.
Qed.

(** THE ALLOCATOR CONTRACT, ONE OUTCOME PER CALL: [sem] allows at mi_malloc, in every
    environment, the outcome of [alloc_init_sem (hdr_spec sel)] at each size [n] and memory
    [m]: the fresh block of [Mem.alloc], the size word at [-8] and the header word [sel n] at
    offset 4.  [Mem.alloc] and the stores are functions, so the contract asks for one outcome
    per call, which a semantics with CompCert's [ec_determ] can allow
    ([wrapof_premises_satisfiable] gives one).  A premise that mi_malloc allows every outcome
    of [header_alloc_out] at a header-word function, an outcome at every word it takes, is
    false under [ec_determ] when it takes two values.  Every
    [sem] and [sel]. *)
Definition mi_malloc_selects (sem : string -> signature -> extcall_sem) (sel : int64 -> int) : Prop :=
  Bridge.HelperBodies.allows sem "mi_malloc" Bridge.LeanRuntimeHelpers.sig_alloc_object
    (Bridge.LeanRuntimeContracts.alloc_init_sem (hdr_spec sel)).

(** The stores of an [alloc_init_sem] outcome, one by one. *)
Local Ltac stores ST :=
  cbn [Bridge.LeanRuntimeContracts.store_list Bridge.LeanRuntimeContracts.object_stores] in ST;
  repeat match type of ST with context [Memory.Mem.store ?xc ?xm ?xb ?xo ?xv] =>
    let S := fresh "S" in destruct (Memory.Mem.store xc xm xb xo xv) eqn:S; cbv beta iota in ST; [| discriminate ST]
  end;
  injection ST as ST; subst.

(** Every outcome of the contract is an outcome of [HelperAlloc.header_alloc_out] at the word
    [sel n], the form of the record's [contract_mi_malloc] ([HelperAlloc.mi_malloc_granted]);
    so the size is at least [lean_object_size] (the store at offset 4 needs the block's bytes
    4 to 7).  Every [sel] and environment. *)
Lemma selected_header : forall sel se vargs m t v m',
  Bridge.LeanRuntimeContracts.alloc_init_sem (hdr_spec sel) se vargs m t v m' ->
  Bridge.HelperAlloc.header_alloc_out (fun w => w) vargs m t v m'.
Proof.
  intros sel se vargs m t v m' O. destruct O as [args sz l m0 m1 b m2 SP AL ST]. unfold hdr_spec in SP.
  destruct args as [|[|?|n|?|?|? ?] [|]]; cbv beta iota in SP; try discriminate SP.
  injection SP as E1 E2. subst sz l. stores ST.
  match goal with H : Memory.Mem.store Mptr _ _ _ _ = Some _ |- _ => rename H into S1 end.
  match goal with H : Memory.Mem.store Mint32 _ _ _ _ = Some _ |- _ => rename H into S2 end.
  destruct (Memory.Mem.store_valid_access_3 _ _ _ _ _ _ S2) as [RP _].
  assert (P : Memory.Mem.perm m1 b 7 Memtype.Cur Memtype.Writable).
  { eapply Memory.Mem.perm_store_2; [exact S1 |]. apply RP.
    unfold Bridge.LeanHeaderConstants.lean_header_word_offset; cbn [Memdata.size_chunk]; lia. }
  pose proof (Memory.Mem.perm_alloc_3 _ _ _ _ _ AL _ _ _ P) as PA.
  do 5 eexists. refine (conj eq_refl (conj eq_refl (conj eq_refl (conj _ (conj AL (conj S1 S2)))))).
  unfold Bridge.LeanHeaderConstants.lean_object_size; lia.
Qed.

(** The outcomes of [core_out] are those of
    [alloc_init_sem LeanRuntimeHelpers.alloc_small_object_spec], in every environment. *)
Lemma core_iff : forall se vargs m t v m',
  Bridge.HelperBodies.core_out vargs m t v m' <->
  Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeHelpers.alloc_small_object_spec se vargs m t v m'.
Proof.
  intros se vargs m t v m'. split.
  - intros (n & m1 & b & m2 & m3 & -> & -> & -> & K & A & S1 & S2 & S3).
    econstructor; [| exact A |].
    + unfold Bridge.LeanRuntimeHelpers.alloc_small_object_spec. cbv beta iota. rewrite K. reflexivity.
    + cbn [Bridge.LeanRuntimeContracts.store_list Bridge.LeanRuntimeContracts.object_stores].
      rewrite S1. cbn [Bridge.LeanRuntimeContracts.store_list]. rewrite S2.
      cbn [Bridge.LeanRuntimeContracts.store_list]. rewrite S3. reflexivity.
  - intros O. destruct O as [args sz l m0 m1 b m2 SP AL ST].
    unfold Bridge.LeanRuntimeHelpers.alloc_small_object_spec in SP.
    destruct args as [|[] [|]]; cbv beta iota in SP; try discriminate SP.
    match type of SP with context [Bridge.LeanRuntimeHelpers.small_object_size_ok ?k] =>
      destruct (Bridge.LeanRuntimeHelpers.small_object_size_ok k) eqn:K end;
      cbv beta iota in SP; [| discriminate SP].
    injection SP as E1 E2. subst sz l. stores ST.
    do 5 eexists. refine (conj eq_refl (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ (conj _ _)))))));
      eassumption.
Qed.

(** The two allocation kinds commute with memory injections ([Transport.kind_inj]), by
    [Transport.alloc_init_inj]: [selected_inj] (mi_malloc) at every [sel], and [core_inj]
    through [core_iff]; every [p] and [q]. *)
Lemma selected_inj : forall p q sel,
  Transport.kind_inj p q (Bridge.LeanRuntimeContracts.alloc_init_sem (hdr_spec sel)).
Proof. intros p q sel. apply Transport.alloc_init_inj; [apply hdr_spec_args | apply hdr_spec_stores]. Qed.

Lemma core_inj : forall p q, Transport.kind_inj p q (fun _ => Bridge.HelperBodies.core_out).
Proof.
  intros p q.
  apply Transport.kind_inj_iff with
    (K := Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeHelpers.alloc_small_object_spec).
  - intros se vargs m t v m'. exact (iff_sym (core_iff se vargs m t v m')).
  - apply Transport.alloc_init_inj;
      [exact Bridge.LeanRuntimeHelpers.alloc_small_object_spec_args
      | exact Bridge.LeanRuntimeHelpers.alloc_small_object_spec_stores].
Qed.

(** ** The table and its premises *)

(** The table of the export's externals, with their signatures in the export: the
    out-of-memory panic, then the four rows of [wrapof_up sel] (mi_malloc at the kind of the
    allocator contract at [sel]). *)
Definition wrapof_up (sel : int64 -> int) : list (external_function * extcall_sem) :=
  (EF_external "lean_inc_heartbeat" Bridge.LeanRuntimeContracts.sig_void, fun _ => Bridge.HelperAlloc.no_effect_out) ::
  (EF_external "mi_malloc" Bridge.LeanRuntimeHelpers.sig_alloc_object,
    Bridge.LeanRuntimeContracts.alloc_init_sem (hdr_spec sel)) ::
  (EF_external "lean_alloc_small_object_core" Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core,
    fun _ => Bridge.HelperBodies.core_out) ::
  (EF_external "lean_internal_panic_overflow" Bridge.LeanRuntimeContracts.sig_void, Bridge.LeanRuntimeContracts.empty_sem) :: nil.

Definition wrapof_rows (sel : int64 -> int) : list (external_function * extcall_sem) :=
  (EF_external "lean_internal_panic_out_of_memory" Bridge.LeanRuntimeContracts.sig_void,
    Bridge.LeanRuntimeContracts.empty_sem) :: wrapof_up sel.

(** The upper bound of a row [r] at a semantics [sem] in the environment [se]: every outcome
    of [sem] at the row's name and signature is an outcome of the row's kind ([False] at an
    external that is not an [EF_external]).  The premises below take it at CompCert's
    [external_functions_sem]; [wrapof_premises_satisfiable] at a model. *)
Definition up_ok (sem : string -> signature -> extcall_sem) (se : Senv.t)
    (r : external_function * extcall_sem) : Prop :=
  match fst r with
  | EF_external name sg => forall vargs m t v m', sem name sg se vargs m t v m' -> snd r se vargs m t v m'
  | _ => False
  end.

(** At [external_functions_sem], [up_ok] bounds [external_call]: every call of the row's
    external is an outcome of its kind, and so [Internalize.ext_meets] at a Clight
    environment.  Every row and environment. *)
Lemma up_ok_call : forall se r, up_ok external_functions_sem se r ->
  forall vargs m t v m', external_call (fst r) se vargs m t v m' -> snd r se vargs m t v m'.
Proof.
  intros se [ef K] U. destruct ef; unfold up_ok in U; cbn [fst] in U; first [exact U | destruct U].
Qed.

Lemma up_ok_meets : forall (ge : genv) r, up_ok external_functions_sem ge r ->
  Frontend.Internalize.ext_meets (snd r ge) (fst r) ge.
Proof. intros ge r U. exact (up_ok_call ge r U). Qed.

(** THE ROWS MEET [row_ok]: for every [p], [q] and [sel], at a semantics that meets the helper
    record, every row of [wrapof_rows sel] meets [Transport.row_ok p q].  Premises: the
    allocator contract [mi_malloc_selects] at [sel] (the record's [contract_mi_malloc] grants
    one header word per call without saying which), and the upper bounds [up_ok] of the four
    rows of [wrapof_up sel] at [p]'s environment. *)
Theorem wrapof_rows_ok : forall (p q : Clight.program) sel init_run mark_run io_error,
  Bridge.LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  mi_malloc_selects external_functions_sem sel ->
  Forall (up_ok external_functions_sem (Clight.globalenv p)) (wrapof_up sel) ->
  Forall (Transport.row_ok p q) (wrapof_rows sel).
Proof.
  intros p q sel init_run mark_run io_error R MI UP. unfold mi_malloc_selects in MI. constructor.
  - split; [| split].
    + exact (noreturn_meets _ _ _ (Bridge.LeanRuntimeHelpers.contract_internal_panic_out_of_memory _ _ _ _ R)).
    + exact (Transport.empty_allows _ _).
    + exact (Transport.empty_inj p q).
  - apply Forall_forall. intros r I. pose proof (up_ok_meets _ r (proj1 (Forall_forall _ _) UP r I)) as U.
    unfold wrapof_up in I. simpl in I. destruct I as [<- | [<- | [<- | [<- | []]]]]; (split; [exact U | split]).
    + exact (allows_ext _ _ _ _ (Bridge.HelperAlloc.inc_heartbeat_allows _ _ _ _ R)).
    + exact (Transport.answer_readonly_inj p q _ Transport.no_args_inject).
    + exact (allows_ext _ _ _ _ MI).
    + exact (selected_inj p q sel).
    + exact (allows_ext _ _ _ _ (Bridge.HelperBodies.core_field_allows _ _ _ _ R)).
    + exact (core_inj p q).
    + exact (Transport.empty_allows _ _).
    + exact (Transport.empty_inj p q).
Qed.

(** [Transport.ext_sim] at each of the five externals, for every flags [BOK], [XOK], every
    [S], [p], [q] with equal composite types and every [sel], under [wrapof_rows_ok]'s premises. *)
Corollary wrapof_ext_sim : forall BOK XOK S (p q : Clight.program) sel init_run mark_run io_error,
  prog_comp_env q = prog_comp_env p ->
  Bridge.LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  mi_malloc_selects external_functions_sem sel ->
  Forall (up_ok external_functions_sem (Clight.globalenv p)) (wrapof_up sel) ->
  forall ef, In ef (map fst (wrapof_rows sel)) -> Transport.ext_sim BOK XOK p q S ef.
Proof.
  intros BOK XOK S p q sel init_run mark_run io_error CENV R MI UP ef I.
  eapply Transport.ext_sim_rows; try exact CENV; try exact (wrapof_rows_ok p q sel _ _ _ R MI UP); exact I.
Qed.

(** Each kind of the table is silent ([Transport.kind_E0]): every [sel]. *)
Lemma wrapof_silent : forall sel, Forall (fun r => Transport.kind_E0 (snd r)) (wrapof_rows sel).
Proof.
  intros sel. repeat constructor; intros se vargs m t v m' O;
    first [ exact (False_ind _ O)
          | exact (proj1 (proj2 (Bridge.LeanRuntimeContracts.answer_readonly_inv _ _ _ _ _ _ O)))
          | (destruct O; reflexivity)
          | destruct O as (? & ? & ? & ? & ? & _ & T & _); exact T ].
Qed.

(** THE EXTERNAL-COVERAGE CHECK: the externals of [wrapof_rows sel] contain every external
    reachable from the main of ccomp's export of WrapOfWrap.c ([TransportCheck.adm_ext_b],
    computed), at every [sel]: one export.  It checks names and signatures, not that the
    premises can be met; that is [wrapof_premises_satisfiable]. *)
Lemma wrapof_adm : forall sel,
  TransportCheck.adm_ext_b (map fst (wrapof_rows sel)) HelperExports.ExportWrapOfWrap.prog = true.
Proof. intros sel. vm_compute. reflexivity. Qed.

(** THE RENAMING AT A TABLE: if, in every symbol environment, every call of each external of
    [rows] is an outcome of its kind and every outcome of the kind is a call, and each kind is
    silent and has the same outcomes in every environment, then the calls of the table's
    externals do not depend on the numbering of identifiers: [Globals.ext_rename_at] at the
    table, the premise of [FrontendEntry.entry_compiled_adm].  Every renaming [g] and every
    list [rows]. *)
Lemma rename_rows : forall g (rows : list (external_function * extcall_sem)),
  Forall (fun r : external_function * extcall_sem =>
    (forall se vargs m t v m', external_call (fst r) se vargs m t v m' -> snd r se vargs m t v m') /\
    (forall se vargs m t v m', snd r se vargs m t v m' -> external_call (fst r) se vargs m t v m') /\
    (forall se se' vargs m t v m', snd r se vargs m t v m' -> snd r se' vargs m t v m')) rows ->
  Forall (fun r => Transport.kind_E0 (snd r)) rows ->
  Frontend.Globals.ext_rename_at g (fun ef => In ef (map fst rows)).
Proof.
  intros g rows F E se se' _ ef I vargs m t v m' C. cbv beta in I.
  apply in_map_iff in I. destruct I as ([ef' K] & EQ & I). simpl in EQ; subst ef'.
  destruct (proj1 (Forall_forall _ _) F _ I) as (U & L & N). simpl in U, L, N.
  pose proof (U se vargs m t v m' C) as O.
  pose proof (proj1 (Forall_forall _ _) E _ I se vargs m t v m' O) as T. simpl in T. subst t.
  exact (L se' vargs m E0 v m' (N se se' vargs m E0 v m' O)).
Qed.

(** [Globals.ext_rename_at] at the export's five externals, for every renaming [g] and every
    [sel] ([rename_rows]): premises the helper record, the allocator contract as in
    [wrapof_rows_ok], and the upper bounds [up_ok] of the four rows of [wrapof_up sel] in every
    symbol environment (the out-of-memory panic's is its [noreturn] field); all are about
    CompCert's Parameter [external_functions_sem]. *)
Corollary wrapof_rename : forall g sel init_run mark_run io_error,
  Bridge.LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  mi_malloc_selects external_functions_sem sel ->
  (forall se, Forall (up_ok external_functions_sem se) (wrapof_up sel)) ->
  Frontend.Globals.ext_rename_at g (fun ef => In ef (map fst (wrapof_rows sel))).
Proof.
  intros g sel init_run mark_run io_error R MI UP. unfold mi_malloc_selects in MI.
  apply rename_rows; [| exact (wrapof_silent sel)].
  constructor.
  - split; [| split].
    + intros se vargs m t v m' C.
      exact (Bridge.LeanRuntimeHelpers.contract_internal_panic_out_of_memory _ _ _ _ R _ se vargs m t v m' C).
    + intros se vargs m t v m' F. exact (False_ind _ F).
    + intros se se' vargs m t v m' F. exact F.
  - apply Forall_forall. intros r I.
    assert (U : forall se vargs m t v m', external_call (fst r) se vargs m t v m' -> snd r se vargs m t v m')
      by (intros se; exact (up_ok_call se r (proj1 (Forall_forall _ _) (UP se) r I))).
    unfold wrapof_up in I. simpl in I.
    destruct I as [<- | [<- | [<- | [<- | []]]]]; (split; [exact U | split]).
    + exact (Bridge.HelperAlloc.inc_heartbeat_allows _ _ _ _ R).
    + exact (fun _ _ _ _ _ _ _ H => H).
    + exact MI.
    + intros se se' vargs m t v m' O. cbn [snd] in O |- *.
      destruct O as [args sz l m0 m1 b m2 SP AL ST]. econstructor; eassumption.
    + exact (Bridge.HelperBodies.core_field_allows _ _ _ _ R).
    + exact (fun _ _ _ _ _ _ _ H => H).
    + intros se vargs m t v m' F. exact (False_ind _ F).
    + exact (fun _ _ _ _ _ _ _ H => H).
Qed.

(** ** Non-vacuity: one semantics meets every premise *)

(** THE PREMISES ARE SATISFIABLE: one interpretation of the external functions, the helper
    model [LeanRuntimeHelpers.helper_model nil], has CompCert's [extcall_properties] at every
    name and signature ([helper_model_properties]; [ec_determ] among them) and meets every
    premise about the semantics of [wrapof_rows_ok], [wrapof_ext_sim] and [wrapof_rename], at
    the selector [fun _ => Int.zero] (the model's header word) and every [io_error]: the helper
    record at [init_box0] and [mark_scalar] ([helper_model_contracts]), the allocator contract
    [mi_malloc_selects] and the upper bounds [up_ok] of the four rows of [wrapof_up] in every
    environment.  CompCert's lemmas are used from its compiled library. *)
Theorem wrapof_premises_satisfiable :
  exists ES : string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (ES name sg) sg) /\
    (forall io_error, Bridge.LeanRuntimeHelpers.LeanRuntimeHelperContracts
      Bridge.LeanRuntimeHelpers.init_box0 Bridge.LeanRuntimeHelpers.mark_scalar io_error ES) /\
    mi_malloc_selects ES (fun _ => Int.zero) /\
    (forall se, Forall (up_ok ES se) (wrapof_up (fun _ => Int.zero))).
Proof.
  exists (Bridge.LeanRuntimeHelpers.helper_model nil). split; [| split; [| split]].
  - exact (Bridge.LeanRuntimeHelpers.helper_model_properties nil).
  - exact (Bridge.LeanRuntimeHelpers.helper_model_contracts nil).
  - intros se vargs m t v m' O. unfold Bridge.LeanRuntimeHelpers.helper_model.
    rewrite !Bridge.LeanRuntimeContracts.runtime_entry_miss by reflexivity.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit.
    destruct O as [args sz l m0 m1 b m2 SP AL ST]. econstructor; [| exact AL | exact ST].
    unfold hdr_spec in SP. unfold Bridge.LeanRuntimeHelpers.alloc_object_spec.
    destruct args as [|[] [|]]; cbv beta iota in SP |- *; try discriminate SP. exact SP.
  - intros se. apply Forall_forall. intros r I. unfold wrapof_up in I. simpl in I.
    destruct I as [<- | [<- | [<- | [<- | []]]]]; intros vargs m t v m' O;
      unfold Bridge.LeanRuntimeHelpers.helper_model in O;
      rewrite !Bridge.LeanRuntimeContracts.runtime_entry_miss in O by reflexivity.
    + rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in O.
      destruct O as [args m0 v0 F]. unfold Bridge.LeanRuntimeHelpers.void_result in F.
      destruct args as [|a args]; simpl in F; [| discriminate F].
      injection F as E. subst v0. exact eq_refl.
    + rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in O. cbn [snd].
      destruct O as [args sz l m0 m1 b m2 SP AL ST]. econstructor; [| exact AL | exact ST].
      unfold Bridge.LeanRuntimeHelpers.alloc_object_spec in SP. unfold hdr_spec.
      destruct args as [|[] [|]]; cbv beta iota in SP |- *; try discriminate SP. exact SP.
    + rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in O. exact (proj2 (core_iff se vargs m t v m') O).
    + unfold Bridge.LeanRuntimeContracts.lean_runtime_model in O.
      rewrite Bridge.LeanRuntimeContracts.uint_entry_miss in O by reflexivity.
      rewrite !Bridge.LeanRuntimeContracts.runtime_entry_miss in O by reflexivity.
      revert O. match goal with |- context [in_dec ?d ?x ?l] => destruct (in_dec d x l) as [[]|] end.
      exact (fun O => O).
Qed.
