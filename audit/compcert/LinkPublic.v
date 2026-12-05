(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Public symbols at a link: no CompCert [forward_simulation] across a public name

  The obstruction behind AllocLink.v's [layout_no_fsim], at every model program, so that it
  applies alike to the allocator model (AllocLink.v) and to the first form of the model in
  frozen/ (frozen/AllocLinkFalse.v).
  - [no_fsim_public]: two semantics that differ at one public symbol have no CompCert
    [forward_simulation] from the first to the second (its field [fsim_public_preserved]; every
    pair of semantics).
  - [sem_K_public]: the public symbols of [SemK.sem_K KT fe p] are [Public.pub_b p] (every table,
    entry and program); [pub_b_ext]: [CallsAdmitted.ext_prog] keeps them (every table and
    program).
  - [pub_b_link]: a name that is public and defined in a program [mp] is public and defined in
    every link of [mp] with a program ([Linking.link] at [Ctypes.Linker_program]: [linkorder]
    keeps the public names and the definitions; every [mp], [tp] and name).
  - [link_no_fsim]: at every link [p] of every program [mp] with every program [tp], a name
    that is public and defined in [mp] but not in [tp] ([Public.pub_b tp id = false]) leaves no
    CompCert [forward_simulation] from [SemK.sem_K KT1 fe1 tp] to
    [SemK.sem_K KT2 fe2 (CallsAdmitted.ext_prog t p)], at every table [t] of [ext_prog], every
    contract tables [KT1], [KT2] and every entries [fe1], [fe2].  It says nothing about a
    simulation without a public-symbol field, such as
    [BackendCertificateSemantics.lean_forward_simulation].
  - [link_no_inject]: in the same situation no memory injection [j]
    gives CompCert's [Events.symbols_inject j] from [tp]'s global environment to that of
    [CallsAdmitted.ext_prog t p] (its first clause asks the two to have the same public
    symbols; every [mp], [tp], [p], name, table [t] and [j]).  So a simulation under
    [Mem.inject] from [tp] to [ext_prog t p] cannot take an external call's step through
    [ec_mem_inject] of [external_functions_properties] at those two symbol environments, which
    asks for [symbols_inject]. *)
From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
Require Bridge.SemK Bridge.CallsAdmitted Frontend.Public.

Lemma no_fsim_public: forall (L1 L2: Smallstep.semantics) id,
  Senv.public_symbol (symbolenv L1) id = false -> Senv.public_symbol (symbolenv L2) id = true ->
  ~ forward_simulation L1 L2.
Proof.
  intros L1 L2 id P1 P2 F. destruct F as [index order match_states props].
  rewrite (fsim_public_preserved props id), P1 in P2. discriminate P2.
Qed.

Lemma sem_K_public: forall KT fe p id,
  Senv.public_symbol (symbolenv (Bridge.SemK.sem_K KT fe p)) id = Frontend.Public.pub_b p id.
Proof. intros KT fe p id. exact (Frontend.Public.pub_b_spec p id). Qed.

Lemma pub_b_ext: forall t p id,
  Frontend.Public.pub_b (Bridge.CallsAdmitted.ext_prog t p) id = Frontend.Public.pub_b p id.
Proof.
  intros t p id. unfold Frontend.Public.pub_b, Bridge.CallsAdmitted.ext_prog.
  cbn [prog_public prog_defs]. f_equal.
  induction (prog_defs p) as [|[i g] l IH]; [reflexivity|].
  cbn [map existsb]. rewrite IH. unfold Bridge.CallsAdmitted.ext_def. cbn [fst].
  destruct (Bridge.CallsAdmitted.ext_find t i); reflexivity.
Qed.

Lemma pub_b_link: forall (mp tp p: Clight.program) id, link mp tp = Some p ->
  Frontend.Public.pub_b mp id = true -> Frontend.Public.pub_b p id = true.
Proof.
  intros mp tp p id L P.
  unfold Frontend.Public.pub_b in P. apply andb_prop in P. destruct P as [P1 P2].
  destruct (proj1 (link_linkorder _ _ _ L)) as [LO _].
  apply existsb_exists in P2. destruct P2 as ([i g] & IN & E). cbn [fst] in E.
  apply Pos.eqb_eq in E. subst i.
  assert (D: exists gd, (prog_defmap (program_of_program mp)) ! id = Some gd).
  { apply prog_defmap_dom. unfold prog_defs_names.
    change (AST.prog_defs (program_of_program mp)) with (prog_defs mp).
    exact (in_map fst _ _ IN). }
  destruct D as [gd D].
  destruct (prog_defmap_linkorder _ _ _ _ LO D) as (gd2 & D2 & _).
  destruct LO as (_ & INC & _).
  unfold Frontend.Public.pub_b. apply andb_true_intro. split.
  - apply Frontend.Public.existsb_eqb_in. apply INC. apply Frontend.Public.existsb_eqb_in. exact P1.
  - apply existsb_exists. exists (id, gd2). split; [|exact (Pos.eqb_refl _)].
    change (prog_defs p) with (AST.prog_defs (program_of_program p)). apply in_prog_defmap. exact D2.
Qed.

Theorem link_no_fsim: forall (mp tp p: Clight.program) id t KT1 fe1 KT2 fe2, link mp tp = Some p ->
  Frontend.Public.pub_b mp id = true -> Frontend.Public.pub_b tp id = false ->
  ~ forward_simulation (Bridge.SemK.sem_K KT1 fe1 tp)
      (Bridge.SemK.sem_K KT2 fe2 (Bridge.CallsAdmitted.ext_prog t p)).
Proof.
  intros mp tp p id t KT1 fe1 KT2 fe2 L PM PT. apply (no_fsim_public _ _ id).
  - rewrite sem_K_public. exact PT.
  - rewrite sem_K_public, pub_b_ext. exact (pub_b_link mp tp p id L PM).
Qed.

Theorem link_no_inject: forall (mp tp p: Clight.program) id t j, link mp tp = Some p ->
  Frontend.Public.pub_b mp id = true -> Frontend.Public.pub_b tp id = false ->
  ~ Events.symbols_inject j (Clight.globalenv tp) (Clight.globalenv (Bridge.CallsAdmitted.ext_prog t p)).
Proof.
  intros mp tp p id t j L PM PT SI. unfold Events.symbols_inject in SI. destruct SI as (PS & _).
  specialize (PS id).
  change (Genv.public_symbol (Genv.globalenv (Bridge.CallsAdmitted.ext_prog t p)) id =
    Genv.public_symbol (Genv.globalenv tp) id) in PS.
  rewrite (Frontend.Public.pub_b_spec tp id), (Frontend.Public.pub_b_spec (Bridge.CallsAdmitted.ext_prog t p) id),
    pub_b_ext, (pub_b_link mp tp p id L PM), PT in PS.
  discriminate PS.
Qed.
