(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Linking commutes with renaming at assembly, up to the order of the definitions (K48 at
    the export theorems)

  AsmRename.v renames the global identifiers of an assembly program ([asm_rename g p]).  Here the
  renaming meets CompCert's linker of assembly programs ([Linking.link_prog], the [Linker_prog]
  instance at [Asm.fundef] and [unit]).  [perm_defs p q]: [q] is [p] up to the order of its
  definitions (a permutation of [prog_defs], the same public names and [main]).
  - [varinit_rn], [fundef_rn], [vardef_rn], [def_rn] and [merge_rn] (every map [g] of
    identifiers, every two definitions): CompCert's linkers of initial data ([link_varinit]),
    function definitions ([link_fundef]), variables ([link_vardef]), global definitions
    ([link_def]) and optional definitions ([link_prog_merge]) commute with the renaming by [g]:
    two renamed definitions link to the renamed link of the two, and do not link where the two
    do not;
  - [defmap_rn] (every bijection and every program): the definition of [asm_rename (fw b) p] at a
    name [y] is the definition of [p] at [bw b y] renamed;
  - [elements_rn] (every bijection and every two trees of definitions): when the second tree at
    every name [y] is the first at [bw b y] renamed, the elements of the second are a
    permutation of the first's elements renamed ([AsmRename.rdef]);
  - [link_rename] (every bijection [b] and every two assembly programs [tm] and [te] that link to
    [tp]): [asm_rename (fw b) tm] and [asm_rename (fw b) te] link to a program [tp'] that is
    [asm_rename (fw b) tp] up to the order of its definitions.  The order may differ:
    [link_prog] lists the definitions of a link as [PTree.elements] does, in an order of the
    names, so [tp'] lists them in the order of the new names and [asm_rename (fw b) tp] in the
    order of the old ones;
  - [ccomp_link_asm] (one program: ccomp's assembly of its export of WrapOfWrap.c linked with
    the allocator model): when CompCert's passes after SimplLocals compile the model to [tm]
    (PREMISES K56), ccomp's Clight compiler compiles [AllocLink.export_named] to [te] (PREMISES
    K57) and [ExportWrapOfWrap.prog] to [te] renamed back to ccomp's identifiers (PREMISES K60;
    the three OPEN), every assembly program that ccomp's Clight compiler gives from
    [ExportWrapOfWrap.prog] links with [tm] renamed the same way, and the linked program is, up
    to the order of its definitions, [asm_rename G tp] for the link [tp] of [tm] and [te], which
    has the behavior [Terminates E0 (Int.repr 7)] and no other under K51 at that bijection [G]
    ([AllocSep.separate_link_asm_behaves_ccomp]).
  Not proved here: that the linked program itself has that behavior.  The order of the
  definitions fixes the numbering of the global blocks ([Genv.globalenv]), so that step needs a
  simulation of [Asm.semantics] through a permutation of the global blocks (a memory
  injection). *)
From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps Errors AST Integers Linking Events Smallstep Behaviors.
From compcert Require Asm Compiler.
Require Frontend.Globals Frontend.Temps Frontend.Locals.
Require HelperExports.ExportWrapOfWrap.
Require Bridge.AllocModelC Bridge.AllocLink Bridge.ClightBackendSemantics Bridge.AsmRename.
Require Bridge.AllocSep.
Import ListNotations.

Local Transparent Linker_prog Linker_def Linker_fundef Linker_vardef Linker_varinit Linker_unit.

(** [q] is [p] up to the order of its definitions: a permutation of [p]'s definitions, and
    [p]'s public names and [main]. *)
Record perm_defs (p q : Asm.program) : Prop := {
  pd_defs : Permutation (prog_defs p) (prog_defs q);
  pd_public : prog_public p = prog_public q;
  pd_main : prog_main p = prog_main q }.

(** ** The linkers of definitions commute with the renaming *)

Section RN.
Variable g : ident -> ident.

(** Initial data, every two lists: the renamed lists link to the renamed link. *)
Lemma varinit_rn (i1 i2 : list init_data) :
  link_varinit (map (Frontend.Globals.ri g) i1) (map (Frontend.Globals.ri g) i2) =
  option_map (map (Frontend.Globals.ri g)) (link_varinit i1 i2).
Proof.
  unfold link_varinit.
  destruct i1 as [|[] [|]]; (destruct i2 as [|[] [|]];
    cbn [map Frontend.Globals.ri classify_init option_map init_data_list_size init_data_size];
    rewrite ?Frontend.Globals.ri_size, ?Frontend.Globals.ri_list_size;
    repeat match goal with |- context [zeq ?x ?y] => destruct (zeq x y) end; reflexivity).
Qed.

(** Function definitions, every two: an internal function is renamed, an external one kept. *)
Lemma fundef_rn (f1 f2 : Asm.fundef) :
  link_fundef (Bridge.AsmRename.rfd g f1) (Bridge.AsmRename.rfd g f2) =
  option_map (Bridge.AsmRename.rfd g) (link_fundef f1 f2).
Proof.
  destruct f1 as [fn1|ef1], f2 as [fn2|ef2]; cbn [link_fundef Bridge.AsmRename.rfd].
  - reflexivity.
  - destruct ef2; reflexivity.
  - destruct ef1; reflexivity.
  - destruct (external_function_eq ef1 ef2); reflexivity.
Qed.

(** Variables, every two: the initial data are renamed, the other fields kept. *)
Lemma vardef_rn (v1 v2 : globvar unit) :
  link_vardef (Bridge.AsmRename.rvar g v1) (Bridge.AsmRename.rvar g v2) =
  option_map (Bridge.AsmRename.rvar g) (link_vardef v1 v2).
Proof.
  destruct v1 as [i1 l1 r1 o1], v2 as [i2 l2 r2 o2].
  unfold link_vardef, Bridge.AsmRename.rvar, Frontend.Globals.rvar; cbn [gvar_info gvar_init gvar_readonly gvar_volatile].
  destruct (link i1 i2) as [info|]; [|reflexivity].
  change (link (map (Frontend.Globals.ri g) l1) (map (Frontend.Globals.ri g) l2))
    with (link_varinit (map (Frontend.Globals.ri g) l1) (map (Frontend.Globals.ri g) l2)).
  change (link l1 l2) with (link_varinit l1 l2).
  rewrite varinit_rn. destruct (link_varinit l1 l2) as [i|]; [|reflexivity].
  cbn [option_map]. destruct (eqb r1 r2 && eqb o1 o2); reflexivity.
Qed.

(** Global definitions, every two. *)
Lemma def_rn (d1 d2 : globdef Asm.fundef unit) :
  link (Bridge.AsmRename.rgd g d1) (Bridge.AsmRename.rgd g d2) =
  option_map (Bridge.AsmRename.rgd g) (link d1 d2).
Proof.
  change (link (Bridge.AsmRename.rgd g d1) (Bridge.AsmRename.rgd g d2))
    with (link_def (Bridge.AsmRename.rgd g d1) (Bridge.AsmRename.rgd g d2)).
  change (link d1 d2) with (link_def d1 d2).
  destruct d1 as [f1|v1], d2 as [f2|v2]; cbn [link_def Bridge.AsmRename.rgd Frontend.Globals.rgd_of]; try reflexivity.
  - change (link (Bridge.AsmRename.rfd g f1) (Bridge.AsmRename.rfd g f2))
      with (link_fundef (Bridge.AsmRename.rfd g f1) (Bridge.AsmRename.rfd g f2)).
    change (link f1 f2) with (link_fundef f1 f2).
    rewrite fundef_rn. destruct (link_fundef f1 f2); reflexivity.
  - change (link (Frontend.Globals.rvar g v1) (Frontend.Globals.rvar g v2))
      with (link_vardef (Bridge.AsmRename.rvar g v1) (Bridge.AsmRename.rvar g v2)).
    change (link v1 v2) with (link_vardef v1 v2).
    rewrite vardef_rn. destruct (link_vardef v1 v2); reflexivity.
Qed.

(** Optional definitions ([link_prog_merge], the definition of a link at one name), every two. *)
Lemma merge_rn (o1 o2 : option (globdef Asm.fundef unit)) :
  link_prog_merge (option_map (Bridge.AsmRename.rgd g) o1) (option_map (Bridge.AsmRename.rgd g) o2) =
  option_map (Bridge.AsmRename.rgd g) (link_prog_merge o1 o2).
Proof. destruct o1, o2; cbn [link_prog_merge option_map]; [apply def_rn|reflexivity..]. Qed.

End RN.

(** ** The definitions of a renamed program *)

Section B.
Variable b : Frontend.Globals.bij.
Local Notation g := (Frontend.Globals.fw b).
Local Notation h := (Frontend.Globals.bw b).


(** The definition of [asm_rename (fw b) p] at [y] is [p]'s at [bw b y] renamed, every program. *)
Lemma defmap_rn (p : Asm.program) y :
  (prog_defmap (Bridge.AsmRename.asm_rename g p)) ! y =
  option_map (Bridge.AsmRename.rgd g) ((prog_defmap p) ! (h y)).
Proof.
  unfold prog_defmap, Bridge.AsmRename.asm_rename; cbn [prog_defs].
  unfold PTree_Properties.of_list. cbv zeta.
  assert (REC : forall l (m m' : PTree.t (globdef Asm.fundef unit)),
    (forall z, m' ! z = option_map (Bridge.AsmRename.rgd g) (m ! (h z))) ->
    forall z, (fold_left (fun (m : PTree.t (globdef Asm.fundef unit)) (k_v : ident * globdef Asm.fundef unit) =>
                   PTree.set (fst k_v) (snd k_v) m) (map (Bridge.AsmRename.rdef g) l) m') ! z =
              option_map (Bridge.AsmRename.rgd g)
                ((fold_left (fun (m : PTree.t (globdef Asm.fundef unit)) (k_v : ident * globdef Asm.fundef unit) =>
                   PTree.set (fst k_v) (snd k_v) m) l m) ! (h z))).
  { induction l as [|[x d] l IH]; intros m m' E; [exact E|].
    cbn [map fold_left]. apply IH. intros z. unfold Bridge.AsmRename.rdef; cbn [fst snd].
    rewrite !PTree.gsspec. destruct (peq z (g x)) as [->|N].
    - rewrite Frontend.Globals.bw_fw, peq_true. reflexivity.
    - rewrite peq_false; [apply E|]. intros F. apply N. rewrite <- F, Frontend.Globals.fw_bw. reflexivity. }
  apply REC. intros z. rewrite !PTree.gempty. reflexivity.
Qed.

(** When the tree [m'] at every name [y] is [m] at [bw b y] renamed, the elements of [m'] are a
    permutation of [m]'s elements renamed, every two trees. *)
Lemma elements_rn (m m' : PTree.t (globdef Asm.fundef unit)) :
  (forall y, m' ! y = option_map (Bridge.AsmRename.rgd g) (m ! (h y))) ->
  Permutation (PTree.elements m') (map (Bridge.AsmRename.rdef g) (PTree.elements m)).
Proof.
  intros E. apply NoDup_Permutation.
  - apply Frontend.Locals.nodup_fst, PTree.elements_keys_norepet.
  - apply Frontend.Locals.nodup_fst.
    assert (N : list_norepet (map g (map fst (PTree.elements m)))).
    { apply list_map_norepet; [apply PTree.elements_keys_norepet|].
      intros x y _ _ D F. apply D. exact (Frontend.Globals.inj_g _ _ (Frontend.Globals.bw_fw b) _ _ F). }
    (* The keys of [PTree.elements] are at [positive]; [rdef]'s names are at [ident]. *)
    change (list_norepet (map (@fst ident (globdef Asm.fundef unit))
      (map (Bridge.AsmRename.rdef g) (PTree.elements m)))).
    rewrite map_map. rewrite map_map in N. exact N.
  - intros [y v]. split.
    + intros I. apply Frontend.Globals.get_of_elements in I. rewrite E in I.
      destruct (m ! (h y)) as [d|] eqn:D; [|discriminate]. cbn [option_map] in I. injection I as <-.
      apply in_map_iff. exists (h y, d). split.
      * unfold Bridge.AsmRename.rdef; cbn [fst snd]. rewrite Frontend.Globals.fw_bw. reflexivity.
      * apply PTree.elements_correct. exact D.
    + intros I. apply in_map_iff in I as ([x d] & F & I).
      unfold Bridge.AsmRename.rdef in F; cbn [fst snd] in F.
      injection F as <- <-. apply PTree.elements_correct.
      rewrite E, Frontend.Globals.bw_fw, (Frontend.Globals.get_of_elements _ _ _ I). reflexivity.
Qed.

(** ** The link of renamed units *)

(** For every bijection [b] and every two assembly programs [tm] and [te] that link to [tp]: the
    units renamed by [fw b] link to a program that is [asm_rename (fw b) tp] up to the order of
    its definitions. *)
Theorem link_rename (tm te tp : Asm.program) :
  link tm te = Some tp ->
  exists tp', link (Bridge.AsmRename.asm_rename g tm) (Bridge.AsmRename.asm_rename g te) = Some tp' /\
    perm_defs tp' (Bridge.AsmRename.asm_rename g tp).
Proof.
  intros L. change (link tm te) with (link_prog tm te) in L.
  destruct (link_prog_inv tm te tp L) as (EM & C & ->).
  eexists. split.
  - change (link (Bridge.AsmRename.asm_rename g tm) (Bridge.AsmRename.asm_rename g te))
      with (link_prog (Bridge.AsmRename.asm_rename g tm) (Bridge.AsmRename.asm_rename g te)).
    apply link_prog_succeeds.
    + cbn [Bridge.AsmRename.asm_rename prog_main]. rewrite EM. reflexivity.
    + intros id gd1 gd2 D1 D2. rewrite defmap_rn in D1, D2.
      destruct ((prog_defmap tm) ! (h id)) as [d1|] eqn:E1; [|discriminate].
      destruct ((prog_defmap te) ! (h id)) as [d2|] eqn:E2; [|discriminate].
      cbn [option_map] in D1, D2. injection D1 as <-. injection D2 as <-.
      destruct (C (h id) d1 d2 E1 E2) as (P1 & P2 & gd & LG).
      cbn [Bridge.AsmRename.asm_rename prog_public].
      rewrite <- (Frontend.Globals.fw_bw b id).
      split; [apply in_map; exact P1|]. split; [apply in_map; exact P2|].
      rewrite def_rn, LG. cbn [option_map]. discriminate.
  - constructor.
    + apply elements_rn. intros y. rewrite !PTree.gcombine by reflexivity.
      rewrite !defmap_rn. apply merge_rn.
    + cbn [prog_public Bridge.AsmRename.asm_rename]. symmetry. apply map_app.
    + reflexivity.
Qed.

End B.

(** ** Ccomp's assembly of the export linked with the model *)

(** ONE PROGRAM, CCOMP'S ASSEMBLY OF THE EXPORT: when CompCert's passes after SimplLocals compile
    the model to [tm] (PREMISES K56, OPEN), ccomp's Clight compiler compiles
    [AllocLink.export_named] to [te] (PREMISES K57, OPEN) and ccomp's export of WrapOfWrap.c,
    [ExportWrapOfWrap.prog], to [te] renamed back to ccomp's identifiers by [G], the bijection
    of [AllocLink.export_back_pairs] (PREMISES K60, OPEN), and under K51 at [G]: every assembly
    program [ta] that ccomp's Clight compiler gives from [ExportWrapOfWrap.prog] links with [tm]
    renamed by [G] to a program [tp'] that is, up to the order of its definitions,
    [asm_rename G tp] for a link [tp] of [tm] and [te], and [asm_rename G tp] has the behavior
    [Terminates E0 (Int.repr 7)] and no other ([AllocSep.separate_link_asm_behaves_ccomp] and
    [link_rename]).  The behavior of [tp'] itself is not proved here. *)
Theorem ccomp_link_asm (tm te : Asm.program) :
  Bridge.ClightBackendSemantics.back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program Bridge.AllocLink.export_named = OK te ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog =
    OK (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) te) ->
  Frontend.Globals.ext_rename
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) ->
  forall ta, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK ta ->
  exists tp tp', link (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tm) ta = Some tp' /\
    perm_defs tp' (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tp) /\
    program_behaves (Asm.semantics (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tp))
      (Terminates E0 (Int.repr 7)) /\
    (forall beh, program_behaves (Asm.semantics (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tp)) beh ->
       beh = Terminates E0 (Int.repr 7)).
Proof.
  intros Bm Te Ta X ta Ta'.
  (* Not [injection]: at this equation it ran over 420 s. *)
  pose proof (eq_trans (eq_sym Ta') Ta) as E. clear Ta Ta'.
  apply (f_equal (fun r : res Asm.program => match r with OK x => x | Error _ => ta end)) in E.
  cbv beta iota in E. subst ta.
  destruct (Bridge.AllocSep.separate_link_asm_behaves_ccomp tm te Bm Te X) as (tp & L & Bh & U).
  clear X. revert Bh U.
  (* The name table as a variable [m]: no conversion below computes [Temps.sw_build]. *)
  generalize Bridge.AllocLink.export_back_pairs as m. intros m Bh U.
  destruct (link_rename (Frontend.Globals.sw_bij (Frontend.Temps.sw_build m nil)) tm te tp L)
    as (tp' & L' & P).
  exists tp, tp'. exact (conj L' (conj P (conj Bh U))).
Qed.
