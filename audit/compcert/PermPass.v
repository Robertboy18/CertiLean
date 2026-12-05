(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The External definitions of CompCert's output (K61 route (a))

  K61 asks for Events.v's [extcall_properties] and PermExt.v's [ext_zero] at the external functions
  [prog_efs tp'] of the linked assembly program (PermProg.v's [ext_ok], [ext_ok_iff]). An external
  function of an assembly program is that of an External definition or that of a builtin
  instruction of an internal function (PermAsm.v's [prog_efs]; here [prog_efs_split]). This file
  gives the External definitions half, for EVERY PROGRAM that CompCert 3.18 compiles:
  - [defs_ext E p]: the values [E f] at the function definitions [f] of [p], in order;
    [fd_ext] and [clight_fd_ext]: the external function of an External definition (CompCert's
    back-end languages, Clight).
  - [match_gen_ext]: EVERY PASS stated by Linking's [match_program_gen], every two programs: when
    each output function's values are among its source function's, the output program's values
    are among the source program's; [match_program_ext] for [match_program];
    [match_program_fd_ext]: the External definitions of such a pass's output are the source's
    when an External output function comes from the same External function;
    [transf_partial_external], [transf_external]: AST.v's [transf_partial_fundef] and
    [transf_fundef] give that.
  - One lemma per pass, at the pass's own relation [match_prog] (every two programs it relates):
    SimplLocals, then the 19 passes of ClightBackendSemantics.v's [back_passes] from Cshmgen to
    Asmgen ([unusedglob_ext]: Unusedglob keeps a subset of the definitions; [match_if_ext]: an
    optional pass, [Compiler.match_if]).
  - [back_ext]: [ClightBackendSemantics.match_back p2 tp] (every two programs): every External
    definition's function of [tp] is one of [p2]'s.
  - [transf_clight_ext]: EVERY Clight program [p] and every [tp] with CompCert's own premise
    [Compiler.transf_clight_program p = OK tp]: the same from [p] ([clight_defs_ext p]: those of [p]'s
    External definitions). [transf_clight_efs]: so every
    external function of [tp] is one of [p]'s External definitions or that of a builtin
    instruction of an internal function of [tp].
  - The link of two compiled programs, as AsmRenameLink.v's [ccomp_link_asm] builds its [tp'] from
    [link (asm_rename G tm) ta]: [prog_efs_rename] (EVERY program and renaming: AsmRename.v's
    [asm_rename] keeps every external function), [link_efs] (EVERY two programs and their link: each
    external function of the link is one of the two programs'), [link_back_efs] (EVERY [pm], [pe],
    renaming [g] and [tm], [ta], [tp] with [ClightBackendSemantics.back_program pm = OK tm],
    [Compiler.transf_clight_program pe = OK ta] and [link (asm_rename g tm) ta = Some tp]: each
    external function of [tp] is one of [pm]'s or [pe]'s External definitions or that of a builtin
    instruction of an internal function of [tm] or [ta]) and [link_back_pairs] (the same for each
    pair of PermProg.v's [prog_names tp] and [prog_asms tp]).
  - ONE EXAMPLE, the two Clight programs of [ccomp_link_asm], [AllocModelC.prog] and
    [ExportWrapOfWrap.prog]: [ccomp_ext_pairs] (a computation) gives the 40 names
    [ccomp_ext_names] of the pairs of their External definitions and no [EF_inline_asm];
    [ccomp_link_pairs]: so each pair of the link [tp'] has one of these names or is that of a
    builtin instruction of an internal function of [tm] or [ta] (EVERY renaming and every [tm],
    [ta] that CompCert gives).
  - Which side of the link defines a name: [dkind K p id] (whether [id] is an
    internal or an External function definition of [p], and that External's function);
    [kind_le K1 K2 p1 p2] ([p2] has [p1]'s public names, and each name is the same kind of
    function in both or none in [p2] and not public); [match_gen_kind] (EVERY PASS stated by
    [match_program_gen] whose function relation keeps the kind), one [*_kind] lemma per pass at
    its own [match_prog], [back_kind] (EVERY [match_back]), [back_program_kind] and
    [transf_clight_kind] (EVERY program CompCert compiles); [link_fun] (EVERY two programs and
    their link: each function definition of the link is the left side's, or the right side's
    and, when it is External, the left side defines nothing at that name).
  - [model_check L pm pe ns] (a boolean): the name of each External definition of [pe] whose
    function has a name in [ns] is, renamed back by [sw_inv L], a public internal function of
    [pm], and no External definition of [pm] has a name in [ns];
    [link_model_pairs] (EVERY [L], [pm], [pe], [ns] with [model_check L pm pe ns = true] and every
    [tm], [ta], [tp] with [back_program pm = OK tm], [transf_clight_program pe = OK ta] and
    [link (asm_rename (sw_app L) tm) ta = Some tp]): each pair of [prog_names tp] is a pair of
    [pm]'s or [pe]'s External definitions whose name is not in [ns], or one of a builtin
    instruction of an internal function of [tm] or [ta].
  - ONE EXAMPLE at [ccomp_link_asm]'s renaming and programs: [ccomp_model_check] (a computation,
    with [ns] the 3 names [ccomp_model_names] that the model defines: [mi_malloc],
    [lean_inc_heartbeat], [lean_alloc_small_object_core]) and [ccomp_link_names]: each pair of the
    link [tp'] has one of the 37 names [ccomp_names37] (clightgen's 30 standard declarations and 7
    Lean-runtime [EF_external]s) or is that of a builtin instruction of an internal function of
    [tm] or [ta] (EVERY [tm], [ta] that CompCert gives).
  The builtin-instruction half is not given by the passes' relations as stated here: Allocation's
  [regalloc] and Linearize's [enumerate_aux] are Parameters (OCaml oracles) whose validators check
  the LTL blocks at the nodes of the RTL code and the reachable nodes only (backend/Allocation.v
  and backend/Linearize.v): [alloc_check_dead] (two LTL functions that differ
  only at a node of no RTL instruction but the entry get the same validator answer, OK or not) and
  [alloc_gap] (its premises at ONE EXAMPLE, whose RTL function fails type checking: [gap_rtl_rejected])
  show no allocation that Allocation accepts with such a block, nor that [regalloc] gives one or that
  one reaches [tp] (and no Rocq proof can give an accepted one: Allocation's solver is sealed,
  [gap_rtl_rejected]). K61 at [tp'] (end of file): [builtins_in], [ccomp_link_ext_ok].
  No axiom of Events.v is used; the theorems about [Compiler.transf_clight_program] use CompCert's
  Parameters of the compiler (frontend/compiler-statement.txt). *)

From compcert Require Import Coqlib Maps Errors AST Linking.
From compcert Require Ctypes Clight Csharpminor Cminor CminorSel RTL LTL Linear Mach Asm Compiler.
From compcert Require SimplLocalsproof Cshmgenproof Cminorgenproof Selectionproof RTLgenproof.
From compcert Require Tailcallproof Inliningproof Renumberproof Constpropproof CSEproof Deadcodeproof.
From compcert Require Unusedglobproof Allocproof Tunnelingproof Linearizeproof CleanupLabelsproof.
From compcert Require Debugvarproof Stackingproof Asmgenproof.
Require Bridge.ClightBackendSemantics.
Require Import Bridge.PermAsm.

(** The values [E f] at the function definitions [f] of [p], in order. *)
Definition defs_ext {F V X : Type} (E : F -> list X) (p : AST.program F V) : list X :=
  flat_map (fun d : ident * globdef F V => match snd d with Gfun f => E f | Gvar _ => nil end) (prog_defs p).

(** The external function of an External definition, in CompCert's back-end languages. *)
Definition fd_ext {F : Type} (fd : AST.fundef F) : list external_function :=
  match fd with External ef => ef :: nil | Internal _ => nil end.

(** The same in Clight. *)
Definition clight_fd_ext (fd : Clight.fundef) : list external_function :=
  match fd with Ctypes.External ef _ _ _ => ef :: nil | Ctypes.Internal _ => nil end.

(** Those of a Clight program's External definitions, in order. *)
Definition clight_defs_ext (p : Clight.program) : list external_function :=
  defs_ext clight_fd_ext (Ctypes.program_of_program p).

(** EVERY PASS stated by [match_program_gen]: when each output function's values are among its
    source function's, the output program's values are among the source program's. *)
Lemma match_gen_ext {C F1 V1 F2 V2 X : Type} {LC : Linker C} {LF : Linker F1} {LV : Linker V1}
    (mf : C -> F1 -> F2 -> Prop) (mv : V1 -> V2 -> Prop) (E1 : F1 -> list X) (E2 : F2 -> list X)
    (ctx : C) (p1 : AST.program F1 V1) (p2 : AST.program F2 V2) :
  (forall c f1 f2 x, mf c f1 f2 -> In x (E2 f2) -> In x (E1 f1)) ->
  match_program_gen mf mv ctx p1 p2 ->
  forall x, In x (defs_ext E2 p2) -> In x (defs_ext E1 p1).
Proof.
  intros H [M _]. unfold defs_ext. revert M.
  generalize (prog_defs p1) (prog_defs p2). intros l1 l2 M.
  induction M as [|[i1 g1] l1 [i2 g2] l2 [_ G] _ IH]; simpl; intros x IN; [contradiction|].
  apply in_app_or in IN. apply in_or_app. destruct IN as [IN|IN]; [left|right; auto].
  simpl in G. inv G; simpl in IN |- *; [eapply H; eauto | contradiction].
Qed.

(** The same for [match_program]: SimplLocals and 17 of the 19 passes from Cshmgen on. *)
Corollary match_program_ext {F1 V1 F2 V2 X : Type} {LF : Linker F1} {LV : Linker V1}
    (mf : AST.program F1 V1 -> F1 -> F2 -> Prop) (mv : V1 -> V2 -> Prop)
    (E1 : F1 -> list X) (E2 : F2 -> list X) (p1 : AST.program F1 V1) (p2 : AST.program F2 V2) :
  (forall c f1 f2 x, mf c f1 f2 -> In x (E2 f2) -> In x (E1 f1)) ->
  match_program mf mv p1 p2 -> forall x, In x (defs_ext E2 p2) -> In x (defs_ext E1 p1).
Proof. intros H M. exact (match_gen_ext mf mv E1 E2 p1 p1 p2 H M). Qed.

(** At [transf_partial_fundef] (the External case of most passes): an [External ef] output comes
    from [External ef]. Every function transformation. *)
Lemma transf_partial_external {A B : Type} (tf : A -> Errors.res B) (f : AST.fundef A) ef :
  transf_partial_fundef tf f = Errors.OK (External ef) -> f = External ef.
Proof. destruct f; simpl; [destruct (tf a); simpl; discriminate | congruence]. Qed.

(** The same at [transf_fundef]. *)
Lemma transf_external {A B : Type} (tf : A -> B) (f : AST.fundef A) ef :
  transf_fundef tf f = External ef -> f = External ef.
Proof. destruct f; simpl; [discriminate | congruence]. Qed.

(** EVERY PASS stated by [match_program] between two back-end languages whose External output
    functions come from the same External functions: the External definitions of the output are
    among the source's. *)
Lemma match_program_fd_ext {F1 V1 F2 V2 : Type} {LF : Linker (AST.fundef F1)} {LV : Linker V1}
    (mf : AST.program (AST.fundef F1) V1 -> AST.fundef F1 -> AST.fundef F2 -> Prop)
    (mv : V1 -> V2 -> Prop) (p1 : AST.program (AST.fundef F1) V1) (p2 : AST.program (AST.fundef F2) V2) :
  (forall c f1 ef, mf c f1 (External ef) -> f1 = External ef) ->
  match_program mf mv p1 p2 -> forall ef, In ef (defs_ext fd_ext p2) -> In ef (defs_ext fd_ext p1).
Proof.
  intros H M. refine (match_program_ext mf mv fd_ext fd_ext p1 p2 _ M).
  intros c f1 f2 x MF IN. destruct f2 as [f2|ef]; simpl in IN; [contradiction|].
  rewrite (H c f1 ef MF). exact IN.
Qed.

(** An optional pass ([Compiler.match_if]): the pass's fact, or the same program. *)
Lemma match_if_ext {F V : Type} (E : F -> list external_function) (flag : unit -> bool)
    (R : AST.program F V -> AST.program F V -> Prop) (p1 p2 : AST.program F V) :
  (forall q1 q2, R q1 q2 -> forall ef, In ef (defs_ext E q2) -> In ef (defs_ext E q1)) ->
  Compiler.match_if flag R p1 p2 -> forall ef, In ef (defs_ext E p2) -> In ef (defs_ext E p1).
Proof. unfold Compiler.match_if. destruct (flag tt); [intros H M; exact (H _ _ M) | intros _ <-; auto]. Qed.

(** ** The passes, each at its own relation: every two programs it relates *)

Lemma simpllocals_ext (p tp : Clight.program) : SimplLocalsproof.match_prog p tp ->
  forall ef, In ef (clight_defs_ext tp) -> In ef (clight_defs_ext p).
Proof.
  intros [M _] ef IN. unfold clight_defs_ext in *.
  refine (match_program_ext _ _ clight_fd_ext clight_fd_ext _ _ _ M ef IN).
  intros c f1 f2 x H E. cbv beta in H. destruct f2 as [f2|ef2 targs2 tres2 cc2]; simpl in E; [contradiction|].
  destruct f1 as [f1|ef1 targs1 tres1 cc1]; simpl in H.
  - destruct (SimplLocals.transf_function f1); simpl in H; discriminate.
  - inv H. exact E.
Qed.

Lemma cshmgen_ext (p : Clight.program) (tp : Csharpminor.program) : Cshmgenproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (clight_defs_ext p).
Proof.
  intros M ef IN. unfold Cshmgenproof.match_prog in M. unfold clight_defs_ext.
  refine (match_gen_ext _ _ clight_fd_ext fd_ext _ _ _ _ M ef IN).
  intros c f1 f2 x MF E. inv MF; simpl in E |- *; [contradiction | exact E].
Qed.

Lemma cminorgen_ext (p : Csharpminor.program) (tp : Cminor.program) : Cminorgenproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Cminorgenproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Cminorgen.transl_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma selection_ext (p : Cminor.program) (tp : CminorSel.program) : Selectionproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Selectionproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 (hf & _ & H). unfold Selection.sel_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma rtlgen_ext (p : CminorSel.program) (tp : RTL.program) : RTLgenproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold RTLgenproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold RTLgen.transl_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma tailcall_ext (p tp : RTL.program) : Tailcallproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Tailcallproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Tailcall.transf_fundef in H. exact (transf_external _ _ _ (eq_sym H)).
Qed.

Lemma inlining_ext (p tp : RTL.program) : Inliningproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Inliningproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Inlining.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma renumber_ext (p tp : RTL.program) : Renumberproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Renumberproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Renumber.transf_fundef in H. exact (transf_external _ _ _ (eq_sym H)).
Qed.

Lemma constprop_ext (p tp : RTL.program) : Constpropproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Constpropproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Constprop.transf_fundef in H. exact (transf_external _ _ _ (eq_sym H)).
Qed.

Lemma cse_ext (p tp : RTL.program) : CSEproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold CSEproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold CSE.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma deadcode_ext (p tp : RTL.program) : Deadcodeproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Deadcodeproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Deadcode.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

(** Unusedglob keeps a subset of the definitions ([match_prog_def], [match_prog_unique]): every
    function value of its output is one of its source's. *)
Lemma unusedglob_ext {X : Type} (E : RTL.fundef -> list X) (p tp : RTL.program) :
  Unusedglobproof.match_prog p tp -> forall x, In x (defs_ext E tp) -> In x (defs_ext E p).
Proof.
  intros (u & _ & M) x IN. unfold defs_ext in *. apply in_flat_map in IN.
  destruct IN as ([id gd] & D & IN). apply in_flat_map. exists (id, gd). split; [|exact IN].
  apply in_prog_defmap. pose proof (Unusedglobproof.match_prog_def _ _ _ M id) as G.
  assert (Q : (prog_defmap tp)!id = Some gd).
  { apply prog_defmap_norepet; [exact (Unusedglobproof.match_prog_unique _ _ _ M) | exact D]. }
  rewrite Q in G. match type of G with context [if ?b then _ else _] => destruct b end; congruence.
Qed.

Lemma allocation_ext (p : RTL.program) (tp : LTL.program) : Allocproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Allocproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Allocation.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma tunneling_ext (p tp : LTL.program) : Tunnelingproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Tunnelingproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Tunneling.tunnel_fundef in H. exact (transf_external _ _ _ (eq_sym H)).
Qed.

Lemma linearize_ext (p : LTL.program) (tp : Linear.program) : Linearizeproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Linearizeproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Linearize.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma cleanuplabels_ext (p tp : Linear.program) : CleanupLabelsproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold CleanupLabelsproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold CleanupLabels.transf_fundef in H. exact (transf_external _ _ _ (eq_sym H)).
Qed.

Lemma debugvar_ext (p tp : Linear.program) : Debugvarproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Debugvarproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Debugvar.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma stacking_ext (p : Linear.program) (tp : Mach.program) : Stackingproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Stackingproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Stacking.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

Lemma asmgen_ext (p : Mach.program) (tp : Asm.program) : Asmgenproof.match_prog p tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (defs_ext fd_ext p).
Proof.
  intros M ef IN. unfold Asmgenproof.match_prog in M. refine (match_program_fd_ext _ _ _ _ _ M ef IN).
  intros c f1 ef1 H. cbv beta in H. unfold Asmgen.transf_fundef in H. exact (transf_partial_external _ _ _ H).
Qed.

(** ** Every program CompCert compiles *)

(** EVERY two programs related by ClightBackendSemantics.v's [match_back] (the passes from
    Cshmgen to Asmgen): every External definition's function of [tp] is one of [p2]'s. *)
Theorem back_ext (p2 : Clight.program) (tp : Asm.program) : ClightBackendSemantics.match_back p2 tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (clight_defs_ext p2).
Proof.
  intros M ef IN. unfold ClightBackendSemantics.match_back, pass_match in M; simpl in M.
  repeat match goal with
  | [ H: exists q, _ /\ _ |- _ ] =>
      let q := fresh "q" in let MQ := fresh "MQ" in let MR := fresh "MR" in
      destruct H as (q & MQ & MR)
  end.
  subst tp.
  eapply cshmgen_ext; [eassumption|]. eapply cminorgen_ext; [eassumption|].
  eapply selection_ext; [eassumption|]. eapply rtlgen_ext; [eassumption|].
  eapply match_if_ext; [exact tailcall_ext | eassumption |]. eapply inlining_ext; [eassumption|].
  eapply renumber_ext; [eassumption|]. eapply match_if_ext; [exact constprop_ext | eassumption |].
  eapply match_if_ext; [exact renumber_ext | eassumption |]. eapply match_if_ext; [exact cse_ext | eassumption |].
  eapply match_if_ext; [exact deadcode_ext | eassumption |]. eapply unusedglob_ext; [eassumption|].
  eapply allocation_ext; [eassumption|]. eapply tunneling_ext; [eassumption|].
  eapply linearize_ext; [eassumption|]. eapply cleanuplabels_ext; [eassumption|].
  eapply match_if_ext; [exact debugvar_ext | eassumption |]. eapply stacking_ext; [eassumption|].
  eapply asmgen_ext; [eassumption|]. exact IN.
Qed.

(** EVERY Clight program [p] and every [tp] with CompCert's own premise
    [Compiler.transf_clight_program p = OK tp]: every External definition's function of [tp] is
    one of [p]'s (SimplLocals, then [back_ext] by ClightBackendSemantics.v's [back_of_clight] and
    [back_program_match]). *)
Theorem transf_clight_ext (p : Clight.program) (tp : Asm.program) :
  Compiler.transf_clight_program p = OK tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (clight_defs_ext p).
Proof.
  intros T ef IN. destruct (SimplLocals.transf_program p) as [p2|e] eqn:P2.
  - apply (simpllocals_ext p p2 (SimplLocalsproof.match_transf_program p p2 P2)).
    exact (back_ext p2 tp (ClightBackendSemantics.back_program_match p2 tp
             (ClightBackendSemantics.back_of_clight p p2 tp P2 T)) ef IN).
  - exfalso. unfold Compiler.transf_clight_program, Compiler.time in T.
    rewrite ! Compiler.compose_print_identity in T. simpl in T. rewrite P2 in T. simpl in T. discriminate.
Qed.

(** Every external function of an assembly program is that of an External definition or that of
    a builtin instruction of an internal function. Every program. *)
Lemma prog_efs_split (tp : Asm.program) ef : In ef (prog_efs tp) ->
  In ef (defs_ext fd_ext tp) \/
  exists id f, In (id, Gfun (Internal f)) (prog_defs tp) /\ In ef (code_efs (Asm.fn_code f)).
Proof.
  unfold prog_efs, defs_ext. intros IN. apply in_flat_map in IN. destruct IN as ([id gd] & D & E).
  destruct gd as [[f|ef1]|v]; simpl in E.
  - right. exists id, f. split; [exact D | exact E].
  - left. apply in_flat_map. exists (id, Gfun (External ef1)). split; [exact D | exact E].
  - contradiction.
Qed.

(** EVERY Clight program [p] and every [tp] with [Compiler.transf_clight_program p = OK tp]: every
    external function of [tp] is one of [p]'s External definitions or that of a builtin instruction
    of an internal function of [tp]. *)
Corollary transf_clight_efs (p : Clight.program) (tp : Asm.program) :
  Compiler.transf_clight_program p = OK tp ->
  forall ef, In ef (prog_efs tp) ->
  In ef (clight_defs_ext p) \/
  exists id f, In (id, Gfun (Internal f)) (prog_defs tp) /\ In ef (code_efs (Asm.fn_code f)).
Proof.
  intros T ef IN. destruct (prog_efs_split tp ef IN) as [E|B]; [left; exact (transf_clight_ext p tp T ef E) | right; exact B].
Qed.

(** ** The builtin half is not given by Allocation's relation *)

(** Allocation's validator does not see a block of [tf] at a node [n] where [f] has no instruction,
    other than [tf]'s entry point: [Allocation.check_function f tf' env] is
    [Allocation.check_function f tf env] when [tf'] is [tf] but at [n]. Every two functions, every
    type environment, every block at [n]. ([Allocation.transf_function f] is [OK tf] when
    [regalloc f], a Parameter, is [OK tf] and [check_function f tf] holds: when the validator accepts
    [tf], it accepts [tf] with any block at such a node, so CompCert's relation
    [Allocproof.match_prog] does not bound the builtins of that block.) *)
Lemma alloc_check_dead (f : RTL.function) (tf tf' : LTL.function) (env : RTLtyping.regenv) n :
  (RTL.fn_code f) ! n = None -> n <> LTL.fn_entrypoint tf ->
  LTL.fn_sig tf' = LTL.fn_sig tf -> LTL.fn_stacksize tf' = LTL.fn_stacksize tf ->
  LTL.fn_entrypoint tf' = LTL.fn_entrypoint tf ->
  (forall i, i <> n -> (LTL.fn_code tf') ! i = (LTL.fn_code tf) ! i) ->
  Allocation.check_function f tf' env = Allocation.check_function f tf env.
Proof.
  intros N E S Z P C.
  assert (PC : Allocation.pair_codes f tf' = Allocation.pair_codes f tf).
  { apply PTree.extensionality. intros i. unfold Allocation.pair_codes.
    rewrite !PTree.gcombine by reflexivity.
    destruct (peq i n) as [->|D]; [rewrite N; reflexivity | rewrite (C i D); reflexivity]. }
  assert (PE : Allocation.pair_entrypoints f tf' = Allocation.pair_entrypoints f tf).
  { unfold Allocation.pair_entrypoints. rewrite P, (C _ (fun h => E (eq_sym h))). reflexivity. }
  unfold Allocation.check_function. cbv zeta. rewrite PC.
  destruct (Allocation.analyze f env (Allocation.pair_codes f tf)) as [a|]; [|reflexivity].
  unfold Allocation.check_entrypoints, Allocation.check_entrypoints_aux. rewrite PE, Z, S. reflexivity.
Qed.

(** NON-VACUITY of [alloc_check_dead]'s premises, ONE EXAMPLE: an RTL function that returns
    ([gap_rtl]), an LTL function for it ([gap_ltl]: an entry block that branches to a return), and the
    same with a block at node 3 that calls the external function [gap_ef] as a builtin
    ([gap_ltl_builtin]); [alloc_gap]: for every type environment the validator's answer is the same
    for both, and [gap_rtl] has no builtin instruction. *)
Definition gap_rtl : RTL.function :=
  RTL.mkfunction signature_main nil 0 (PTree.set 1%positive (RTL.Ireturn None) (PTree.empty _)) 1%positive.

Definition gap_ltl : LTL.function :=
  LTL.mkfunction signature_main 0
    (PTree.set 2%positive (LTL.Lbranch 1%positive :: nil)
       (PTree.set 1%positive (LTL.Lreturn :: nil) (PTree.empty _))) 2%positive.

Definition gap_ef : external_function := EF_external "gap"%string signature_main.

Definition gap_ltl_builtin : LTL.function :=
  LTL.mkfunction signature_main 0
    (PTree.set 3%positive (LTL.Lbuiltin gap_ef nil (BR_none) :: LTL.Lreturn :: nil) (LTL.fn_code gap_ltl))
    2%positive.

Lemma alloc_gap (env : RTLtyping.regenv) :
  Allocation.check_function gap_rtl gap_ltl_builtin env = Allocation.check_function gap_rtl gap_ltl env /\
  (forall pc i, (RTL.fn_code gap_rtl) ! pc = Some i -> forall ef args res s, i <> RTL.Ibuiltin ef args res s) /\
  (LTL.fn_code gap_ltl_builtin) ! 3%positive = Some (LTL.Lbuiltin gap_ef nil (BR_none) :: LTL.Lreturn :: nil).
Proof.
  split; [|split].
  - apply (alloc_check_dead _ _ _ _ 3%positive); try reflexivity; [discriminate|].
    intros i D.
    change ((PTree.set 3%positive (LTL.Lbuiltin gap_ef nil (BR_none) :: LTL.Lreturn :: nil) (LTL.fn_code gap_ltl)) ! i
            = (LTL.fn_code gap_ltl) ! i).
    apply PTree.gso. exact D.
  - intros pc i G ef args res s. change ((PTree.set 1%positive (RTL.Ireturn None) (PTree.empty _)) ! pc = Some i) in G.
    rewrite PTree.gsspec in G. destruct (peq pc 1%positive); simpl in G.
    + inv G. discriminate.
    + try rewrite PTree.gempty in G. discriminate.
  - reflexivity.
Qed.

(** ** The link of two compiled programs (ccomp_link_asm's [tp']) *)

Require Bridge.AsmRename.
Local Transparent Linker_prog Linker_def Linker_fundef.

(** [ClightBackendSemantics.back_program p2 = OK tp] (CompCert's passes after SimplLocals, the form of
    PREMISES K56): every External definition's function of [tp] is one of [p2]'s.  Every program. *)
Corollary back_program_ext (p2 : Clight.program) (tp : Asm.program) :
  ClightBackendSemantics.back_program p2 = OK tp ->
  forall ef, In ef (defs_ext fd_ext tp) -> In ef (clight_defs_ext p2).
Proof.
  intros B. exact (back_ext p2 tp (ClightBackendSemantics.back_program_match p2 tp B)).
Qed.

(** AsmRename.v's renaming keeps the builtin instruction of every instruction ([AsmRename.rinstr]): the
    external functions of a code renamed are those of the code.  Every renaming, every code. *)
Lemma code_efs_rename (g : ident -> ident) (c : Asm.code) :
  code_efs (map (AsmRename.rinstr g) c) = code_efs c.
Proof.
  induction c as [|i c IH]; [reflexivity|].
  unfold code_efs in *. cbn [map flat_map]. rewrite IH. f_equal. destruct i; reflexivity.
Qed.

(** ... and those of every global definition renamed (an External definition is kept by
    [AsmRename.rfd]). *)
Lemma def_efs_rename (g : ident -> ident) (d : globdef Asm.fundef unit) :
  def_efs (AsmRename.rgd g d) = def_efs d.
Proof.
  destruct d as [[f|ef]|v]; [|reflexivity|reflexivity].
  exact (code_efs_rename g (Asm.fn_code f)).
Qed.

(** The external functions of an assembly program renamed are those of the program, in the same
    order.  Every renaming, every program. *)
Lemma prog_efs_rename (g : ident -> ident) (p : Asm.program) :
  prog_efs (AsmRename.asm_rename g p) = prog_efs p.
Proof.
  unfold prog_efs. change (prog_defs (AsmRename.asm_rename g p)) with (map (AsmRename.rdef g) (prog_defs p)).
  induction (prog_defs p) as [|d l IH]; [reflexivity|].
  cbn [map flat_map]. rewrite IH. f_equal. exact (def_efs_rename g (snd d)).
Qed.

(** Every external function of a link of two assembly programs is one of the first's or one of the
    second's (Linking.v's [link_prog]: each definition of the link is one of theirs or the link of
    one of each, an External with an equal External or an internal function).  Every two programs. *)
Lemma link_efs (p1 p2 p : Asm.program) : link p1 p2 = Some p ->
  forall ef, In ef (prog_efs p) -> In ef (prog_efs p1) \/ In ef (prog_efs p2).
Proof.
  intros L ef IN. change (link p1 p2) with (link_prog p1 p2) in L.
  destruct (link_prog_inv p1 p2 p L) as (_ & _ & ->).
  unfold prog_efs in *. cbn [prog_defs] in IN. apply in_flat_map in IN.
  destruct IN as ([id gd] & D & E). cbn [snd] in E.
  apply PTree.elements_complete in D. rewrite PTree.gcombine in D by reflexivity.
  destruct ((prog_defmap p1) ! id) as [gd1|] eqn:G1; destruct ((prog_defmap p2) ! id) as [gd2|] eqn:G2;
    unfold link_prog_merge in D; try discriminate D.
  - assert (K : def_efs gd = def_efs gd1 \/ def_efs gd = def_efs gd2).
    { destruct gd1 as [f1|v1]; destruct gd2 as [f2|v2]; cbn in D; try discriminate D.
      - destruct f1 as [i1|e1]; destruct f2 as [i2|e2]; cbn in D; try discriminate D.
        + destruct e2; cbn in D; try discriminate D. injection D as <-. left; reflexivity.
        + destruct e1; cbn in D; try discriminate D. injection D as <-. right; reflexivity.
        + destruct (external_function_eq e1 e2); cbn in D; [|discriminate D]. injection D as <-.
          left; reflexivity.
      - match type of D with context [match ?x with Some _ => _ | None => _ end] => destruct x end;
          cbn in D; [|discriminate D].
        injection D as <-. right; reflexivity. }
    destruct K as [K|K]; rewrite K in E; [left|right]; apply in_flat_map.
    + exists (id, gd1). split; [apply in_prog_defmap; exact G1 | exact E].
    + exists (id, gd2). split; [apply in_prog_defmap; exact G2 | exact E].
  - injection D as <-. left. apply in_flat_map. exists (id, gd1). split; [apply in_prog_defmap; exact G1 | exact E].
  - injection D as <-. right. apply in_flat_map. exists (id, gd2). split; [apply in_prog_defmap; exact G2 | exact E].
Qed.

(** EVERY two Clight programs [pm] and [pe], every renaming [g] and every [tm], [ta], [tp] with
    [back_program pm = OK tm], [Compiler.transf_clight_program pe = OK ta] and
    [link (asm_rename g tm) ta = Some tp] (the form of AsmRenameLink.v's [ccomp_link_asm], :233, at
    [pm = AllocModelC.prog], [pe = ExportWrapOfWrap.prog]): every external function of [tp] is one
    of [pm]'s or [pe]'s External definitions or that of a builtin instruction of an internal
    function of [tm] or [ta]. *)
Theorem link_back_efs (pm pe : Clight.program) (g : ident -> ident) (tm ta tp : Asm.program) :
  ClightBackendSemantics.back_program pm = OK tm ->
  Compiler.transf_clight_program pe = OK ta ->
  link (AsmRename.asm_rename g tm) ta = Some tp ->
  forall ef, In ef (prog_efs tp) ->
  In ef (clight_defs_ext pm ++ clight_defs_ext pe) \/
  exists id f, In (id, Gfun (Internal f)) (prog_defs tm ++ prog_defs ta) /\ In ef (code_efs (Asm.fn_code f)).
Proof.
  intros Bm Ta L ef IN.
  destruct (link_efs _ _ _ L ef IN) as [I|I]; [rewrite prog_efs_rename in I|].
  - destruct (prog_efs_split tm ef I) as [E|(id & f & D & C)].
    + left. apply in_or_app. left. exact (back_program_ext _ _ Bm ef E).
    + right. exists id, f. split; [apply in_or_app; left; exact D | exact C].
  - destruct (prog_efs_split ta ef I) as [E|(id & f & D & C)].
    + left. apply in_or_app. right. exact (transf_clight_ext _ _ Ta ef E).
    + right. exists id, f. split; [apply in_or_app; right; exact D | exact C].
Qed.

Require Bridge.PermProg.

(** The same at the (name, signature) pairs of CompCert's Parameters (PermProg.v's [prog_names],
    [prog_asms], [ext_ok_iff]): every pair of [tp] is one of an External definition of [pm]
    or [pe] or one of a builtin instruction of an internal function of [tm] or [ta].  Every two
    programs, every renaming. *)
Corollary link_back_pairs (pm pe : Clight.program) (g : ident -> ident) (tm ta tp : Asm.program) :
  ClightBackendSemantics.back_program pm = OK tm ->
  Compiler.transf_clight_program pe = OK ta ->
  link (AsmRename.asm_rename g tm) ta = Some tp ->
  (forall x, In x (PermProg.prog_names tp) ->
     In x (flat_map PermProg.ef_names (clight_defs_ext pm ++ clight_defs_ext pe)) \/
     exists id f ef, In (id, Gfun (Internal f)) (prog_defs tm ++ prog_defs ta) /\
       In ef (code_efs (Asm.fn_code f)) /\ In x (PermProg.ef_names ef)) /\
  (forall x, In x (PermProg.prog_asms tp) ->
     In x (flat_map PermProg.ef_asms (clight_defs_ext pm ++ clight_defs_ext pe)) \/
     exists id f ef, In (id, Gfun (Internal f)) (prog_defs tm ++ prog_defs ta) /\
       In ef (code_efs (Asm.fn_code f)) /\ In x (PermProg.ef_asms ef)).
Proof.
  intros Bm Ta L. unfold PermProg.prog_names, PermProg.prog_asms. split; intros x IN;
    apply in_flat_map in IN; destruct IN as (ef & E & X);
    (destruct (link_back_efs pm pe g tm ta tp Bm Ta L ef E) as [D|(id & f & D & C)];
      [left; apply in_flat_map; exists ef; split; [exact D | exact X]
      | right; exists id, f, ef; split; [exact D | split; [exact C | exact X]]]).
Qed.

(** ** The kinds of the function definitions: where the model defines an export's External *)

Require Frontend.Globals Frontend.Temps Bridge.AllocLink Bridge.AsmRenameLink.
From Stdlib Require String.

(** The kind of a function definition: [None] for an internal function, [Some ef] for an External
    definition of [ef] ([fd_kind] in CompCert's back-end languages, [clight_kind] in Clight). *)
Definition fd_kind {F : Type} (fd : AST.fundef F) : option external_function :=
  match fd with Internal _ => None | External ef => Some ef end.

Definition clight_kind (fd : Clight.fundef) : option external_function :=
  match fd with Ctypes.Internal _ => None | Ctypes.External ef _ _ _ => Some ef end.

(** [dkind K p id]: [Some (K f)] when [p] defines [id] as the function [f], else [None]. *)
Definition dkind {F V : Type} (K : F -> option external_function) (p : AST.program F V) (id : ident) :
    option (option external_function) :=
  match (prog_defmap p) ! id with Some (Gfun f) => Some (K f) | _ => None end.

Lemma dkind_some {F V : Type} (K : F -> option external_function) (p : AST.program F V) id f :
  (prog_defmap p) ! id = Some (Gfun f) -> dkind K p id = Some (K f).
Proof. unfold dkind. intros E. rewrite E. reflexivity. Qed.

Lemma dkind_inv {F V : Type} (K : F -> option external_function) (p : AST.program F V) id k :
  dkind K p id = Some k -> exists f, (prog_defmap p) ! id = Some (Gfun f) /\ K f = k.
Proof.
  unfold dkind. destruct ((prog_defmap p) ! id) as [[f|v]|]; cbn; intros E; try discriminate E.
  exists f. split; [reflexivity | congruence].
Qed.

(** [kind_le K1 K2 p1 p2]: [p2] has the public identifiers of [p1], and at each identifier [p2]
    defines a function of the kind of [p1]'s, or none and the identifier is not public. *)
Definition kind_le {F1 V1 F2 V2 : Type} (K1 : F1 -> option external_function)
    (K2 : F2 -> option external_function) (p1 : AST.program F1 V1) (p2 : AST.program F2 V2) : Prop :=
  prog_public p2 = prog_public p1 /\
  forall id, dkind K2 p2 id = dkind K1 p1 id \/ (dkind K2 p2 id = None /\ ~ In id (prog_public p1)).

Lemma kind_refl {F V : Type} (K : F -> option external_function) (p : AST.program F V) :
  kind_le K K p p.
Proof. split; [reflexivity | intros id; left; reflexivity]. Qed.

Lemma kind_trans {F1 V1 F2 V2 F3 V3 : Type} (K1 : F1 -> option external_function)
    (K2 : F2 -> option external_function) (K3 : F3 -> option external_function)
    (p1 : AST.program F1 V1) (p2 : AST.program F2 V2) (p3 : AST.program F3 V3) :
  kind_le K1 K2 p1 p2 -> kind_le K2 K3 p2 p3 -> kind_le K1 K3 p1 p3.
Proof.
  intros [P12 D12] [P23 D23]. split; [congruence|]. intros id.
  destruct (D23 id) as [E|[E N]].
  - rewrite E. exact (D12 id).
  - right. split; [exact E|]. rewrite <- P12. exact N.
Qed.

(** EVERY PASS stated by [match_program_gen] whose output functions have their source functions'
    kinds: [kind_le] (Linking.v's [match_program_defmap]). *)
Lemma match_gen_kind {C F1 V1 F2 V2 : Type} {LC : Linker C} {LF : Linker F1} {LV : Linker V1}
    (mf : C -> F1 -> F2 -> Prop) (mv : V1 -> V2 -> Prop) (K1 : F1 -> option external_function)
    (K2 : F2 -> option external_function) (ctx : C) (p1 : AST.program F1 V1) (p2 : AST.program F2 V2) :
  (forall c f1 f2, mf c f1 f2 -> K2 f2 = K1 f1) ->
  match_program_gen mf mv ctx p1 p2 -> kind_le K1 K2 p1 p2.
Proof.
  intros H M. split; [exact (proj2 (proj2 M)) | intros id; left]. unfold dkind.
  generalize (match_program_defmap mf mv ctx p1 p2 M id).
  destruct ((prog_defmap p1) ! id) as [g1|]; destruct ((prog_defmap p2) ! id) as [g2|];
    intros R; inv R; [|reflexivity].
  match goal with [ G : match_globdef _ _ _ _ _ |- _ ] => inv G end; [|reflexivity].
  simpl. f_equal. eapply H. eassumption.
Qed.

(** The same for [match_program]. *)
Corollary match_program_kind {F1 V1 F2 V2 : Type} {LF : Linker F1} {LV : Linker V1}
    (mf : AST.program F1 V1 -> F1 -> F2 -> Prop) (mv : V1 -> V2 -> Prop)
    (K1 : F1 -> option external_function) (K2 : F2 -> option external_function)
    (p1 : AST.program F1 V1) (p2 : AST.program F2 V2) :
  (forall c f1 f2, mf c f1 f2 -> K2 f2 = K1 f1) -> match_program mf mv p1 p2 -> kind_le K1 K2 p1 p2.
Proof. intros H M. exact (match_gen_kind mf mv K1 K2 p1 p1 p2 H M). Qed.

(** AST.v's [transf_partial_fundef] and [transf_fundef] keep the kind.  Every function
    transformation. *)
Lemma transf_partial_kind {A B : Type} (tf : A -> Errors.res B) (f : AST.fundef A) (g : AST.fundef B) :
  transf_partial_fundef tf f = Errors.OK g -> fd_kind g = fd_kind f.
Proof.
  destruct f as [a|ef]; simpl.
  - destruct (tf a); simpl; intros H; [injection H as <-; reflexivity | discriminate].
  - intros H. injection H as <-. reflexivity.
Qed.

Lemma transf_kind {A B : Type} (tf : A -> B) (f : AST.fundef A) : fd_kind (transf_fundef tf f) = fd_kind f.
Proof. destruct f; reflexivity. Qed.

(** An optional pass ([Compiler.match_if]). *)
Lemma match_if_kind {F V : Type} (K : F -> option external_function) (flag : unit -> bool)
    (R : AST.program F V -> AST.program F V -> Prop) (p1 p2 : AST.program F V) :
  (forall q1 q2, R q1 q2 -> kind_le K K q1 q2) -> Compiler.match_if flag R p1 p2 -> kind_le K K p1 p2.
Proof.
  unfold Compiler.match_if. destruct (flag tt); [intros H M; exact (H _ _ M) | intros _ <-; apply kind_refl].
Qed.

(** The passes, each at its own relation: every two programs it relates. *)

Lemma simpllocals_kind (p tp : Clight.program) : SimplLocalsproof.match_prog p tp ->
  kind_le clight_kind clight_kind (Ctypes.program_of_program p) (Ctypes.program_of_program tp).
Proof.
  intros [M _]. refine (match_program_kind _ _ clight_kind clight_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. destruct f1 as [f1|ef1 targs1 tres1 cc1]; simpl in H.
  - destruct (SimplLocals.transf_function f1); simpl in H; [injection H as <-; reflexivity | discriminate].
  - injection H as <-. reflexivity.
Qed.

Lemma cshmgen_kind (p : Clight.program) (tp : Csharpminor.program) : Cshmgenproof.match_prog p tp ->
  kind_le clight_kind fd_kind (Ctypes.program_of_program p) tp.
Proof.
  intros M. unfold Cshmgenproof.match_prog in M.
  refine (match_gen_kind _ _ clight_kind fd_kind _ _ _ _ M).
  intros c f1 f2 MF. inv MF; reflexivity.
Qed.

Lemma cminorgen_kind (p : Csharpminor.program) (tp : Cminor.program) : Cminorgenproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Cminorgenproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Cminorgen.transl_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma selection_kind (p : Cminor.program) (tp : CminorSel.program) : Selectionproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Selectionproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 (hf & _ & H). unfold Selection.sel_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma rtlgen_kind (p : CminorSel.program) (tp : RTL.program) : RTLgenproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold RTLgenproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold RTLgen.transl_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma tailcall_kind (p tp : RTL.program) : Tailcallproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Tailcallproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Tailcall.transf_fundef in H. rewrite H. apply transf_kind.
Qed.

Lemma inlining_kind (p tp : RTL.program) : Inliningproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Inliningproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Inlining.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma renumber_kind (p tp : RTL.program) : Renumberproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Renumberproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Renumber.transf_fundef in H. rewrite H. apply transf_kind.
Qed.

Lemma constprop_kind (p tp : RTL.program) : Constpropproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Constpropproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Constprop.transf_fundef in H. rewrite H. apply transf_kind.
Qed.

Lemma cse_kind (p tp : RTL.program) : CSEproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold CSEproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold CSE.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma deadcode_kind (p tp : RTL.program) : Deadcodeproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Deadcodeproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Deadcode.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

(** Unusedglob keeps the definitions at the identifiers of its used set, which has the public ones
    ([match_prog_def], [used_public]). *)
Lemma unusedglob_kind (K : RTL.fundef -> option external_function) (p tp : RTL.program) :
  Unusedglobproof.match_prog p tp -> kind_le K K p tp.
Proof.
  intros (u & U & M). split; [exact (Unusedglobproof.match_prog_public _ _ _ M)|]. intros id.
  unfold dkind. rewrite (Unusedglobproof.match_prog_def _ _ _ M id).
  match goal with |- context [if ?b then _ else _] => destruct b eqn:I end; [left; reflexivity|].
  right. split; [reflexivity|]. intros P.
  apply (Unusedglobproof.used_public _ _ U) in P. apply Unusedglob.IS.mem_1 in P. congruence.
Qed.

Lemma allocation_kind (p : RTL.program) (tp : LTL.program) : Allocproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Allocproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Allocation.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma tunneling_kind (p tp : LTL.program) : Tunnelingproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Tunnelingproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Tunneling.tunnel_fundef in H. rewrite H. apply transf_kind.
Qed.

Lemma linearize_kind (p : LTL.program) (tp : Linear.program) : Linearizeproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Linearizeproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Linearize.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma cleanuplabels_kind (p tp : Linear.program) : CleanupLabelsproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold CleanupLabelsproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold CleanupLabels.transf_fundef in H. rewrite H. apply transf_kind.
Qed.

Lemma debugvar_kind (p tp : Linear.program) : Debugvarproof.match_prog p tp -> kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Debugvarproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Debugvar.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma stacking_kind (p : Linear.program) (tp : Mach.program) : Stackingproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Stackingproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Stacking.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

Lemma asmgen_kind (p : Mach.program) (tp : Asm.program) : Asmgenproof.match_prog p tp ->
  kind_le fd_kind fd_kind p tp.
Proof.
  intros M. unfold Asmgenproof.match_prog in M. refine (match_program_kind _ _ fd_kind fd_kind _ _ _ M).
  intros c f1 f2 H. cbv beta in H. unfold Asmgen.transf_fundef in H. exact (transf_partial_kind _ _ _ H).
Qed.

(** EVERY two programs related by ClightBackendSemantics.v's [match_back]: [kind_le]. *)
Theorem back_kind (p2 : Clight.program) (tp : Asm.program) : ClightBackendSemantics.match_back p2 tp ->
  kind_le clight_kind fd_kind (Ctypes.program_of_program p2) tp.
Proof.
  intros M. unfold ClightBackendSemantics.match_back, pass_match in M; simpl in M.
  repeat match goal with
  | [ H: exists q, _ /\ _ |- _ ] =>
      let q := fresh "q" in let MQ := fresh "MQ" in let MR := fresh "MR" in
      destruct H as (q & MQ & MR)
  end.
  subst tp.
  eapply kind_trans; [eapply cshmgen_kind; eassumption|].
  eapply kind_trans; [eapply cminorgen_kind; eassumption|].
  eapply kind_trans; [eapply selection_kind; eassumption|].
  eapply kind_trans; [eapply rtlgen_kind; eassumption|].
  eapply kind_trans; [eapply match_if_kind; [exact tailcall_kind | eassumption]|].
  eapply kind_trans; [eapply inlining_kind; eassumption|].
  eapply kind_trans; [eapply renumber_kind; eassumption|].
  eapply kind_trans; [eapply match_if_kind; [exact constprop_kind | eassumption]|].
  eapply kind_trans; [eapply match_if_kind; [exact renumber_kind | eassumption]|].
  eapply kind_trans; [eapply match_if_kind; [exact cse_kind | eassumption]|].
  eapply kind_trans; [eapply match_if_kind; [exact deadcode_kind | eassumption]|].
  eapply kind_trans; [eapply unusedglob_kind; eassumption|].
  eapply kind_trans; [eapply allocation_kind; eassumption|].
  eapply kind_trans; [eapply tunneling_kind; eassumption|].
  eapply kind_trans; [eapply linearize_kind; eassumption|].
  eapply kind_trans; [eapply cleanuplabels_kind; eassumption|].
  eapply kind_trans; [eapply match_if_kind; [exact debugvar_kind | eassumption]|].
  eapply kind_trans; [eapply stacking_kind; eassumption|].
  eapply asmgen_kind; eassumption.
Qed.

(** [ClightBackendSemantics.back_program p2 = OK tp]: [kind_le].  Every program. *)
Corollary back_program_kind (p2 : Clight.program) (tp : Asm.program) :
  ClightBackendSemantics.back_program p2 = OK tp ->
  kind_le clight_kind fd_kind (Ctypes.program_of_program p2) tp.
Proof. intros B. exact (back_kind p2 tp (ClightBackendSemantics.back_program_match p2 tp B)). Qed.

(** EVERY Clight program [p] and every [tp] with [Compiler.transf_clight_program p = OK tp]: [tp] has
    [p]'s public identifiers, and at each identifier a function definition of [p]'s kind, or none and
    the identifier is not public. *)
Theorem transf_clight_kind (p : Clight.program) (tp : Asm.program) :
  Compiler.transf_clight_program p = OK tp -> kind_le clight_kind fd_kind (Ctypes.program_of_program p) tp.
Proof.
  intros T. destruct (SimplLocals.transf_program p) as [p2|e] eqn:P2.
  - eapply kind_trans; [exact (simpllocals_kind p p2 (SimplLocalsproof.match_transf_program p p2 P2))|].
    exact (back_kind p2 tp (ClightBackendSemantics.back_program_match p2 tp
             (ClightBackendSemantics.back_of_clight p p2 tp P2 T))).
  - exfalso. unfold Compiler.transf_clight_program, Compiler.time in T.
    rewrite ! Compiler.compose_print_identity in T. simpl in T. rewrite P2 in T. simpl in T. discriminate.
Qed.

(** Each function definition of a link of two assembly programs at [id] is the first's at [id], or
    the second's at [id], and then, when it is an External definition, the first has none at [id]
    (Linking.v's [link_prog_merge]: an External with an equal External is the first's, an internal
    function with an [EF_external] is the internal function).  Every two programs. *)
Lemma link_fun (p1 p2 p : Asm.program) : link p1 p2 = Some p ->
  forall id fd, In (id, Gfun fd) (prog_defs p) ->
  (prog_defmap p1) ! id = Some (Gfun fd) \/
  ((prog_defmap p2) ! id = Some (Gfun fd) /\ forall ef, fd = External ef -> (prog_defmap p1) ! id = None).
Proof.
  intros L id fd IN. change (link p1 p2) with (link_prog p1 p2) in L.
  destruct (link_prog_inv p1 p2 p L) as (_ & _ & ->). cbn [prog_defs] in IN.
  apply PTree.elements_complete in IN. rewrite PTree.gcombine in IN by reflexivity.
  destruct ((prog_defmap p1) ! id) as [gd1|] eqn:G1; destruct ((prog_defmap p2) ! id) as [gd2|] eqn:G2;
    unfold link_prog_merge in IN; try discriminate IN.
  - destruct gd1 as [f1|v1]; destruct gd2 as [f2|v2]; cbn in IN; try discriminate IN.
    + destruct f1 as [i1|e1]; destruct f2 as [i2|e2]; cbn in IN; try discriminate IN.
      * destruct e2; cbn in IN; try discriminate IN. left. congruence.
      * destruct e1; cbn in IN; try discriminate IN. right. split; [congruence | intros ef E; congruence].
      * destruct (external_function_eq e1 e2); cbn in IN; [|discriminate IN]. left. congruence.
    + match type of IN with context [match ?x with Some _ => _ | None => _ end] => destruct x end;
        cbn in IN; discriminate IN.
  - left. exact IN.
  - right. split; [exact IN | intros; reflexivity].
Qed.

(** [names_in ns l]: one of the pairs [l] has a name in [ns]. *)
Definition names_in {A : Type} (ns : list String.string) (l : list (String.string * A)) : bool :=
  existsb (fun x => if in_dec String.string_dec (fst x) ns then true else false) l.

Lemma names_in_true {A : Type} (ns : list String.string) (l : list (String.string * A)) x :
  In x l -> In (fst x) ns -> names_in ns l = true.
Proof.
  intros IN N. unfold names_in. apply existsb_exists. exists x. split; [exact IN|]. cbv beta.
  destruct (in_dec String.string_dec (fst x) ns); [reflexivity | contradiction].
Qed.

Lemma names_in_false {A : Type} (ns : list String.string) (l : list (String.string * A)) x :
  names_in ns l = false -> In x l -> ~ In (fst x) ns.
Proof. intros E IN N. rewrite (names_in_true ns l x IN N) in E. discriminate E. Qed.

(** [kind_internal k]: [k] is the kind of an internal function definition. *)
Definition kind_internal (k : option (option external_function)) : bool :=
  match k with Some None => true | _ => false end.

Lemma kind_internal_eq k : kind_internal k = true -> k = Some None.
Proof. destruct k as [[e|]|]; cbn; intros E; congruence. Qed.

(** [model_def L pm ns d]: when [d] is an External definition whose function has a pair with a name
    in [ns], [pm] defines [Temps.sw_inv L] of its identifier as a public internal function. *)
Definition model_def (L : list (ident * ident)) (pm : Clight.program) (ns : list String.string)
    (d : ident * globdef Clight.fundef Ctypes.type) : bool :=
  match snd d with
  | Gfun (Ctypes.External ef _ _ _) =>
      if names_in ns (PermProg.ef_names ef) then
        existsb (Pos.eqb (Frontend.Temps.sw_inv L (fst d))) (prog_public (Ctypes.program_of_program pm)) &&
        kind_internal (dkind clight_kind (Ctypes.program_of_program pm) (Frontend.Temps.sw_inv L (fst d)))
      else true
  | _ => true
  end.

Lemma model_def_ext L pm ns id ef targs tres cc x :
  model_def L pm ns (id, Gfun (Ctypes.External ef targs tres cc)) = true ->
  In x (PermProg.ef_names ef) -> In (fst x) ns ->
  In (Frontend.Temps.sw_inv L id) (prog_public (Ctypes.program_of_program pm)) /\
  dkind clight_kind (Ctypes.program_of_program pm) (Frontend.Temps.sw_inv L id) = Some None.
Proof.
  unfold model_def. cbn [snd fst]. intros F X N.
  rewrite (names_in_true ns _ x X N) in F. cbv beta iota in F. apply andb_true_iff in F.
  destruct F as [P Q]. split.
  - apply existsb_exists in P. destruct P as (y & P & Y). apply Pos.eqb_eq in Y. rewrite Y. exact P.
  - exact (kind_internal_eq _ Q).
Qed.

(** [model_check L pm pe ns]: [model_def] at every definition of [pe], and no pair of [pm]'s
    External definitions has a name in [ns]. *)
Definition model_check (L : list (ident * ident)) (pm pe : Clight.program) (ns : list String.string) : bool :=
  forallb (model_def L pm ns) (prog_defs (Ctypes.program_of_program pe)) &&
  negb (names_in ns (flat_map PermProg.ef_names (clight_defs_ext pm))).

(** EVERY two Clight programs [pm] and [pe], every list of names [ns] and every list of pairs [L]
    with [model_check L pm pe ns], and every [tm], [ta], [tp] with [back_program pm = OK tm],
    [Compiler.transf_clight_program pe = OK ta] and [link (asm_rename (Temps.sw_app L) tm) ta = Some tp]
    (the form of AsmRenameLink.v's [ccomp_link_asm]): each pair of PermProg.v's [prog_names tp] is one
    of [pm]'s or [pe]'s External definitions with a name not in [ns], or one of a builtin instruction
    of an internal function of [tm] or [ta].  ([pm] defines the export's External of a name in [ns]
    as a public internal function at the identifier that the renaming sends to the export's; CompCert
    keeps it ([back_program_kind]) and the link takes the internal function, AsmRenameLink.v's
    [defmap_rn] at the bijection [Globals.sw_bij L].) *)
Theorem link_model_pairs (L : list (ident * ident)) (pm pe : Clight.program) (ns : list String.string)
    (tm ta tp : Asm.program) :
  model_check L pm pe ns = true ->
  ClightBackendSemantics.back_program pm = OK tm ->
  Compiler.transf_clight_program pe = OK ta ->
  link (AsmRename.asm_rename (Frontend.Temps.sw_app L) tm) ta = Some tp ->
  forall x, In x (PermProg.prog_names tp) ->
  (In x (flat_map PermProg.ef_names (clight_defs_ext pm ++ clight_defs_ext pe)) /\ ~ In (fst x) ns) \/
  exists id f ef, In (id, Gfun (Internal f)) (prog_defs tm ++ prog_defs ta) /\
    In ef (code_efs (Asm.fn_code f)) /\ In x (PermProg.ef_names ef).
Proof.
  intros MC Bm Ta Lk x IN. unfold model_check in MC. apply andb_true_iff in MC. destruct MC as [MC1 MC2].
  apply negb_true_iff in MC2. pose proof (proj1 (forallb_forall _ _) MC1) as F. clear MC1.
  unfold PermProg.prog_names in IN. apply in_flat_map in IN. destruct IN as (ef & E & X).
  unfold prog_efs in E. apply in_flat_map in E. destruct E as ([id gd] & D & E). cbn [snd] in E.
  destruct gd as [fd|v]; [|cbn in E; contradiction].
  assert (R : (prog_defmap (AsmRename.asm_rename (Frontend.Temps.sw_app L) tm)) ! id =
      option_map (AsmRename.rgd (Frontend.Temps.sw_app L)) ((prog_defmap tm) ! (Frontend.Temps.sw_inv L id)))
    by exact (Bridge.AsmRenameLink.defmap_rn (Frontend.Globals.sw_bij L) tm id).
  destruct (link_fun _ _ _ Lk id fd D) as [D1|[D2 N]].
  - (* the model's definition, renamed *)
    rewrite R in D1.
    destruct ((prog_defmap tm) ! (Frontend.Temps.sw_inv L id)) as [gm|] eqn:G;
      [|cbn [option_map] in D1; discriminate D1].
    cbn [option_map] in D1. injection D1 as D1. apply in_prog_defmap in G.
    assert (E2 : In ef (def_efs gm)).
    { rewrite <- (def_efs_rename (Frontend.Temps.sw_app L) gm), D1. exact E. }
    destruct gm as [[f|ef1]|v]; [right | left | cbn in E2; contradiction].
    + exists (Frontend.Temps.sw_inv L id), f, ef. split; [apply in_or_app; left; exact G|].
      split; [exact E2 | exact X].
    + cbn in E2. destruct E2 as [E2|[]]. subst ef1.
      assert (M : In ef (clight_defs_ext pm)).
      { apply (back_program_ext _ _ Bm). unfold defs_ext. apply in_flat_map.
        exists (Frontend.Temps.sw_inv L id, Gfun (External ef)). split; [exact G | left; reflexivity]. }
      split.
      * apply in_flat_map. exists ef. split; [apply in_or_app; left; exact M | exact X].
      * apply (names_in_false ns _ x MC2). apply in_flat_map. exists ef. split; [exact M | exact X].
  - (* the export's definition *)
    assert (T : In (id, Gfun fd) (prog_defs ta)) by (apply in_prog_defmap; exact D2).
    destruct fd as [f|ef1]; [right | left].
    + exists id, f, ef. split; [apply in_or_app; right; exact T|]. split; [exact E | exact X].
    + cbn in E. destruct E as [E|[]]. subst ef1.
      assert (M : In ef (clight_defs_ext pe)).
      { apply (transf_clight_ext _ _ Ta). unfold defs_ext. apply in_flat_map.
        exists (id, Gfun (External ef)). split; [exact T | left; reflexivity]. }
      split; [apply in_flat_map; exists ef; split; [apply in_or_app; right; exact M | exact X]|].
      intros Nx. specialize (N ef eq_refl).
      pose proof (dkind_some fd_kind ta id _ D2) as K2.
      destruct (transf_clight_kind pe ta Ta) as [_ KE].
      destruct (KE id) as [KE1|[KE1 _]]; [|pose proof (eq_trans (eq_sym KE1) K2) as C; discriminate C].
      pose proof (eq_trans (eq_sym KE1) K2) as KP.
      destruct (dkind_inv _ _ _ _ KP) as (fe & GE & KF).
      destruct fe as [fi|ef2 targs tres cc]; cbn in KF; [discriminate KF|]. injection KF as KF. subst ef2.
      destruct (model_def_ext L pm ns id ef targs tres cc x (F _ (in_prog_defmap _ _ GE)) X Nx) as [P GM].
      destruct (back_program_kind pm tm Bm) as [_ KM].
      destruct (KM (Frontend.Temps.sw_inv L id)) as [KM1|[_ KM1]]; [|exact (KM1 P)].
      destruct (dkind_inv _ _ _ _ (eq_trans KM1 GM)) as (ft & TM & _).
      assert (Y : (prog_defmap tm) ! (Frontend.Temps.sw_inv L id) = Some (Gfun ft)) by exact TM.
      rewrite R, Y in N. cbn [option_map] in N. discriminate N.
Qed.

(** ** ONE EXAMPLE: the pairs at the link of AsmRenameLink.v's [ccomp_link_asm] *)

Require Bridge.AllocModelC HelperExports.ExportWrapOfWrap.
From Stdlib Require Import String.

(** The 40 names of the (name, signature) pairs (PermProg.v's [ef_names]) of the External
    definitions of the two Clight programs of [ccomp_link_asm], ccomp's allocator model
    [AllocModelC.prog] and ccomp's export of WrapOfWrap.c [ExportWrapOfWrap.prog], in the order of
    Stdlib's [nodup] (the last occurrence of each): the 30 that clightgen declares in every program
    (4 [EF_runtime]s [__compcert_va_*], 25 [EF_builtin]s that [lookup_builtin_function] does not
    know and the [EF_external] [__builtin_debug]), then the export's 10 more [EF_external]s. *)
Local Open Scope string_scope.
Definition ccomp_ext_names : list string :=
   "__compcert_va_int32" :: "__compcert_va_int64" :: "__compcert_va_float64" ::
   "__compcert_va_composite" :: "__builtin_ais_annot" :: "__builtin_clz" :: "__builtin_clzl" ::
   "__builtin_clzll" :: "__builtin_ctz" :: "__builtin_ctzl" :: "__builtin_ctzll" ::
   "__builtin_memcpy_aligned" :: "__builtin_sel" :: "__builtin_annot" :: "__builtin_annot_intval" ::
   "__builtin_membar" :: "__builtin_va_start" :: "__builtin_va_arg" :: "__builtin_va_copy" ::
   "__builtin_va_end" :: "__builtin_expect" :: "__builtin_fmadd" :: "__builtin_fmsub" ::
   "__builtin_fnmadd" :: "__builtin_fnmsub" :: "__builtin_read16_reversed" ::
   "__builtin_read32_reversed" :: "__builtin_write16_reversed" :: "__builtin_write32_reversed" ::
   "__builtin_debug" :: "mi_malloc" :: "lean_internal_panic_out_of_memory" ::
   "lean_internal_panic_overflow" :: "lean_inc_heartbeat" :: "lean_alloc_small_object_core" ::
   "lean_dec_ref_cold" :: "initialize_Init" ::
   "initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Record" ::
   "initialize_leanCodegen_LeanCodegen_Tactic_Kernel" :: "lean_initialize" :: nil.
Local Close Scope string_scope.

(** ONE EXAMPLE, the two Clight programs of [ccomp_link_asm] (a computation): the names of the
    pairs of their External definitions are [ccomp_ext_names], and none of them is an
    [EF_inline_asm]. *)
Lemma ccomp_ext_pairs :
  nodup string_dec (map fst (flat_map PermProg.ef_names
    (clight_defs_ext Bridge.AllocModelC.prog ++ clight_defs_ext HelperExports.ExportWrapOfWrap.prog))) =
    ccomp_ext_names /\
  flat_map PermProg.ef_asms
    (clight_defs_ext Bridge.AllocModelC.prog ++ clight_defs_ext HelperExports.ExportWrapOfWrap.prog) = nil.
Proof. split; vm_compute; reflexivity. Qed.

(** ONE EXAMPLE, the link [tp] of [ccomp_link_asm] (its [tp']), for EVERY renaming [g] and every
    [tm] and [ta] that CompCert gives from the two programs: each pair of PermProg.v's
    [prog_names tp] has one of the names [ccomp_ext_names] or is a pair of a builtin instruction of
    an internal function of [tm] or [ta], and each pair of [prog_asms tp] is one of a builtin
    instruction. *)
Corollary ccomp_link_pairs (g : ident -> ident) (tm ta tp : Asm.program) :
  ClightBackendSemantics.back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK ta ->
  link (AsmRename.asm_rename g tm) ta = Some tp ->
  (forall x, In x (PermProg.prog_names tp) ->
     In (fst x) ccomp_ext_names \/
     exists id f ef, In (id, Gfun (Internal f)) (prog_defs tm ++ prog_defs ta) /\
       In ef (code_efs (Asm.fn_code f)) /\ In x (PermProg.ef_names ef)) /\
  (forall x, In x (PermProg.prog_asms tp) ->
     exists id f ef, In (id, Gfun (Internal f)) (prog_defs tm ++ prog_defs ta) /\
       In ef (code_efs (Asm.fn_code f)) /\ In x (PermProg.ef_asms ef)).
Proof.
  intros Bm Ta L. destruct ccomp_ext_pairs as [N A].
  destruct (link_back_pairs _ _ g tm ta tp Bm Ta L) as [PN PA]. split.
  - intros x IN. destruct (PN x IN) as [D|B]; [left | right; exact B].
    rewrite <- N. apply nodup_In. apply (in_map fst). exact D.
  - intros x IN. destruct (PA x IN) as [D|B]; [rewrite A in D; destruct D | exact B].
Qed.

(** ONE EXAMPLE: three names [ccomp_model_names] of the export's External definitions, which ccomp's
    allocator model defines as public internal functions at the identifiers that [ccomp_link_asm]'s
    renaming sends to the export's ([ccomp_model_check], a computation), and the other 37 names of
    [ccomp_ext_names], [ccomp_names37]: clightgen's 30 and the export's 7 more [EF_external]s. *)
Local Open Scope string_scope.
Definition ccomp_model_names : list string :=
  "mi_malloc" :: "lean_inc_heartbeat" :: "lean_alloc_small_object_core" :: nil.

Definition ccomp_names37 : list string :=
   "__compcert_va_int32" :: "__compcert_va_int64" :: "__compcert_va_float64" ::
   "__compcert_va_composite" :: "__builtin_ais_annot" :: "__builtin_clz" :: "__builtin_clzl" ::
   "__builtin_clzll" :: "__builtin_ctz" :: "__builtin_ctzl" :: "__builtin_ctzll" ::
   "__builtin_memcpy_aligned" :: "__builtin_sel" :: "__builtin_annot" :: "__builtin_annot_intval" ::
   "__builtin_membar" :: "__builtin_va_start" :: "__builtin_va_arg" :: "__builtin_va_copy" ::
   "__builtin_va_end" :: "__builtin_expect" :: "__builtin_fmadd" :: "__builtin_fmsub" ::
   "__builtin_fnmadd" :: "__builtin_fnmsub" :: "__builtin_read16_reversed" ::
   "__builtin_read32_reversed" :: "__builtin_write16_reversed" :: "__builtin_write32_reversed" ::
   "__builtin_debug" :: "lean_internal_panic_out_of_memory" :: "lean_internal_panic_overflow" ::
   "lean_dec_ref_cold" :: "initialize_Init" ::
   "initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Record" ::
   "initialize_leanCodegen_LeanCodegen_Tactic_Kernel" :: "lean_initialize" :: nil.
Local Close Scope string_scope.

Lemma ccomp_model_check :
  model_check (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)
    Bridge.AllocModelC.prog HelperExports.ExportWrapOfWrap.prog ccomp_model_names = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ccomp_names_split s : In s ccomp_ext_names -> ~ In s ccomp_model_names -> In s ccomp_names37.
Proof.
  intros I N.
  assert (C : forallb (fun t => if in_dec string_dec t (ccomp_model_names ++ ccomp_names37) then true else false)
                ccomp_ext_names = true) by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) C s I) as C2. cbv beta in C2. clear C.
  destruct (in_dec string_dec s (ccomp_model_names ++ ccomp_names37)) as [J|J]; [|discriminate C2].
  apply in_app_or in J. destruct J as [J|J]; [contradiction | exact J].
Qed.

(** ONE EXAMPLE, the link [tp] of [ccomp_link_asm] (its [tp'], at [ccomp_link_asm]'s renaming), for
    every [tm] and [ta] that CompCert gives from the two programs: each pair of PermProg.v's
    [prog_names tp] has one of the 37 names [ccomp_names37] or is a pair of a builtin instruction of
    an internal function of [tm] or [ta] ([link_model_pairs] at [ccomp_model_check]). *)
Corollary ccomp_link_names (tm ta tp : Asm.program) :
  ClightBackendSemantics.back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK ta ->
  link (AsmRename.asm_rename
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tm) ta = Some tp ->
  forall x, In x (PermProg.prog_names tp) ->
     In (fst x) ccomp_names37 \/
     exists id f ef, In (id, Gfun (Internal f)) (prog_defs tm ++ prog_defs ta) /\
       In ef (code_efs (Asm.fn_code f)) /\ In x (PermProg.ef_names ef).
Proof.
  intros Bm Ta Lk x IN.
  destruct (link_model_pairs _ _ _ _ tm ta tp ccomp_model_check Bm Ta Lk x IN) as [[D N]|B];
    [left | right; exact B].
  destruct ccomp_ext_pairs as [E _]. apply ccomp_names_split; [|exact N].
  rewrite <- E. apply nodup_In. apply (in_map fst). exact D.
Qed.

(** ** Allocation's whole pass at the extra block *)

(** ONE EXAMPLE: [alloc_gap]'s RTL function [gap_rtl] returns no
    value at [signature_main], whose result is an [int], so RTL's type checker rejects it and
    [Allocation.transf_function gap_rtl] (backend/Allocation.v) is an error whatever [regalloc]
    gives: [alloc_gap] equates the validator's two answers and shows neither to be [OK tt]. No
    theorem here gives an allocation that Allocation accepts with the extra block, and no Rocq proof
    can give one at a well-typed RTL function ([type_function_complete], backend/RTLtyping.v):
    the validator's [OK tt] needs [analyze] (backend/Allocation.v) to be [Some], and [analyze]
    is the solver [Allocation.DS], which backend/Kildall.v ascribes opaquely to its
    signature, so it does not unfold (AccIter.v's equation for [PrimIter.iterate] does not reach
    it); at a model of that signature whose solver finds no solution, [analyze] is [None] and
    [check_function] an [Error] (certify/params/TransparentTest.v's [analyze_at_none]; the
    step to every proof is an argument about opaque ascription, certify/README.md). *)
Lemma gap_rtl_rejected : exists m, Allocation.transf_function gap_rtl = Error m.
Proof.
  unfold Allocation.transf_function.
  destruct (RTLtyping.type_function gap_rtl) as [env|m] eqn:T; [vm_compute in T; discriminate T | exists m; reflexivity].
Qed.

(** ** K61 at the link [tp'] *)

From compcert Require Events.
Require Bridge.PermExt.

(** [ef_names_in ns ef] (a boolean): [ef] is no [EF_inline_asm], and each of its pairs (PermProg.v's
    [ef_names]: an [EF_external], or an [EF_builtin] or [EF_runtime] that
    [lookup_builtin_function] does not know) has a name in [ns]. [builtins_in ns p]: so is each
    builtin instruction of each internal function of [p]. *)
Definition ef_names_in (ns : list String.string) (ef : external_function) : bool :=
  forallb (fun x => if in_dec string_dec (fst x) ns then true else false) (PermProg.ef_names ef) &&
  match PermProg.ef_asms ef with nil => true | _ :: _ => false end.

Definition builtins_in (ns : list String.string) (p : Asm.program) : bool :=
  forallb (fun d => match snd d with
                    | Gfun (Internal f) => forallb (ef_names_in ns) (code_efs (Asm.fn_code f))
                    | _ => true
                    end) (prog_defs p).

(** EVERY [ns] and [p] with [builtins_in ns p]: each builtin instruction of an internal function of
    [p] has the names of its pairs in [ns] and is no [EF_inline_asm]. *)
Lemma builtins_in_spec ns p : builtins_in ns p = true ->
  forall id f ef, In (id, Gfun (Internal f)) (prog_defs p) -> In ef (code_efs (Asm.fn_code f)) ->
  (forall x, In x (PermProg.ef_names ef) -> In (fst x) ns) /\ PermProg.ef_asms ef = nil.
Proof.
  unfold builtins_in. intros B id f ef D E.
  pose proof (proj1 (forallb_forall _ _) B _ D) as B1. cbn [snd] in B1.
  pose proof (proj1 (forallb_forall _ _) B1 _ E) as B2. unfold ef_names_in in B2.
  apply andb_prop in B2. destruct B2 as [N A]. split.
  - intros x X. pose proof (proj1 (forallb_forall _ _) N _ X) as N1. cbv beta in N1.
    destruct (in_dec string_dec (fst x) ns) as [I|I]; [exact I | discriminate N1].
  - destruct (PermProg.ef_asms ef); [reflexivity | discriminate A].
Qed.

(** One program: a main that calls [ef] as a builtin. *)
Definition builtin_prog (ef : external_function) : Asm.program :=
  {| prog_defs := (1%positive, Gfun (Internal {| Asm.fn_sig := signature_main;
                     Asm.fn_code := Asm.Pbuiltin ef nil (@BR_none Asm.preg) :: Asm.Pret :: nil |})) :: nil;
     prog_public := 1%positive :: nil;
     prog_main := 1%positive |}.

(** NON-VACUITY of [builtins_in ccomp_names37], ONE EXAMPLE each way (computations): a main that
    calls the [EF_external] [lean_dec_ref_cold] as a builtin passes, one that calls [gap_ef] does
    not; PermProg.v's [ex1] (the builtins [memcpy] and [free]) passes, [ex2] (a builtin that
    [lookup_builtin_function] does not know and an inline assembly) does not. *)
Lemma builtins_in_ex :
  builtins_in ccomp_names37 (builtin_prog (EF_external "lean_dec_ref_cold"%string signature_main)) = true /\
  builtins_in ccomp_names37 (builtin_prog gap_ef) = false /\
  builtins_in ccomp_names37 PermProg.ex1 = true /\ builtins_in ccomp_names37 PermProg.ex2 = false.
Proof. split; [|split; [|split]]; vm_compute; reflexivity. Qed.

(** ONE EXAMPLE, the link [tp] of [ccomp_link_asm] (its [tp'], at [ccomp_link_asm]'s renaming), for
    every [tm] and [ta] that CompCert gives from the two programs: [PermProg.ext_ok tp] (K61) when
    [builtins_in ccomp_names37] holds at [tm] and at [ta] (the builtin half: two computations once
    [tm] and [ta] are known) and [external_functions_sem] has Events.v's [extcall_properties] and
    PermExt.v's [ext_zero] at each of the 37 names [ccomp_names37] ([ccomp_link_names] and
    [ccomp_link_pairs], by PermProg.v's [ext_ok_iff]). *)
Corollary ccomp_link_ext_ok (tm ta tp : Asm.program) :
  ClightBackendSemantics.back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK ta ->
  link (AsmRename.asm_rename
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tm) ta = Some tp ->
  builtins_in ccomp_names37 tm = true -> builtins_in ccomp_names37 ta = true ->
  (forall name sg, In name ccomp_names37 ->
     Events.extcall_properties (Events.external_functions_sem name sg) sg /\
     Bridge.PermExt.ext_zero (Events.external_functions_sem name sg)) ->
  PermProg.ext_ok tp.
Proof.
  intros Bm Ta Lk Cm Ca P. apply (proj2 (PermProg.ext_ok_iff tp)). split.
  - intros name sg IN. apply P.
    destruct (ccomp_link_names tm ta tp Bm Ta Lk (name, sg) IN) as [N|(id & f & ef & D & E & X)]; [exact N|].
    apply in_app_or in D. destruct D as [D|D].
    + exact (proj1 (builtins_in_spec _ _ Cm id f ef D E) _ X).
    + exact (proj1 (builtins_in_spec _ _ Ca id f ef D E) _ X).
  - intros txt sg IN.
    destruct (proj2 (ccomp_link_pairs _ tm ta tp Bm Ta Lk) (txt, sg) IN) as (id & f & ef & D & E & X).
    exfalso. apply in_app_or in D. destruct D as [D|D];
      [rewrite (proj2 (builtins_in_spec _ _ Cm id f ef D E)) in X
      | rewrite (proj2 (builtins_in_spec _ _ Ca id f ef D E)) in X]; exact X.
Qed.

(** NON-VACUITY of [ccomp_link_ext_ok]'s premise at the 37 names (by PermExt.v's
    [ext_zero_satisfiable]): a family with Events.v's [extcall_properties] at every name and
    signature (what Events.v's axiom [external_functions_properties] states of CompCert's
    [external_functions_sem]) that has both properties at the 37 names and runs [malloc] at
    [malloc]'s signature at every name. *)
Theorem names37_satisfiable : exists ES : String.string -> signature -> Events.extcall_sem,
  (forall name sg, Events.extcall_properties (ES name sg) sg) /\
  (forall name sg, In name ccomp_names37 ->
     Events.extcall_properties (ES name sg) sg /\ Bridge.PermExt.ext_zero (ES name sg)) /\
  (forall name, ES name (ef_sig EF_malloc) = Events.extcall_malloc_sem).
Proof.
  destruct Bridge.PermExt.ext_zero_satisfiable as (ES & IA & P & _ & Z & M).
  exists ES. split; [exact P|]. split; [|exact M].
  intros name sg _. exact (conj (P name sg) (proj1 Z name sg)).
Qed.
