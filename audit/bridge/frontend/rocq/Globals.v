(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Renamed identifiers (C4's renaming [r], ../README.md): the same behaviour, for every
    program, up to the names in the trace

    [g] is a bijection of [ident] ([bij]: [fw] with inverse [bw]).  [rx g], [rs g], [rf g],
    [rfd g], [rgd g]: an expression, statement, function, function definition or global
    definition with every identifier renamed by [g]: global and local variables ([Evar]),
    temporaries ([Etempvar], [Sset], call and builtin results), fields ([Efield]), labels
    ([Slabel], [Sgoto]), parameters, local variables, temporaries of a function, and the
    symbols of [Init_addrof]; types and composite tags are kept.  [match_rn g p tp]: the
    definitions of [tp] are those of [p] renamed ([map (rdef g)]: the names by [g], the
    definitions by [rgd g]), its public names and [main] are [p]'s by [g], and its composite
    table is [p]'s with the member names renamed by [g] ([cenv_rn]: same tags, kinds,
    attributes, sizes, alignments and ranks).

    The symbol of a global becomes another identifier, so a trace event that names a global
    ([EVptr_global], [Event_vload], [Event_vstore]) names [g id] in [tp] ([rtr g]), and
    [Senv.public_symbol] of [tp] is that of [p] at [g id].  [rn_sem b L]: the semantics [L]
    seen through [b]: the same states, initial and final states, and steps, a step of trace
    [t] being a step of [L] of trace [rtr (fw b) t]; its symbol environment is [L]'s pulled
    back by [fw b] ([pull]).  [globals_sim]: for every bijection [b] and every [p] and [tp]
    with [match_rn (fw b) p tp], a forward simulation of [Clight.semantics1 p] by
    [rn_sem b (Clight.semantics1 tp)], in lock step with the renamed states [rst].  Premise
    [ext_rename (fw b)]: CompCert's two parameters [Events.external_functions_sem] and
    [Events.inline_assembly_sem] do not depend on the numbering of identifiers (an external
    call of [p] is one of [tp] with the trace renamed, when the symbol environments are
    related by [senv_rn]); every other kind of external call is proved so
    ([external_call_rn]).  [ext_rename_at P]: the same at the external functions of a table
    [P] only, a consequence of [ext_rename] at every [P] ([ext_rename_all]) and true at the
    empty table; [step_g_at]: under it, each step of [p] that calls no external function
    outside [P] ([ax P]) is a step of [tp] with the renamed trace.

    [check_rn m p tp]: the bijection [sw m] is built from the pairs [m] as a list of
    transpositions (any pairs give a bijection, [Temps.sw_build]); the check is C4's boolean
    equality of [tp]'s definitions, public names and [main] with [p]'s renamed by it, and the
    boolean form of [cenv_rn] on the two composite tables.  [check_rn_sim]: if it holds, the
    forward simulation, for all programs.  [tags_globals_sim]: [Tags.check_tags_sim] (the
    composite tags renamed) composed with it, for all programs.  [rename_prog g p]: [p] with
    every identifier but the tags renamed by [g], computed for C4's instance (not proved:
    [check_rn] decides what it gives). *)

From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps Errors Integers AST Values Memory Globalenvs Events.
From compcert Require Import Smallstep Ctypes Cop.
From compcert Require Clight.
Require Frontend.FrontendCompare Frontend.Temps Frontend.Locals Frontend.Tags Bridge.ClightEq.
Import ListNotations.

(** An entry of [PTree.elements m] is an entry of [m]. *)
Lemma get_of_elements {A} (m : PTree.t A) i v : In (i, v) (PTree.elements m) -> m ! i = Some v.
Proof.
  intros I. rewrite <- PTree_Properties.of_list_elements.
  exact (PTree_Properties.of_list_norepet _ _ _ (PTree.elements_keys_norepet m) I).
Qed.

Record bij : Type := mkbij {
  fw : ident -> ident;
  bw : ident -> ident;
  bw_fw : forall x, bw (fw x) = x;
  fw_bw : forall y, fw (bw y) = y }.

Section RN.
Variable g : ident -> ident.

(** * Renaming *)

Definition rev_ (v : eventval) : eventval :=
  match v with EVptr_global id ofs => EVptr_global (g id) ofs | _ => v end.

Definition rev_event (e : event) : event :=
  match e with
  | Event_syscall s args res => Event_syscall s (map rev_ args) (rev_ res)
  | Event_vload c id ofs v => Event_vload c (g id) ofs (rev_ v)
  | Event_vstore c id ofs v => Event_vstore c (g id) ofs (rev_ v)
  | Event_annot s args => Event_annot s (map rev_ args)
  end.

Definition rtr (t : trace) : trace := map rev_event t.

Lemma rtr_E0 : rtr E0 = E0.
Proof. reflexivity. Qed.

Lemma rtr_app t1 t2 : rtr (t1 ** t2) = rtr t1 ** rtr t2.
Proof. apply map_app. Qed.

Definition rm (m : member) : member :=
  match m with
  | Member_plain id t => Member_plain (g id) t
  | Member_bitfield id sz sg a w p => Member_bitfield (g id) sz sg a w p
  end.

Definition co_rn (co co' : composite) : Prop :=
  co_su co' = co_su co /\ co_members co' = map rm (co_members co) /\
  co_attr co' = co_attr co /\ co_sizeof co' = co_sizeof co /\
  co_alignof co' = co_alignof co /\ co_rank co' = co_rank co.

Definition cenv_rn (ce ce' : composite_env) : Prop :=
  forall id, match ce ! id, ce' ! id with
             | Some co, Some co' => co_rn co co'
             | None, None => True
             | _, _ => False
             end.

Section SYN.
Import Clight.

Fixpoint rx (a : expr) : expr :=
  match a with
  | Evar x ty => Evar (g x) ty
  | Etempvar x ty => Etempvar (g x) ty
  | Ederef a ty => Ederef (rx a) ty
  | Eaddrof a ty => Eaddrof (rx a) ty
  | Eunop op a ty => Eunop op (rx a) ty
  | Ebinop op a1 a2 ty => Ebinop op (rx a1) (rx a2) ty
  | Ecast a ty => Ecast (rx a) ty
  | Efield a f ty => Efield (rx a) (g f) ty
  | _ => a
  end.

Fixpoint rs (s : statement) : statement :=
  match s with
  | Sskip => Sskip
  | Sassign a1 a2 => Sassign (rx a1) (rx a2)
  | Sset x a => Sset (g x) (rx a)
  | Scall o a al => Scall (option_map g o) (rx a) (map rx al)
  | Sbuiltin o ef tys al => Sbuiltin (option_map g o) ef tys (map rx al)
  | Ssequence s1 s2 => Ssequence (rs s1) (rs s2)
  | Sifthenelse a s1 s2 => Sifthenelse (rx a) (rs s1) (rs s2)
  | Sloop s1 s2 => Sloop (rs s1) (rs s2)
  | Sbreak => Sbreak
  | Scontinue => Scontinue
  | Sreturn o => Sreturn (option_map rx o)
  | Sswitch a ls => Sswitch (rx a) (rls ls)
  | Slabel l s => Slabel (g l) (rs s)
  | Sgoto l => Sgoto (g l)
  end
with rls (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons c s ls => LScons c (rs s) (rls ls)
  end.

Definition rv (xt : ident * type) : ident * type := (g (fst xt), snd xt).

Definition rf (f : function) : function :=
  mkfunction (fn_return f) (fn_callconv f) (map rv (fn_params f)) (map rv (fn_vars f))
    (map rv (fn_temps f)) (rs (fn_body f)).

Definition rfd (fd : fundef) : fundef :=
  match fd with
  | Internal f => Internal (rf f)
  | External _ _ _ _ => fd
  end.

End SYN.

Definition ri (i : init_data) : init_data :=
  match i with Init_addrof x ofs => Init_addrof (g x) ofs | _ => i end.

Definition rvar {V : Type} (v : globvar V) : globvar V :=
  {| gvar_info := gvar_info v; gvar_init := map ri (gvar_init v);
     gvar_readonly := gvar_readonly v; gvar_volatile := gvar_volatile v |}.

Definition rgd (d : globdef Clight.fundef type) : globdef Clight.fundef type :=
  match d with Gfun f => Gfun (rfd f) | Gvar v => Gvar (rvar v) end.

Definition rdef (d : ident * globdef Clight.fundef type) : ident * globdef Clight.fundef type :=
  (g (fst d), rgd (snd d)).

Record match_rn (p tp : Clight.program) : Prop := {
  mr_defs : prog_defs tp = map rdef (prog_defs p);
  mr_public : prog_public tp = map g (prog_public p);
  mr_main : prog_main tp = g (prog_main p);
  mr_cenv : cenv_rn (prog_comp_env p) (prog_comp_env tp) }.

(** * Symbol environments and external calls *)

Record senv_rn (se se' : Senv.t) : Prop := {
  sr_find : forall x, Senv.find_symbol se' (g x) = Senv.find_symbol se x;
  sr_public : forall x, Senv.public_symbol se' (g x) = Senv.public_symbol se x;
  sr_invert : forall b, Senv.invert_symbol se' b = option_map g (Senv.invert_symbol se b);
  sr_volatile : forall b, Senv.block_is_volatile se' b = Senv.block_is_volatile se b;
  sr_next : Senv.nextblock se' = Senv.nextblock se }.

(** The premise: the two parameters of CompCert's external calls do not depend on the
    numbering of identifiers. *)
Definition ext_rename : Prop :=
  forall se se', senv_rn se se' ->
  (forall name sg vargs m t vres m', external_functions_sem name sg se vargs m t vres m' ->
     external_functions_sem name sg se' vargs m (rtr t) vres m') /\
  (forall txt sg vargs m t vres m', inline_assembly_sem txt sg se vargs m t vres m' ->
     inline_assembly_sem txt sg se' vargs m (rtr t) vres m').

(** The premise at the external functions of a table [P] only: a call of such a function does
    not depend on the numbering of identifiers.  [ext_rename_all]: [ext_rename] gives it at
    every [P]; at the empty table ([fun _ => False]) it holds with no assumption. *)
Definition ext_rename_at (P : external_function -> Prop) : Prop :=
  forall se se', senv_rn se se' -> forall ef, P ef -> forall vargs m t vres m',
  external_call ef se vargs m t vres m' -> external_call ef se' vargs m (rtr t) vres m'.

Section EXT.
Variables se se' : Senv.t.
Hypothesis SR : senv_rn se se'.

Lemma eventval_match_rn ev ty v :
  eventval_match se ev ty v -> eventval_match se' (rev_ ev) ty v.
Proof.
  destruct 1; cbn [rev_]; constructor.
  - rewrite (sr_public _ _ SR). assumption.
  - rewrite (sr_find _ _ SR). assumption.
Qed.

Lemma eventval_list_match_rn evs tys vs :
  eventval_list_match se evs tys vs -> eventval_list_match se' (map rev_ evs) tys vs.
Proof. induction 1; cbn [map]; constructor; auto using eventval_match_rn. Qed.

Lemma external_call_rn : ext_rename -> forall ef vargs m t vres m',
  external_call ef se vargs m t vres m' -> external_call ef se' vargs m (rtr t) vres m'.
Proof.
  intros EXT ef vargs m t vres m' H. destruct (EXT se se' SR) as [EF IA].
  destruct ef; cbn [external_call] in *.
  - apply EF. exact H.
  - unfold builtin_or_external_sem in *. destruct (Builtins.lookup_builtin_function name sg).
    + inv H. constructor. assumption.
    + apply EF. exact H.
  - unfold builtin_or_external_sem in *. destruct (Builtins.lookup_builtin_function name sg).
    + inv H. constructor. assumption.
    + apply EF. exact H.
  - inv H. constructor. inv H0.
    + econstructor 1; [rewrite (sr_volatile _ _ SR) | rewrite (sr_find _ _ SR) |
                       apply eventval_match_rn]; eassumption.
    + econstructor 2; [rewrite (sr_volatile _ _ SR)|]; eassumption.
  - inv H. constructor. inv H0.
    + econstructor 1; [rewrite (sr_volatile _ _ SR) | rewrite (sr_find _ _ SR) |
                       apply eventval_match_rn]; eassumption.
    + econstructor 2; [rewrite (sr_volatile _ _ SR)|]; eassumption.
  - inv H. econstructor; eassumption.
  - inv H; [econstructor 1 | econstructor 2]; eassumption.
  - inv H. econstructor; eassumption.
  - inv H. constructor. apply eventval_list_match_rn. assumption.
  - inv H. constructor. apply eventval_match_rn. assumption.
  - apply IA. exact H.
  - inv H. constructor.
Qed.

End EXT.

Lemma ext_rename_all P : ext_rename -> ext_rename_at P.
Proof. intros EXT se se' SR ef _. exact (external_call_rn se se' SR EXT ef). Qed.

(** * Types under [cenv_rn]: the composites have the same sizes and layouts *)

Section CE.
Variables ce ce' : composite_env.
Hypothesis CE : cenv_rn ce ce'.

Ltac tag id := generalize (CE id); destruct (ce ! id), (ce' ! id); intros H;
  try contradiction; try (destruct H as (?&?&?&?&?&?); congruence); reflexivity.

Lemma sizeof_g ty : sizeof ce' ty = sizeof ce ty.
Proof. induction ty; cbn; try rewrite IHty; auto; tag i. Qed.

Lemma alignof_g ty : alignof ce' ty = alignof ce ty.
Proof. induction ty; cbn; try rewrite IHty; auto; tag i. Qed.

Lemma blockcopy_g ty : alignof_blockcopy ce' ty = alignof_blockcopy ce ty.
Proof. induction ty; cbn; try rewrite IHty; auto; tag i. Qed.

Lemma next_field_g pos m : next_field ce' pos (rm m) = next_field ce pos m.
Proof.
  destruct m; cbn; auto. unfold bitalignof, bitsizeof. rewrite sizeof_g, alignof_g; auto.
Qed.

Lemma layout_field_g pos m : layout_field ce' pos (rm m) = layout_field ce pos m.
Proof. destruct m; cbn; auto. unfold bitalignof. rewrite alignof_g; auto. Qed.

Lemma binary_g op v1 t1 v2 t2 m :
  sem_binary_operation ce' op v1 t1 v2 t2 m = sem_binary_operation ce op v1 t1 v2 t2 m.
Proof.
  destruct op; cbn [sem_binary_operation]; auto.
  - unfold sem_add. destruct (classify_add t1 t2); unfold sem_add_ptr_int, sem_add_ptr_long;
      rewrite ?sizeof_g; reflexivity.
  - unfold sem_sub. destruct (classify_sub t1 t2); rewrite ?sizeof_g; reflexivity.
Qed.

Lemma assign_g ty m b ofs bf v m' :
  Clight.assign_loc ce ty m b ofs bf v m' -> Clight.assign_loc ce' ty m b ofs bf v m'.
Proof.
  destruct 1.
  - econstructor 1; eauto.
  - econstructor 2; rewrite ?sizeof_g, ?blockcopy_g; eauto.
  - econstructor 3; eauto.
Qed.

End CE.

Lemma typeof_rx a : Clight.typeof (rx a) = Clight.typeof a.
Proof. destruct a; reflexivity. Qed.

Lemma params_rv l : type_of_params (map rv l) = type_of_params l.
Proof. unfold type_of_params. rewrite map_map. reflexivity. Qed.

Lemma type_of_rfd fd : Clight.type_of_fundef (rfd fd) = Clight.type_of_fundef fd.
Proof.
  destruct fd; cbn; [unfold Clight.type_of_function; cbn; rewrite params_rv|]; reflexivity.
Qed.

Lemma names_rv l : Clight.var_names (map rv l) = map g (Clight.var_names l).
Proof. unfold Clight.var_names. rewrite !map_map. reflexivity. Qed.

Lemma ri_size i : init_data_size (ri i) = init_data_size i.
Proof. destruct i; reflexivity. Qed.

Lemma ri_list_size l : init_data_list_size (map ri l) = init_data_list_size l.
Proof. induction l; cbn; [|rewrite ri_size, IHl]; reflexivity. Qed.

(** * With an inverse [h] *)

Section INV.
Variable h : ident -> ident.
Hypothesis HG : forall x, h (g x) = x.
Hypothesis GH : forall y, g (h y) = y.

Lemma inj_g x y : g x = g y -> x = y.
Proof. intros E. rewrite <- (HG x), <- (HG y), E. reflexivity. Qed.

Lemma in_map_g x l : In (g x) (map g l) <-> In x l.
Proof.
  split; [|apply in_map]. intros I. apply in_map_iff in I as (y & E & Y).
  apply inj_g in E. subst. exact Y.
Qed.

Section CE2.
Variables ce ce' : composite_env.
Hypothesis CE : cenv_rn ce ce'.

Lemma field_offset_g f ms r :
  field_offset ce f ms = OK r -> field_offset ce' (g f) (map rm ms) = OK r.
Proof.
  unfold field_offset. generalize 0. induction ms as [|m ms IH]; intros pos; cbn; [discriminate|].
  replace (name_member (rm m)) with (g (name_member m)) by (destruct m; reflexivity).
  destruct (ident_eq f (name_member m)) as [E|E].
  - subst. rewrite dec_eq_true, (layout_field_g _ _ CE). auto.
  - rewrite dec_eq_false by (intros F; apply E, inj_g, F).
    rewrite (next_field_g _ _ CE). apply IH.
Qed.

Lemma union_field_offset_g f ms r :
  union_field_offset ce f ms = OK r -> union_field_offset ce' (g f) (map rm ms) = OK r.
Proof.
  induction ms as [|m ms IH]; cbn; [discriminate|].
  replace (name_member (rm m)) with (g (name_member m)) by (destruct m; reflexivity).
  destruct (ident_eq f (name_member m)) as [E|E].
  - subst. rewrite dec_eq_true, (layout_field_g _ _ CE). auto.
  - rewrite dec_eq_false by (intros F; apply E, inj_g, F). apply IH.
Qed.

End CE2.

(** ** Global environments *)

(** A global definition renamed at any types [F] and [V] of functions and variables: a function by
    [rf], a variable by [rvar].  [rgd] (at Clight's [rfd]) and AsmRename.v's [rgd] (at assembly's)
    unfold to it. *)
Definition rgd_of {F V : Type} (rf : F -> F) (d : globdef F V) : globdef F V :=
  match d with Gfun f => Gfun (rf f) | Gvar v => Gvar (rvar v) end.

(** [tge] is [ge] renamed, at any types [F] and [V] of functions and variables and a renaming [rd]
    of a global definition: the symbol of [g x] in [tge] is that of [x] in [ge], the definition at
    every block is the one of [ge] renamed by [rd], and the next block and the public names (by
    [g]) agree.  [genv_rn] is it at Clight ([rgd]), AsmRename.v's [agenv_rn] at assembly. *)
Record genv_rn_of {F V : Type} {rd : globdef F V -> globdef F V} (ge tge : Genv.t F V) : Prop := {
  gr_symb : forall x, Genv.find_symbol tge (g x) = Genv.find_symbol ge x;
  gr_defs : forall b, Genv.find_def tge b = option_map rd (Genv.find_def ge b);
  gr_next : Genv.genv_next tge = Genv.genv_next ge;
  gr_public : Genv.genv_public tge = map g (Genv.genv_public ge) }.

Definition genv_rn (ge tge : Genv.t Clight.fundef type) : Prop := @genv_rn_of _ _ rgd ge tge.

(** The lemmas on [genv_rn_of], at any [F] and [V]; [add_global_rn] to [alloc_globals_g] below are
    them at Clight, AsmRename.v's [symbol_address_ag] to [init_mem_ag] at assembly. *)

Section GEN.
Context {F V : Type}.

Lemma add_global_of {rd : globdef F V -> globdef F V} ge tge id gd : @genv_rn_of F V rd ge tge ->
  @genv_rn_of F V rd (Genv.add_global ge (id, gd)) (Genv.add_global tge (g id, rd gd)).
Proof.
  intros [S D N P]. unfold Genv.find_symbol, Genv.find_def in *.
  constructor; unfold Genv.find_symbol, Genv.find_def; cbn [Genv.add_global Genv.genv_symb Genv.genv_defs Genv.genv_next
                    Genv.genv_public fst snd].
  - intros x. rewrite !PTree.gsspec. destruct (peq x id) as [Q|Q].
    + subst. rewrite !peq_true. congruence.
    + rewrite !peq_false by (intros E; apply Q, inj_g, E). apply S.
  - intros b. rewrite !PTree.gsspec, N. destruct peq; auto.
  - rewrite N. reflexivity.
  - exact P.
Qed.

Lemma add_globals_of {rd : globdef F V -> globdef F V} l : forall ge tge, @genv_rn_of F V rd ge tge ->
  @genv_rn_of F V rd (Genv.add_globals ge l)
    (Genv.add_globals tge (map (fun d => (g (fst d), rd (snd d))) l)).
Proof.
  induction l as [|[id gd] l IH]; intros ge tge R; cbn [map Genv.add_globals fold_left]; auto.
  apply IH. apply add_global_of. exact R.
Qed.

Lemma globalenv_of {rd : globdef F V -> globdef F V} (p tp : AST.program F V) :
  AST.prog_defs tp = map (fun d => (g (fst d), rd (snd d))) (AST.prog_defs p) ->
  AST.prog_public tp = map g (AST.prog_public p) ->
  @genv_rn_of F V rd (Genv.globalenv p) (Genv.globalenv tp).
Proof.
  intros D P. unfold Genv.globalenv. rewrite D, P. apply add_globals_of.
  constructor; unfold Genv.find_symbol, Genv.find_def; cbn; intros; rewrite ?PTree.gempty;
    reflexivity.
Qed.

Lemma symb_h_of {rd : globdef F V -> globdef F V} {ge tge : Genv.t F V}
    (R : @genv_rn_of F V rd ge tge) y :
  Genv.find_symbol tge y = Genv.find_symbol ge (h y).
Proof. rewrite <- (gr_symb _ _ R (h y)), GH. reflexivity. Qed.

Lemma public_of {rd : globdef F V -> globdef F V} {ge tge : Genv.t F V}
    (R : @genv_rn_of F V rd ge tge) x :
  Genv.public_symbol tge (g x) = Genv.public_symbol ge x.
Proof.
  unfold Genv.public_symbol. rewrite (gr_symb _ _ R). destruct (Genv.find_symbol ge x); auto.
  rewrite (gr_public _ _ R).
  destruct (in_dec ident_eq (g x) (map g (Genv.genv_public ge))) as [A|A],
           (in_dec ident_eq x (Genv.genv_public ge)) as [B|B]; auto.
  - exfalso. apply B, (in_map_g x), A.
  - exfalso. apply A, in_map, B.
Qed.

Lemma funct_ptr_of (rf : F -> F) {ge tge : Genv.t F V} (R : @genv_rn_of F V (rgd_of rf) ge tge)
    b fd : Genv.find_funct_ptr ge b = Some fd -> Genv.find_funct_ptr tge b = Some (rf fd).
Proof.
  unfold Genv.find_funct_ptr. rewrite (gr_defs _ _ R).
  destruct (Genv.find_def ge b) as [[f|v]|]; cbn; congruence.
Qed.

Lemma funct_of (rf : F -> F) {ge tge : Genv.t F V} (R : @genv_rn_of F V (rgd_of rf) ge tge)
    v fd : Genv.find_funct ge v = Some fd -> Genv.find_funct tge v = Some (rf fd).
Proof.
  destruct v; cbn; try discriminate.
  destruct Ptrofs.eq_dec; [apply (funct_ptr_of rf R)|discriminate].
Qed.

Lemma volatile_of (rf : F -> F) {ge tge : Genv.t F V} (R : @genv_rn_of F V (rgd_of rf) ge tge)
    b : Genv.block_is_volatile tge b = Genv.block_is_volatile ge b.
Proof.
  unfold Genv.block_is_volatile, Genv.find_var_info. rewrite (gr_defs _ _ R).
  destruct (Genv.find_def ge b) as [[f|v]|]; reflexivity.
Qed.

Lemma invert_of {rd : globdef F V -> globdef F V} {ge tge : Genv.t F V}
    (R : @genv_rn_of F V rd ge tge) b :
  Genv.invert_symbol tge b = option_map g (Genv.invert_symbol ge b).
Proof.
  destruct (Genv.invert_symbol ge b) as [i|] eqn:I; cbn.
  - apply Genv.find_invert_symbol. rewrite (gr_symb _ _ R). apply Genv.invert_find_symbol. exact I.
  - destruct (Genv.invert_symbol tge b) as [j|] eqn:J; auto.
    apply Genv.invert_find_symbol in J. rewrite (symb_h_of R) in J.
    apply Genv.find_invert_symbol in J. congruence.
Qed.

Lemma senv_of (rf : F -> F) {ge tge : Genv.t F V} (R : @genv_rn_of F V (rgd_of rf) ge tge) :
  senv_rn (Genv.to_senv ge) (Genv.to_senv tge).
Proof.
  constructor; cbn [Genv.to_senv Senv.find_symbol Senv.public_symbol Senv.invert_symbol
                    Senv.block_is_volatile Senv.nextblock].
  - apply (gr_symb _ _ R).
  - apply (public_of R).
  - apply (invert_of R).
  - apply (volatile_of rf R).
  - apply (gr_next _ _ R).
Qed.

Lemma store_init_data_of {rd : globdef F V -> globdef F V} {ge tge : Genv.t F V}
    (R : @genv_rn_of F V rd ge tge) m b pos i :
  Genv.store_init_data tge m b pos (ri i) = Genv.store_init_data ge m b pos i.
Proof. destruct i; cbn; auto. rewrite (gr_symb _ _ R). reflexivity. Qed.

Lemma store_init_data_list_of {rd : globdef F V -> globdef F V} {ge tge : Genv.t F V}
    (R : @genv_rn_of F V rd ge tge) l : forall m b pos,
  Genv.store_init_data_list tge m b pos (map ri l) = Genv.store_init_data_list ge m b pos l.
Proof.
  induction l as [|i l IH]; intros m b pos; cbn; auto.
  rewrite (store_init_data_of R), ri_size. destruct Genv.store_init_data; auto.
Qed.

Lemma alloc_global_of (rf : F -> F) {ge tge : Genv.t F V} (R : @genv_rn_of F V (rgd_of rf) ge tge)
    m d : Genv.alloc_global tge m (g (fst d), rgd_of rf (snd d)) = Genv.alloc_global ge m d.
Proof.
  destruct d as [id [f|v]]; cbn [rgd_of fst snd Genv.alloc_global]; auto.
  unfold rvar; cbn [gvar_init]. rewrite ri_list_size.
  destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))). destruct store_zeros; auto.
  rewrite (store_init_data_list_of R). reflexivity.
Qed.

Lemma alloc_globals_of (rf : F -> F) {ge tge : Genv.t F V}
    (R : @genv_rn_of F V (rgd_of rf) ge tge) l : forall m,
  Genv.alloc_globals tge m (map (fun d => (g (fst d), rgd_of rf (snd d))) l) =
  Genv.alloc_globals ge m l.
Proof.
  induction l as [|d l IH]; intros m; cbn [map Genv.alloc_globals]; auto.
  rewrite (alloc_global_of rf R). destruct Genv.alloc_global; auto.
Qed.

Lemma init_mem_of (rf : F -> F) (p tp : AST.program F V) :
  AST.prog_defs tp = map (fun d => (g (fst d), rgd_of rf (snd d))) (AST.prog_defs p) ->
  AST.prog_public tp = map g (AST.prog_public p) ->
  Genv.init_mem tp = Genv.init_mem p.
Proof.
  intros D P. unfold Genv.init_mem. rewrite D.
  apply (alloc_globals_of rf (globalenv_of p tp D P)).
Qed.

End GEN.

Lemma add_global_rn ge tge id gd : genv_rn ge tge ->
  genv_rn (Genv.add_global ge (id, gd)) (Genv.add_global tge (g id, rgd gd)).
Proof. exact (add_global_of (rd := rgd) ge tge id gd). Qed.

Lemma add_globals_rn l : forall ge tge, genv_rn ge tge ->
  genv_rn (Genv.add_globals ge l) (Genv.add_globals tge (map rdef l)).
Proof. exact (add_globals_of (rd := rgd) l). Qed.

Lemma globalenv_rn p tp : match_rn p tp ->
  genv_rn (Genv.globalenv (program_of_program p))
          (Genv.globalenv (program_of_program tp)).
Proof.
  intros TR.
  exact (globalenv_of (rd := rgd) (program_of_program p) (program_of_program tp) (mr_defs _ _ TR)
           (mr_public _ _ TR)).
Qed.

Section GE.
Variables ge tge : Genv.t Clight.fundef type.
Hypothesis R : genv_rn ge tge.

Lemma symb_h y : Genv.find_symbol tge y = Genv.find_symbol ge (h y).
Proof. exact (symb_h_of R y). Qed.

Lemma public_g x : Genv.public_symbol tge (g x) = Genv.public_symbol ge x.
Proof. exact (public_of R x). Qed.

Lemma funct_ptr_g b fd : Genv.find_funct_ptr ge b = Some fd ->
  Genv.find_funct_ptr tge b = Some (rfd fd).
Proof. exact (funct_ptr_of rfd R b fd). Qed.

Lemma funct_g v fd : Genv.find_funct ge v = Some fd -> Genv.find_funct tge v = Some (rfd fd).
Proof. exact (funct_of rfd R v fd). Qed.

Lemma volatile_g b : Genv.block_is_volatile tge b = Genv.block_is_volatile ge b.
Proof. exact (volatile_of rfd R b). Qed.

Lemma invert_g b : Genv.invert_symbol tge b = option_map g (Genv.invert_symbol ge b).
Proof. exact (invert_of R b). Qed.

Lemma senv_g : senv_rn (Genv.to_senv ge) (Genv.to_senv tge).
Proof. exact (senv_of rfd R). Qed.

Lemma store_init_data_g m b pos i :
  Genv.store_init_data tge m b pos (ri i) = Genv.store_init_data ge m b pos i.
Proof. exact (store_init_data_of R m b pos i). Qed.

Lemma store_init_data_list_g l : forall m b pos,
  Genv.store_init_data_list tge m b pos (map ri l) = Genv.store_init_data_list ge m b pos l.
Proof. exact (store_init_data_list_of R l). Qed.

Lemma alloc_global_g m d : Genv.alloc_global tge m (rdef d) = Genv.alloc_global ge m d.
Proof. exact (alloc_global_of rfd R m d). Qed.

Lemma alloc_globals_g l : forall m,
  Genv.alloc_globals tge m (map rdef l) = Genv.alloc_globals ge m l.
Proof. exact (alloc_globals_of rfd R l). Qed.

End GE.

(** ** Renamed keys of local environments *)

Definition rkeys {A} (t : PTree.t A) : PTree.t A :=
  PTree_Properties.of_list (map (fun xv => (g (fst xv), snd xv)) (PTree.elements t)).

Lemma rkeys_get {A} (t : PTree.t A) y : (rkeys t) ! y = t ! (h y).
Proof.
  unfold rkeys. destruct (t ! (h y)) as [v|] eqn:T.
  - apply PTree_Properties.of_list_norepet.
    + rewrite map_map. cbn. rewrite <- (map_map fst g). apply list_map_norepet.
      * apply PTree.elements_keys_norepet.
      * intros x x' _ _ D E. apply D, inj_g, E.
    + apply in_map_iff. exists (h y, v). split.
      * cbn. rewrite GH. reflexivity.
      * apply PTree.elements_correct. exact T.
  - destruct ((PTree_Properties.of_list _) ! y) as [w|] eqn:L; auto.
    apply PTree_Properties.in_of_list in L. apply in_map_iff in L as ([x w'] & E & X).
    cbn in E. inv E. apply get_of_elements in X. rewrite HG in T. congruence.
Qed.

Lemma rkeys_g {A} (t : PTree.t A) x : (rkeys t) ! (g x) = t ! x.
Proof. rewrite rkeys_get, HG. reflexivity. Qed.

Lemma rkeys_set {A} (t : PTree.t A) x v : rkeys (PTree.set x v t) = PTree.set (g x) v (rkeys t).
Proof.
  apply PTree.extensionality. intros y. rewrite rkeys_get, !PTree.gsspec, rkeys_get.
  destruct (peq (h y) x) as [E|E], (peq y (g x)) as [F|F]; subst; auto.
  - rewrite GH in F. congruence.
  - rewrite HG in E. congruence.
Qed.

Lemma rkeys_empty {A} : rkeys (PTree.empty A) = PTree.empty A.
Proof. apply PTree.extensionality. intros y. rewrite rkeys_get, !PTree.gempty. reflexivity. Qed.

Lemma undef_g l : Clight.create_undef_temps (map rv l) = rkeys (Clight.create_undef_temps l).
Proof.
  induction l as [|[x ty] l IH]; cbn [map Clight.create_undef_temps rv fst snd].
  - symmetry. apply rkeys_empty.
  - rewrite IH, rkeys_set. reflexivity.
Qed.

Lemma opttemp_g o v (le : Clight.temp_env) :
  Clight.set_opttemp (option_map g o) v (rkeys le) = rkeys (Clight.set_opttemp o v le).
Proof. destruct o; cbn; [rewrite rkeys_set|]; reflexivity. Qed.

(** ** Expressions *)

Section EXPR.
Import Clight.
Variables ge tge : genv.
Hypothesis SYM : forall x, Genv.find_symbol tge (g x) = Genv.find_symbol ge x.
Hypothesis CE : cenv_rn ge tge.
Variables (e : env) (le : temp_env) (m : mem).

Lemma eval_g :
  (forall a v, eval_expr ge e le m a v -> eval_expr tge (rkeys e) (rkeys le) m (rx a) v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf ->
                      eval_lvalue tge (rkeys e) (rkeys le) m (rx a) b ofs bf).
Proof.
  apply eval_expr_lvalue_ind; intros; cbn [rx].
  - apply eval_Econst_int.
  - apply eval_Econst_float.
  - apply eval_Econst_single.
  - apply eval_Econst_long.
  - apply eval_Etempvar. rewrite rkeys_g. assumption.
  - apply eval_Eaddrof. assumption.
  - eapply eval_Eunop. eassumption. rewrite typeof_rx. assumption.
  - eapply eval_Ebinop. eassumption. eassumption.
    rewrite !typeof_rx, (binary_g _ _ CE). assumption.
  - eapply eval_Ecast. eassumption. rewrite typeof_rx. assumption.
  - rewrite <- (sizeof_g _ _ CE). apply eval_Esizeof.
  - rewrite <- (alignof_g _ _ CE). apply eval_Ealignof.
  - eapply eval_Elvalue. eassumption. rewrite typeof_rx. assumption.
  - apply eval_Evar_local. rewrite rkeys_g. assumption.
  - apply eval_Evar_global. rewrite rkeys_g. assumption. rewrite SYM. assumption.
  - apply eval_Ederef. assumption.
  - generalize (CE id). rewrite H2. destruct ((genv_cenv tge) ! id) as [co'|] eqn:E;
      [|contradiction]. intros (_ & MS & _).
    eapply eval_Efield_struct. eassumption. rewrite typeof_rx, H1. reflexivity. eassumption.
    rewrite MS. apply (field_offset_g _ _ CE). assumption.
  - generalize (CE id). rewrite H2. destruct ((genv_cenv tge) ! id) as [co'|] eqn:E;
      [|contradiction]. intros (_ & MS & _).
    eapply eval_Efield_union. eassumption. rewrite typeof_rx, H1. reflexivity. eassumption.
    rewrite MS. apply (union_field_offset_g _ _ CE). assumption.
Qed.

Lemma eval_exprlist_g al tys vs :
  eval_exprlist ge e le m al tys vs -> eval_exprlist tge (rkeys e) (rkeys le) m (map rx al) tys vs.
Proof.
  induction 1; cbn [map].
  - constructor.
  - econstructor. apply (proj1 eval_g); eassumption. rewrite typeof_rx; eassumption. assumption.
Qed.

End EXPR.

(** ** Statements, continuations and states *)

Section ST.
Import Clight.

Fixpoint rk (k : cont) : cont :=
  match k with
  | Kstop => Kstop
  | Kseq s k => Kseq (rs s) (rk k)
  | Kloop1 s1 s2 k => Kloop1 (rs s1) (rs s2) (rk k)
  | Kloop2 s1 s2 k => Kloop2 (rs s1) (rs s2) (rk k)
  | Kswitch k => Kswitch (rk k)
  | Kcall o f e le k => Kcall (option_map g o) (rf f) (rkeys e) (rkeys le) (rk k)
  end.

Definition rst (S : state) : state :=
  match S with
  | State f s k e le m => State (rf f) (rs s) (rk k) (rkeys e) (rkeys le) m
  | Callstate fd args k m => Callstate (rfd fd) args (rk k) m
  | Returnstate v k m => Returnstate v (rk k) m
  end.

Lemma call_cont_rk k : call_cont (rk k) = rk (call_cont k).
Proof. induction k; cbn; auto. Qed.

Lemma is_call_rk k : is_call_cont k -> is_call_cont (rk k).
Proof. destruct k; cbn; auto. Qed.

Lemma seq_of_rls ls : seq_of_labeled_statement (rls ls) = rs (seq_of_labeled_statement ls).
Proof. induction ls; cbn; congruence. Qed.

Lemma select_rls n ls : select_switch n (rls ls) = rls (select_switch n ls).
Proof.
  assert (D : forall ls, select_switch_default (rls ls) = rls (select_switch_default ls)).
  { induction ls0 as [|[c|] s ls0 IH]; cbn; auto. }
  assert (C : forall ls, select_switch_case n (rls ls) = option_map rls (select_switch_case n ls)).
  { induction ls0 as [|[c|] s ls0 IH]; cbn; auto. destruct zeq; auto. }
  unfold select_switch. rewrite C. destruct (select_switch_case n ls); cbn; auto.
Qed.

Lemma find_label_rs lbl :
  (forall s k, find_label (g lbl) (rs s) (rk k) =
     option_map (fun sk => (rs (fst sk), rk (snd sk))) (find_label lbl s k)) /\
  (forall ls k, find_label_ls (g lbl) (rls ls) (rk k) =
     option_map (fun sk => (rs (fst sk), rk (snd sk))) (find_label_ls lbl ls k)).
Proof.
  apply Frontend.Temps.stmt_ls_ind; intros; cbn [rs rls find_label find_label_ls]; auto.
  - change (Kseq (rs s0) (rk k)) with (rk (Kseq s0 k)). rewrite H.
    destruct (find_label lbl s (Kseq s0 k)); cbn; auto.
  - rewrite H. destruct (find_label lbl s k); cbn; auto.
  - change (Kloop1 (rs s) (rs s0) (rk k)) with (rk (Kloop1 s s0 k)).
    change (Kloop2 (rs s) (rs s0) (rk k)) with (rk (Kloop2 s s0 k)).
    rewrite H, H0. destruct (find_label lbl s (Kloop1 s s0 k)); cbn; auto.
  - change (Kswitch (rk k)) with (rk (Kswitch k)). apply H.
  - destruct (ident_eq lbl l) as [E|E].
    + subst. rewrite dec_eq_true. reflexivity.
    + rewrite dec_eq_false by (intros F; apply E, inj_g, F). apply H.
  - rewrite seq_of_rls. change (Kseq (rs (seq_of_labeled_statement l)) (rk k))
      with (rk (Kseq (seq_of_labeled_statement l) k)). rewrite H.
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)); cbn; auto.
Qed.

Section ENTRY.
Variables ge tge : genv.
Hypothesis CE : cenv_rn ge tge.

Lemma alloc_g e m vars e' m' :
  alloc_variables ge e m vars e' m' ->
  alloc_variables tge (rkeys e) m (map rv vars) (rkeys e') m'.
Proof.
  induction 1; cbn [map rv fst snd]; econstructor.
  - rewrite (sizeof_g _ _ CE). eassumption.
  - rewrite <- rkeys_set. assumption.
Qed.

Lemma bind_g e m ps vs m' :
  bind_parameters ge e m ps vs m' -> bind_parameters tge (rkeys e) m (map rv ps) vs m'.
Proof.
  induction 1; cbn [map rv fst snd]; econstructor.
  - rewrite rkeys_g. eassumption.
  - apply (assign_g _ _ CE). eassumption.
  - assumption.
Qed.

Lemma blocks_g e : Permutation (blocks_of_env ge e) (blocks_of_env tge (rkeys e)).
Proof.
  unfold blocks_of_env.
  replace (map (block_of_binding tge) (PTree.elements (rkeys e)))
    with (map (block_of_binding ge) (PTree.elements (rkeys e)))
    by (apply map_ext; intros [x [b ty]]; unfold block_of_binding; cbn;
        rewrite (sizeof_g _ _ CE); reflexivity).
  set (ren := fun xv : ident * (block * type) => (g (fst xv), snd xv)).
  replace (map (block_of_binding ge) (PTree.elements e))
    with (map (block_of_binding ge) (map ren (PTree.elements e)))
    by (rewrite map_map; apply map_ext; intros [x [b ty]]; reflexivity).
  apply Permutation_map. apply NoDup_Permutation.
  - apply Locals.nodup_fst. rewrite map_map. cbn.
    rewrite <- (map_map fst g). apply list_map_norepet; [apply PTree.elements_keys_norepet|].
    intros x y _ _ D E. apply D, inj_g, E.
  - apply Locals.nodup_fst. apply PTree.elements_keys_norepet.
  - intros [y v]. rewrite in_map_iff. split.
    + intros ([x w] & E & X). cbn in E. inv E.
      apply PTree.elements_correct. rewrite rkeys_g. apply get_of_elements. exact X.
    + intros Y. apply get_of_elements in Y. rewrite rkeys_get in Y.
      exists (h y, v). split; [unfold ren; cbn [fst snd]; rewrite GH; reflexivity|].
      apply PTree.elements_correct. exact Y.
Qed.

Lemma free_g e m m' : Mem.free_list m (blocks_of_env ge e) = Some m' ->
  Mem.free_list m (blocks_of_env tge (rkeys e)) = Some m'.
Proof. apply Locals.free_list_perm. apply blocks_g. Qed.

Lemma entry_g f vs m e le m' :
  function_entry1 ge f vs m e le m' -> function_entry1 tge (rf f) vs m (rkeys e) (rkeys le) m'.
Proof.
  intros [m1 NR AL BP LE]. econstructor; cbn [rf fn_params fn_vars fn_temps].
  - rewrite !names_rv, <- map_app. apply list_map_norepet; [exact NR|].
    intros x y _ _ D E. apply D, inj_g, E.
  - assert (E0' : rkeys empty_env = empty_env) by apply rkeys_empty.
    rewrite <- map_app, <- E0'. apply alloc_g. exact AL.
  - apply bind_g. exact BP.
  - subst le. rewrite undef_g. reflexivity.
Qed.

End ENTRY.

End ST.

(** ** The simulation *)



(** [ax P S]: if [S] is an external call, the [Callstate] of an [External] function or an
    [Sbuiltin] statement, its external function is in [P].  At the empty table it says what
    [Transport.no_ext] says, that [S] is no external call. *)
Definition ax (P : external_function -> Prop) (S : Clight.state) : Prop :=
  match S with
  | Clight.Callstate (External ef _ _ _) _ _ _ => P ef
  | Clight.State _ (Clight.Sbuiltin _ ef _ _) _ _ _ _ => P ef
  | _ => True
  end.

Lemma ax_true S : ax (fun _ => True) S.
Proof. destruct S as [f s k e le m | fd vs k m | v k m]; [destruct s | destruct fd |]; exact I. Qed.

Section SIM.
Import Clight.
Variables p tp : program.
Hypothesis TR : match_rn p tp.

Let ge := globalenv p.
Let tge := globalenv tp.

Let R : genv_rn ge tge.
Proof. exact (globalenv_rn p tp TR). Qed.

Let SYM : forall x, Genv.find_symbol tge (g x) = Genv.find_symbol ge x.
Proof. exact (gr_symb _ _ R). Qed.

Let CE : cenv_rn ge tge.
Proof. exact (mr_cenv _ _ TR). Qed.

Ltac ev := first
  [ apply (proj1 (eval_g _ _ SYM CE _ _ _)); eassumption
  | apply (proj2 (eval_g _ _ SYM CE _ _ _)); eassumption
  | apply (eval_exprlist_g _ _ SYM CE _ _ _); eassumption ].

(** [step_g_at]: the renaming of globals maps a step of [p] that is not an external call, or
    calls an external function of a table [P] ([ax P]), to a step of [tp] with the renamed
    trace, under [ext_rename_at P].  [globals_sim] takes it at every step ([P] = [fun _ =>
    True], [ext_rename_all]); [TransportCheck.NoExtRn] at a table [A] under [ext_rename_at A],
    and at the empty table with no premise. *)
Lemma step_g_at P (EXTP : ext_rename_at P) S t S' : step1 ge S t S' -> ax P S ->
  step1 tge (rst S) (rtr t) (rst S').
Proof.
  destruct 1; intros NX; cbn [rst rs rk rfd option_map]; rewrite ?rtr_E0.
  - eapply step_assign; try ev. rewrite !typeof_rx; eassumption.
    rewrite typeof_rx. apply (assign_g _ _ CE). eassumption.
  - rewrite rkeys_set. apply step_set. ev.
  - eapply step_call; try ev.
    + rewrite typeof_rx. eassumption.
    + apply (funct_g _ _ R). eassumption.
    + rewrite type_of_rfd. eassumption.
  - rewrite <- opttemp_g. eapply step_builtin; try ev.
    cbn [ax] in NX. apply (EXTP _ _ (senv_g _ _ R) _ NX); assumption.
  - apply step_seq.
  - apply step_skip_seq.
  - apply step_continue_seq.
  - apply step_break_seq.
  - replace (rs (if b then s1 else s2)) with (if b then rs s1 else rs s2) by (destruct b; auto).
    eapply step_ifthenelse; try ev. rewrite typeof_rx. eassumption.
  - apply step_loop.
  - apply step_skip_or_continue_loop1. destruct H; subst; auto.
  - apply step_break_loop1.
  - apply step_skip_loop2.
  - apply step_break_loop2.
  - rewrite <- call_cont_rk. apply step_return_0. apply (free_g _ _ CE). assumption.
  - rewrite <- call_cont_rk. eapply step_return_1; try ev.
    + cbn [rf fn_return]. rewrite typeof_rx. eassumption.
    + apply (free_g _ _ CE). assumption.
  - apply step_skip_call. apply is_call_rk. assumption. apply (free_g _ _ CE). assumption.
  - rewrite <- seq_of_rls, <- select_rls. eapply step_switch; try ev.
    rewrite typeof_rx. assumption.
  - apply step_skip_break_switch. destruct H; subst; auto.
  - apply step_continue_switch.
  - apply step_label.
  - apply step_goto. cbn [rf fn_body]. rewrite call_cont_rk, (proj1 (find_label_rs lbl)).
    match goal with F : find_label _ _ _ = Some _ |- _ => rewrite F end. reflexivity.
  - apply step_internal_function. apply (entry_g _ _ CE). assumption.
  - cbn [ax] in NX. apply step_external_function.
    apply (EXTP _ _ (senv_g _ _ R) _ NX); assumption.
  - rewrite <- opttemp_g. apply step_returnstate.
Qed.

Lemma init_mem_g : Genv.init_mem (program_of_program tp) = Genv.init_mem (program_of_program p).
Proof.
  exact (init_mem_of rfd (program_of_program p) (program_of_program tp) (mr_defs _ _ TR)
           (mr_public _ _ TR)).
Qed.

End SIM.

End INV.

End RN.

(** * The semantics seen through a bijection *)

Section PULL.
Variables (b : bij) (se : Senv.t).

Lemma pull_inj id1 id2 bl : Senv.find_symbol se (fw b id1) = Some bl ->
  Senv.find_symbol se (fw b id2) = Some bl -> id1 = id2.
Proof.
  intros A B. rewrite <- (bw_fw b id1), <- (bw_fw b id2). f_equal.
  eapply Senv.find_symbol_injective; eassumption.
Qed.

Lemma pull_invert_find id bl : option_map (bw b) (Senv.invert_symbol se bl) = Some id ->
  Senv.find_symbol se (fw b id) = Some bl.
Proof.
  destruct (Senv.invert_symbol se bl) as [i|] eqn:I; cbn; intros E; inv E.
  rewrite fw_bw. apply Senv.invert_find_symbol. exact I.
Qed.

Lemma pull_find_invert id bl : Senv.find_symbol se (fw b id) = Some bl ->
  option_map (bw b) (Senv.invert_symbol se bl) = Some id.
Proof. intros F. rewrite (Senv.find_invert_symbol se _ F). cbn. rewrite bw_fw. reflexivity. Qed.

Lemma pull_public id : Senv.public_symbol se (fw b id) = true ->
  exists bl, Senv.find_symbol se (fw b id) = Some bl.
Proof. apply Senv.public_symbol_exists. Qed.

Lemma pull_below id bl : Senv.find_symbol se (fw b id) = Some bl -> Plt bl (Senv.nextblock se).
Proof. apply Senv.find_symbol_below. Qed.

End PULL.

(** [pull b se]: the symbol of [id] is that of [fw b id] in [se]. *)
Definition pull (b : bij) (se : Senv.t) : Senv.t := {|
  Senv.find_symbol := fun id => Senv.find_symbol se (fw b id);
  Senv.public_symbol := fun id => Senv.public_symbol se (fw b id);
  Senv.invert_symbol := fun bl => option_map (bw b) (Senv.invert_symbol se bl);
  Senv.block_is_volatile := Senv.block_is_volatile se;
  Senv.nextblock := Senv.nextblock se;
  Senv.find_symbol_injective := pull_inj b se;
  Senv.invert_find_symbol := pull_invert_find b se;
  Senv.find_invert_symbol := pull_find_invert b se;
  Senv.public_symbol_exists := pull_public b se;
  Senv.find_symbol_below := pull_below b se;
  Senv.block_is_volatile_below := Senv.block_is_volatile_below se |}.

(** [rn_sem b L]: the states and steps of [L]; a step of trace [t] is a step of [L] of trace
    [rtr (fw b) t]. *)
Definition rn_sem (b : bij) (L : semantics) : semantics :=
  @Semantics_gen (Smallstep.state L) (genvtype L)
    (fun ge s t s' => Smallstep.step L ge s (rtr (fw b) t) s')
    (Smallstep.initial_state L) (Smallstep.final_state L) (Smallstep.globalenv L)
    (pull b (symbolenv L)).

(** * The theorem, for every program and every bijection *)

Theorem globals_sim (b : bij) (p tp : Clight.program) :
  match_rn (fw b) p tp -> ext_rename (fw b) ->
  forward_simulation (Clight.semantics1 p) (rn_sem b (Clight.semantics1 tp)).
Proof.
  intros TR EXT.
  pose proof (globalenv_rn (fw b) (bw b) (bw_fw b) p tp TR) as R.
  apply forward_simulation_step with
    (match_states := fun (S S' : Clight.state) => S' = rst (fw b) S).
  - intros id. exact (public_g (fw b) (bw b) (bw_fw b) _ _ R id).
  - intros S H. inv H. exists (Clight.Callstate (rfd (fw b) f) nil Clight.Kstop m0).
    split; [|reflexivity]. econstructor.
    + rewrite (init_mem_g (fw b) (bw b) (bw_fw b) p tp TR). eassumption.
    + rewrite (mr_main _ _ _ TR), (gr_symb _ _ _ R). eassumption.
    + apply (funct_ptr_g _ _ _ R). eassumption.
    + rewrite type_of_rfd. assumption.
  - intros S S' r M H. subst. inv H. constructor.
  - intros S t S1 H S' M. subst. exists (rst (fw b) S1). split; [|reflexivity].
    exact (step_g_at (fw b) (bw b) (bw_fw b) (fw_bw b) p tp TR _ (ext_rename_all _ _ EXT) _ _ _ H (ax_true S)).
Qed.

(** * The boolean checker *)

Lemma function_b_eq f f' : FrontendCompare.function_b f f' = true -> f = f'.
Proof.
  destruct f, f'. unfold FrontendCompare.function_b. cbn. intros H. Temps.to_eq.
  match goal with H : FrontendCompare.stmt_b _ _ = true |- _ => apply Temps.stmt_b_eq in H end.
  subst. reflexivity.
Qed.

Lemma globdef_b_eq d e : FrontendCompare.globdef_b d e = true -> d = e.
Proof.
  destruct d as [[f|ef targs tres cc]|[i init ro vo]];
    destruct e as [[f'|ef' targs' tres' cc']|[i' init' ro' vo']];
    cbn [FrontendCompare.globdef_b FrontendCompare.fundef_b]; intros H; try discriminate.
  - apply function_b_eq in H. subst. reflexivity.
  - Temps.to_eq. reflexivity.
  - unfold FrontendCompare.globvar_b in H. cbn in H. Temps.to_eq. reflexivity.
Qed.

Lemma defs_b_eq l l' : FrontendCompare.defs_b l l' = true -> l = l'.
Proof. exact (Temps.list_b_eq _ _ (Temps.pair_b_eq _ _ _ _ Temps.ident_b_eq globdef_b_eq) l l'). Qed.

Definition co_rn_b (g : ident -> ident) (co co' : composite) : bool :=
  ClightEq.dec_b FrontendCompare.su_eq (co_su co') (co_su co) &&
  FrontendCompare.list_b (ClightEq.dec_b ClightEq.member_eq) (co_members co')
    (map (rm g) (co_members co)) &&
  FrontendCompare.attr_b (co_attr co') (co_attr co) && Z.eqb (co_sizeof co') (co_sizeof co) &&
  Z.eqb (co_alignof co') (co_alignof co) && Nat.eqb (co_rank co') (co_rank co).

Lemma co_rn_b_sound g co co' : co_rn_b g co co' = true -> co_rn g co co'.
Proof.
  unfold co_rn_b, co_rn. intros H. repeat (apply andb_prop in H; destruct H as [H ?]).
  repeat match goal with
  | H : ClightEq.dec_b FrontendCompare.su_eq _ _ = true |- _ => apply ClightEq.dec_b_ok in H
  | H : FrontendCompare.attr_b _ _ = true |- _ => apply ClightEq.dec_b_ok in H
  | H : FrontendCompare.list_b _ _ _ = true |- _ =>
      apply (Temps.list_b_eq _ _ (ClightEq.dec_b_ok _ ClightEq.member_eq)) in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  end.
  repeat split; assumption.
Qed.

Definition cenv_b (g : ident -> ident) (ce ce' : composite_env) : bool :=
  forallb (fun ic => match ce' ! (fst ic) with
                     | Some co' => co_rn_b g (snd ic) co'
                     | None => false
                     end) (PTree.elements ce) &&
  forallb (fun ic => match ce ! (fst ic) with Some _ => true | None => false end)
    (PTree.elements ce').

Lemma cenv_b_sound g ce ce' : cenv_b g ce ce' = true -> cenv_rn g ce ce'.
Proof.
  unfold cenv_b. intros H. apply andb_prop in H as [A B]. rewrite forallb_forall in A, B.
  intros id. destruct (ce ! id) as [co|] eqn:E.
  - specialize (A _ (PTree.elements_correct _ _ E)). cbn [fst snd] in A.
    destruct (ce' ! id) as [co'|]; [apply co_rn_b_sound; exact A|discriminate].
  - destruct (ce' ! id) as [co'|] eqn:F; [|exact I].
    specialize (B _ (PTree.elements_correct _ _ F)). cbn [fst] in B. rewrite E in B.
    discriminate.
Qed.

Lemma swap_swap a b x : Temps.swap a b (Temps.swap a b x) = x.
Proof. unfold Temps.swap. repeat (destruct peq; subst; try congruence). Qed.

Lemma sw_app_inv : forall l y, Temps.sw_app l (Temps.sw_inv l y) = y.
Proof.
  induction l as [|[a b] l IH]; intros y; [reflexivity|].
  cbn [Temps.sw_inv fold_right fst snd]. unfold Temps.sw_app. cbn [fold_left fst snd].
  rewrite swap_swap. exact (IH y).
Qed.

(** [sw_bij l]: the transpositions [l] as a bijection. *)
Definition sw_bij (l : list (ident * ident)) : bij :=
  mkbij (Temps.sw_app l) (Temps.sw_inv l) (Temps.sw_inv_app l) (sw_app_inv l).

(** [check_rn m p tp]: [tp] is [p] renamed by the bijection built from the pairs [m]. *)
Definition check_rn (m : list (ident * ident)) (p tp : Clight.program) : bool :=
  let g := Temps.sw_app (Temps.sw_build m []) in
  FrontendCompare.defs_b (prog_defs tp) (map (rdef g) (prog_defs p)) &&
  FrontendCompare.list_b FrontendCompare.ident_b (prog_public tp) (map g (prog_public p)) &&
  FrontendCompare.ident_b (prog_main tp) (g (prog_main p)) &&
  cenv_b g (prog_comp_env p) (prog_comp_env tp).

Theorem check_rn_sound m p tp : check_rn m p tp = true ->
  match_rn (Temps.sw_app (Temps.sw_build m [])) p tp.
Proof.
  unfold check_rn. cbv zeta. intros H.
  apply andb_prop in H as [H C]. apply andb_prop in H as [H M]. apply andb_prop in H as [D P].
  constructor.
  - exact (defs_b_eq _ _ D).
  - exact (Temps.list_b_eq _ _ Temps.ident_b_eq _ _ P).
  - exact (Temps.ident_b_eq _ _ M).
  - exact (cenv_b_sound _ _ _ C).
Qed.

Theorem check_rn_sim m p tp : check_rn m p tp = true ->
  ext_rename (Temps.sw_app (Temps.sw_build m [])) ->
  forward_simulation (Clight.semantics1 p) (rn_sem (sw_bij (Temps.sw_build m [])) (Clight.semantics1 tp)).
Proof. intros C X. exact (globals_sim (sw_bij _) p tp (check_rn_sound _ _ _ C) X). Qed.

(** [tags_globals_sim]: [Tags.check_tags_sim] (composite tags) then [check_rn_sim] (the other
    identifiers), for all programs [p], [q], [tp] and pairs [mt], [m]. *)
Theorem tags_globals_sim mt m p q tp :
  Tags.check_tags mt p q = true -> check_rn m q tp = true ->
  ext_rename (Temps.sw_app (Temps.sw_build m [])) ->
  forward_simulation (Clight.semantics1 p) (rn_sem (sw_bij (Temps.sw_build m [])) (Clight.semantics1 tp)).
Proof.
  intros T C X. eapply compose_forward_simulations;
    [exact (Tags.check_tags_sim _ _ _ T)|exact (check_rn_sim _ _ _ C X)].
Qed.

(** The instance builder (computed, not proved: [check_rn] decides its output). *)
Definition rcd (g : ident -> ident) (c : composite_definition) : composite_definition :=
  match c with Composite i su ms a => Composite i su (map (rm g) ms) a end.

Definition rename_prog (g : ident -> ident) (p : Clight.program) : Clight.program :=
  match make_program (map (rcd g) (prog_types p)) (map (rdef g) (prog_defs p))
          (map g (prog_public p)) (g (prog_main p)) with
  | OK q => q
  | Error _ => p
  end.

(** [GlobalsAssumptions.v] prints the assumptions of [tags_globals_sim] (this file imports
    [Events], so its Print Assumptions would name CompCert's parameters without their module). *)
