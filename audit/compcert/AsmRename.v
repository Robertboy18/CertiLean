(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Renamed identifiers at assembly: the same behavior, for every program, up to the names in
    the trace (K48 at the export theorems)

  Globals.v's [globals_sim] (frontend/rocq/Globals.v) at CompCert's x86 assembly.  [g] is a map
  of [ident]; [rinstr g], [rfn g], [rfd g], [rgd g]: an instruction, function, function
  definition or global definition with every global identifier renamed by [g]: the symbols of
  [Pmov_rs], [Pjmp_s] and [Pcall_s], the symbol of every addressing mode ([ram]), the globals of
  the builtin arguments of [Pbuiltin] ([rba]: [BA_loadglobal] and [BA_addrglobal]), and the
  symbols of [Init_addrof] ([Globals.ri]); labels, registers, signatures and external
  functions are kept.  [match_asm_rn g p tp]: the definitions of [tp] are those of [p] renamed
  ([map (rdef g)]: the names by [g], the definitions by [rgd g]), and its public names and
  [main] are [p]'s by [g]; [asm_rename g p] is that program ([asm_rename_match]).
  - [asm_rename_sim] (every bijection [b], every [p] and [tp] with [match_asm_rn (fw b) p tp]):
    a forward simulation of [Asm.semantics p] by [Globals.rn_sem b (Asm.semantics tp)] (the
    steps of [tp] with the trace renamed by [fw b]), in lock step with the same states.  Its
    premise is Globals.v's [ext_rename (fw b)] (PREMISES K51): CompCert's two parameters
    [Events.external_functions_sem] and [Events.inline_assembly_sem] do not depend on the
    numbering of identifiers; every other kind of external call is proved so
    ([Globals.external_call_rn]);
  - [asm_rename_terminates]: so a terminating run of [p] of trace [t] and value [r] is one of
    [tp] of trace [rtr (fw b) t] ([C5.rn_terminates]);
  - [terminates_of_behaves] (every semantics): the behavior [Terminates t r] is a terminating
    run of [t] and [r];
  - [output_trace_rtr] (every map): renaming keeps an output trace;
  - [asm_rename_behaves]: when [Asm.semantics p] has the behavior [Terminates t r] with an output
    trace [t], [Asm.semantics tp] has the behavior [Terminates (rtr (fw b) t) r] and no other
    (ShortPath.v's [terminates_behaves_unique] at [Asm.semantics_determinate]).
  The lemmas [symbol_address_ag] to [initial_ag] are Globals.v's lemmas on global environments
  ([genv_rn_of]) at assembly ([agenv_rn]), and the instruction lemmas [find_instr_rfn] to
  [exec_instr_ag] and [step_ag] are new. *)
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events.
From compcert Require Import Smallstep Behaviors.
From compcert Require Asm.
Require Frontend.Globals Frontend.C5.
Require Bridge.BackendCertificateSemantics Bridge.ShortPath.
Import ListNotations.

Section RN.
Variable g : ident -> ident.

(** ** The renaming of an assembly program *)

(** The symbol of an addressing mode. *)
Definition ram (a : Asm.addrmode) : Asm.addrmode :=
  match a with
  | Asm.Addrmode base ofs (inr (id, o)) => Asm.Addrmode base ofs (inr (g id, o))
  | _ => a
  end.

(** The globals of a builtin argument. *)
Fixpoint rba {A : Type} (a : builtin_arg A) : builtin_arg A :=
  match a with
  | BA_loadglobal chunk id ofs => BA_loadglobal chunk (g id) ofs
  | BA_addrglobal id ofs => BA_addrglobal (g id) ofs
  | BA_splitlong hi lo => BA_splitlong (rba hi) (rba lo)
  | BA_addptr a1 a2 => BA_addptr (rba a1) (rba a2)
  | _ => a
  end.

(** Every instruction that names a global or takes an addressing mode, renamed; the others
    are kept. *)
Definition rinstr (i : Asm.instruction) : Asm.instruction :=
  match i with
  | Asm.Pmov_rs rd id => Asm.Pmov_rs rd (g id)
  | Asm.Pmovl_rm rd a => Asm.Pmovl_rm rd (ram a)
  | Asm.Pmovq_rm rd a => Asm.Pmovq_rm rd (ram a)
  | Asm.Pmovl_mr a r1 => Asm.Pmovl_mr (ram a) r1
  | Asm.Pmovq_mr a r1 => Asm.Pmovq_mr (ram a) r1
  | Asm.Pmovsd_fm rd a => Asm.Pmovsd_fm rd (ram a)
  | Asm.Pmovsd_mf a r1 => Asm.Pmovsd_mf (ram a) r1
  | Asm.Pmovss_fm rd a => Asm.Pmovss_fm rd (ram a)
  | Asm.Pmovss_mf a r1 => Asm.Pmovss_mf (ram a) r1
  | Asm.Pfldl_m a => Asm.Pfldl_m (ram a)
  | Asm.Pfstpl_m a => Asm.Pfstpl_m (ram a)
  | Asm.Pflds_m a => Asm.Pflds_m (ram a)
  | Asm.Pfstps_m a => Asm.Pfstps_m (ram a)
  | Asm.Pmovb_mr a r1 => Asm.Pmovb_mr (ram a) r1
  | Asm.Pmovw_mr a r1 => Asm.Pmovw_mr (ram a) r1
  | Asm.Pmovzb_rm rd a => Asm.Pmovzb_rm rd (ram a)
  | Asm.Pmovsb_rm rd a => Asm.Pmovsb_rm rd (ram a)
  | Asm.Pmovzw_rm rd a => Asm.Pmovzw_rm rd (ram a)
  | Asm.Pmovsw_rm rd a => Asm.Pmovsw_rm rd (ram a)
  | Asm.Pleal rd a => Asm.Pleal rd (ram a)
  | Asm.Pleaq rd a => Asm.Pleaq rd (ram a)
  | Asm.Pjmp_s id sg => Asm.Pjmp_s (g id) sg
  | Asm.Pcall_s id sg => Asm.Pcall_s (g id) sg
  | Asm.Pmov_rm_a rd a => Asm.Pmov_rm_a rd (ram a)
  | Asm.Pmov_mr_a a r1 => Asm.Pmov_mr_a (ram a) r1
  | Asm.Pmovsd_fm_a rd a => Asm.Pmovsd_fm_a rd (ram a)
  | Asm.Pmovsd_mf_a a r1 => Asm.Pmovsd_mf_a (ram a) r1
  | Asm.Pbuiltin ef args res => Asm.Pbuiltin ef (map rba args) res
  | Asm.Paddl_mi a n => Asm.Paddl_mi (ram a) n
  | Asm.Pmovb_rm rd a => Asm.Pmovb_rm rd (ram a)
  | Asm.Pmovsq_mr a r1 => Asm.Pmovsq_mr (ram a) r1
  | Asm.Pmovsq_rm rd a => Asm.Pmovsq_rm rd (ram a)
  | Asm.Pmovw_rm rd a => Asm.Pmovw_rm rd (ram a)
  | _ => i
  end.

(** A function with every instruction renamed ([rinstr]); its signature is kept. *)
Definition rfn (f : Asm.function) : Asm.function :=
  Asm.mkfunction (Asm.fn_sig f) (map rinstr (Asm.fn_code f)).

(** A function definition renamed: an internal function by [rfn]; an external function is kept. *)
Definition rfd (fd : Asm.fundef) : Asm.fundef :=
  match fd with Internal f => Internal (rfn f) | External ef => External ef end.

(** A global variable with the symbols of its initial data renamed ([Globals.ri]); its other fields
    are kept: Globals.v's [rvar] at [V = unit], the type of the information on variables of
    assembly programs. *)
Definition rvar (v : globvar unit) : globvar unit :=
  Frontend.Globals.rvar g v.

(** A global definition renamed: a function by [rfd], a variable by [rvar] (Globals.v's [rgd_of] at [rfd]). *)
Definition rgd (d : globdef Asm.fundef unit) : globdef Asm.fundef unit :=
  Frontend.Globals.rgd_of g rfd d.

(** A named global definition renamed: the name by [g], the definition by [rgd]. *)
Definition rdef (d : ident * globdef Asm.fundef unit) : ident * globdef Asm.fundef unit :=
  (g (fst d), rgd (snd d)).

(** [tp] is [p] renamed by [g]. *)
Record match_asm_rn (p tp : Asm.program) : Prop := {
  ma_defs : prog_defs tp = map rdef (prog_defs p);
  ma_public : prog_public tp = map g (prog_public p);
  ma_main : prog_main tp = g (prog_main p) }.

(** The program [p] renamed by [g]. *)
Definition asm_rename (p : Asm.program) : Asm.program :=
  {| prog_defs := map rdef (prog_defs p); prog_public := map g (prog_public p);
     prog_main := g (prog_main p) |}.

(** [asm_rename g p] is [p] renamed by [g], every [p]. *)
Lemma asm_rename_match p : match_asm_rn p (asm_rename p).
Proof. constructor; reflexivity. Qed.

(** ** The code: positions and labels are kept *)

(** The instruction at every position of [rfn f] is the one of [f] renamed. *)
Lemma find_instr_rfn f pos :
  Asm.find_instr pos (Asm.fn_code (rfn f)) = option_map rinstr (Asm.find_instr pos (Asm.fn_code f)).
Proof.
  destruct f as [sg c]. unfold rfn. cbn [Asm.fn_code Asm.fn_sig]. revert pos.
  induction c as [|i c IH]; intros pos; cbn [map Asm.find_instr]; [reflexivity|].
  destruct (zeq pos 0); [reflexivity | exact (IH (pos - 1))].
Qed.

(** Renaming keeps every label of an instruction. *)
Lemma is_label_rinstr lbl i : Asm.is_label lbl (rinstr i) = Asm.is_label lbl i.
Proof. destruct i; reflexivity. Qed.

(** Renaming keeps the position of every label in a code. *)
Lemma label_pos_map lbl c : forall pos, Asm.label_pos lbl pos (map rinstr c) = Asm.label_pos lbl pos c.
Proof.
  induction c as [|i c IH]; intros pos; cbn [map Asm.label_pos]; [reflexivity|].
  rewrite is_label_rinstr. destruct (Asm.is_label lbl i); [reflexivity | apply IH].
Qed.

(** A jump to a label in [rfn f] goes where it goes in [f]. *)
Lemma goto_label_rfn f lbl rs m : Asm.goto_label (rfn f) lbl rs m = Asm.goto_label f lbl rs m.
Proof. unfold Asm.goto_label, rfn. cbn [Asm.fn_code]. rewrite label_pos_map. reflexivity. Qed.

(** ** Global environments (Globals.v's [genv_rn_of] at assembly) *)

(** [tge] is [ge] renamed by [g] (Globals.v's [genv_rn_of] at [rgd]): the symbol of [g x] in
    [tge] is that of [x] in [ge], the definition at every block is the one of [ge] renamed by
    [rgd], and the next block and the public names (by [g]) agree ([Globals.gr_symb] to
    [Globals.gr_public]). *)
Definition agenv_rn (ge tge : Asm.genv) : Prop := @Frontend.Globals.genv_rn_of g _ _ rgd ge tge.

Section GE.
Variables ge tge : Asm.genv.
Hypothesis R : agenv_rn ge tge.

(** The address of [g x] in [tge] is that of [x] in [ge]. *)
Lemma symbol_address_ag x o : Genv.symbol_address tge (g x) o = Genv.symbol_address ge x o.
Proof. unfold Genv.symbol_address. rewrite (Frontend.Globals.gr_symb _ _ _ R). reflexivity. Qed.

(** [symbol_address_ag] at the symbol environments. *)
Lemma senv_symbol_address_ag x o :
  Senv.symbol_address (Genv.to_senv tge) (g x) o = Senv.symbol_address (Genv.to_senv ge) x o.
Proof. exact (symbol_address_ag x o). Qed.

(** A function of [ge] at a block is, renamed by [rfd], the function of [tge] at that block. *)
Lemma funct_ptr_ag bl fd : Genv.find_funct_ptr ge bl = Some fd ->
  Genv.find_funct_ptr tge bl = Some (rfd fd).
Proof. exact (Frontend.Globals.funct_ptr_of g rfd R bl fd). Qed.

(** A block is volatile in [tge] exactly when it is in [ge]. *)
Lemma volatile_ag bl : Genv.block_is_volatile tge bl = Genv.block_is_volatile ge bl.
Proof. exact (Frontend.Globals.volatile_of g rfd R bl). Qed.

(** Storing an initial datum renamed in [tge] gives the memory of storing it in [ge]. *)
Lemma store_init_data_ag m bl pos i :
  Genv.store_init_data tge m bl pos (Frontend.Globals.ri g i) = Genv.store_init_data ge m bl pos i.
Proof. exact (Frontend.Globals.store_init_data_of g R m bl pos i). Qed.

(** [store_init_data_ag] at a list of initial data. *)
Lemma store_init_data_list_ag l : forall m bl pos,
  Genv.store_init_data_list tge m bl pos (map (Frontend.Globals.ri g) l) =
  Genv.store_init_data_list ge m bl pos l.
Proof. exact (Frontend.Globals.store_init_data_list_of g R l). Qed.

(** Allocating a global definition renamed in [tge] gives the memory of allocating it in [ge]. *)
Lemma alloc_global_ag m d : Genv.alloc_global tge m (rdef d) = Genv.alloc_global ge m d.
Proof. exact (Frontend.Globals.alloc_global_of g rfd R m d). Qed.

(** [alloc_global_ag] at a list of global definitions. *)
Lemma alloc_globals_ag l : forall m,
  Genv.alloc_globals tge m (map rdef l) = Genv.alloc_globals ge m l.
Proof. exact (Frontend.Globals.alloc_globals_of g rfd R l). Qed.

(** ** One instruction *)

(** An addressing mode renamed has in [tge] the value it has in [ge] (32-bit mode). *)
Lemma eval_addrmode32_ag a rs : Asm.eval_addrmode32 tge (ram a) rs = Asm.eval_addrmode32 ge a rs.
Proof.
  destruct a as [base ofs [n|[id o]]]; unfold Asm.eval_addrmode32; cbn [ram];
    rewrite ?symbol_address_ag; reflexivity.
Qed.

(** An addressing mode renamed has in [tge] the value it has in [ge] (64-bit mode). *)
Lemma eval_addrmode64_ag a rs : Asm.eval_addrmode64 tge (ram a) rs = Asm.eval_addrmode64 ge a rs.
Proof.
  destruct a as [base ofs [n|[id o]]]; unfold Asm.eval_addrmode64; cbn [ram];
    rewrite ?symbol_address_ag; reflexivity.
Qed.

(** An addressing mode renamed has in [tge] the value it has in [ge]. *)
Lemma eval_addrmode_ag a rs : Asm.eval_addrmode tge (ram a) rs = Asm.eval_addrmode ge a rs.
Proof. unfold Asm.eval_addrmode. rewrite eval_addrmode32_ag, eval_addrmode64_ag. reflexivity. Qed.

(** A load at an addressing mode renamed runs in [tge] as in [ge]. *)
Lemma exec_load_ag chunk m a rs rd :
  Asm.exec_load tge chunk m (ram a) rs rd = Asm.exec_load ge chunk m a rs rd.
Proof. unfold Asm.exec_load. rewrite eval_addrmode_ag. reflexivity. Qed.

(** A store at an addressing mode renamed runs in [tge] as in [ge]. *)
Lemma exec_store_ag chunk m a rs r1 destroyed :
  Asm.exec_store tge chunk m (ram a) rs r1 destroyed = Asm.exec_store ge chunk m a rs r1 destroyed.
Proof. unfold Asm.exec_store. rewrite eval_addrmode_ag. reflexivity. Qed.

(** Every instruction of a function runs the same in [tge] renamed as in [ge]. *)
Lemma exec_instr_ag f i rs m :
  Asm.exec_instr tge (rfn f) (rinstr i) rs m = Asm.exec_instr ge f i rs m.
Proof.
  destruct i; cbn [rinstr Asm.exec_instr];
    rewrite ?exec_load_ag, ?exec_store_ag, ?eval_addrmode32_ag, ?eval_addrmode64_ag,
      ?symbol_address_ag, ?goto_label_rfn; try reflexivity.
  (* [Pjmptbl]: [goto_label] under the binders of two matches *)
  all: match goal with |- context [match ?x with _ => _ end] => destruct x end;
    cbv beta iota; try reflexivity.
  all: match goal with |- context [match ?x with _ => _ end] => destruct x end;
    cbv beta iota; [apply goto_label_rfn | reflexivity].
Qed.

(** A builtin argument evaluates in [tge], renamed by [rba], to the value it has in [ge]. *)
Lemma eval_builtin_arg_ag {A : Type} (e : A -> val) sp m a v :
  eval_builtin_arg (Genv.to_senv ge) e sp m a v -> eval_builtin_arg (Genv.to_senv tge) e sp m (rba a) v.
Proof.
  induction 1; cbn [rba]; try rewrite <- senv_symbol_address_ag; constructor;
    try rewrite senv_symbol_address_ag; assumption.
Qed.

(** [eval_builtin_arg_ag] at a list of builtin arguments. *)
Lemma eval_builtin_args_ag {A : Type} (e : A -> val) sp m al vl :
  eval_builtin_args (Genv.to_senv ge) e sp m al vl ->
  eval_builtin_args (Genv.to_senv tge) e sp m (map rba al) vl.
Proof.
  unfold eval_builtin_args. induction 1; cbn [map]; constructor; auto using eval_builtin_arg_ag.
Qed.

(** Every step of [ge] is a step of [tge] renamed, with the trace renamed. *)
Lemma step_ag (SR : Frontend.Globals.senv_rn g (Genv.to_senv ge) (Genv.to_senv tge))
    (EXT : Frontend.Globals.ext_rename g) S t S' :
  Asm.step ge S t S' -> Asm.step tge S (Frontend.Globals.rtr g t) S'.
Proof.
  destruct 1 as [bl ofs f i rs m rs' m' PC FF FI EI
                |bl ofs f ef args res rs m vargs tr vres rs' m' PC FF FI EA EC E
                |bl ef args res rs m tr rs' m' PC FF EA EC E].
  - rewrite Frontend.Globals.rtr_E0.
    apply (Asm.exec_step_internal tge bl ofs (rfn f) (rinstr i) rs m rs' m' PC (funct_ptr_ag _ _ FF)).
    + rewrite find_instr_rfn, FI. reflexivity.
    + rewrite exec_instr_ag. exact EI.
  - apply (Asm.exec_step_builtin tge bl ofs (rfn f) ef (map rba args) res rs m vargs
             (Frontend.Globals.rtr g tr) vres rs' m' PC (funct_ptr_ag _ _ FF)).
    + rewrite find_instr_rfn, FI. reflexivity.
    + exact (eval_builtin_args_ag _ _ _ _ _ EA).
    + exact (Frontend.Globals.external_call_rn g _ _ SR EXT _ _ _ _ _ _ EC).
    + exact E.
  - apply (Asm.exec_step_external tge bl ef args res rs m (Frontend.Globals.rtr g tr) rs' m' PC
             (funct_ptr_ag _ _ FF) EA).
    + exact (Frontend.Globals.external_call_rn g _ _ SR EXT _ _ _ _ _ _ EC).
    + exact E.
Qed.

End GE.

End RN.

(** ** At a bijection *)

Section B.
Variable b : Frontend.Globals.bij.

(** Adding a named definition to [ge], and the definition renamed to [tge], keeps [agenv_rn]
    at [fw b]. *)
Lemma add_global_ag ge tge id gd : agenv_rn (Frontend.Globals.fw b) ge tge ->
  agenv_rn (Frontend.Globals.fw b) (Genv.add_global ge (id, gd))
    (Genv.add_global tge (Frontend.Globals.fw b id, rgd (Frontend.Globals.fw b) gd)).
Proof.
  exact (Frontend.Globals.add_global_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.bw_fw b) (rd := rgd (Frontend.Globals.fw b)) ge tge id gd).
Qed.

(** [add_global_ag] at a list of named definitions. *)
Lemma add_globals_ag l : forall ge tge, agenv_rn (Frontend.Globals.fw b) ge tge ->
  agenv_rn (Frontend.Globals.fw b) (Genv.add_globals ge l)
    (Genv.add_globals tge (map (rdef (Frontend.Globals.fw b)) l)).
Proof.
  exact (Frontend.Globals.add_globals_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.bw_fw b) (rd := rgd (Frontend.Globals.fw b)) l).
Qed.

(** The global environment of [tp] is that of [p] renamed when [tp] is [p] renamed by [fw b]. *)
Lemma globalenv_ag p tp : match_asm_rn (Frontend.Globals.fw b) p tp ->
  agenv_rn (Frontend.Globals.fw b) (Genv.globalenv p) (Genv.globalenv tp).
Proof.
  intros M.
  exact (Frontend.Globals.globalenv_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.bw_fw b) (rd := rgd (Frontend.Globals.fw b))
           p tp (ma_defs _ _ _ M) (ma_public _ _ _ M)).
Qed.

Section GEB.
Variables ge tge : Asm.genv.
Hypothesis R : agenv_rn (Frontend.Globals.fw b) ge tge.

(** The symbol of [y] in [tge] is that of [bw b y] in [ge]. *)
Lemma symb_bw_ag y : Genv.find_symbol tge y = Genv.find_symbol ge (Frontend.Globals.bw b y).
Proof.
  exact (Frontend.Globals.symb_h_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.fw_bw b) R y).
Qed.

(** [fw b x] is public in [tge] exactly when [x] is public in [ge]. *)
Lemma public_ag x : Genv.public_symbol tge (Frontend.Globals.fw b x) = Genv.public_symbol ge x.
Proof.
  exact (Frontend.Globals.public_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.bw_fw b) R x).
Qed.

(** The name of every block in [tge] is its name in [ge] by [fw b]. *)
Lemma invert_ag bl :
  Genv.invert_symbol tge bl = option_map (Frontend.Globals.fw b) (Genv.invert_symbol ge bl).
Proof.
  exact (Frontend.Globals.invert_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.fw_bw b) R bl).
Qed.

(** The symbol environment of [tge] is that of [ge] renamed by [fw b] (Globals.v's [senv_rn]). *)
Lemma senv_ag : Frontend.Globals.senv_rn (Frontend.Globals.fw b) (Genv.to_senv ge) (Genv.to_senv tge).
Proof.
  exact (Frontend.Globals.senv_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.bw_fw b) (Frontend.Globals.fw_bw b) (rfd (Frontend.Globals.fw b)) R).
Qed.

End GEB.

(** A program renamed by [fw b] has the initial memory of the program. *)
Lemma init_mem_ag p tp : match_asm_rn (Frontend.Globals.fw b) p tp ->
  Genv.init_mem tp = Genv.init_mem p.
Proof.
  intros M.
  exact (Frontend.Globals.init_mem_of (Frontend.Globals.fw b) (Frontend.Globals.bw b)
           (Frontend.Globals.bw_fw b) (rfd (Frontend.Globals.fw b))
           p tp (ma_defs _ _ _ M) (ma_public _ _ _ M)).
Qed.

(** An initial state of [p] is an initial state of [tp] when [tp] is [p] renamed by [fw b]. *)
Lemma initial_ag p tp S : match_asm_rn (Frontend.Globals.fw b) p tp ->
  Asm.initial_state p S -> Asm.initial_state tp S.
Proof.
  intros M H.
  assert (E : Genv.symbol_address (Genv.globalenv tp) (prog_main tp) Ptrofs.zero =
              Genv.symbol_address (Genv.globalenv p) (prog_main p) Ptrofs.zero).
  { rewrite (ma_main _ _ _ M). exact (symbol_address_ag _ _ _ (globalenv_ag p tp M) _ _). }
  inv H.
  match goal with I : Genv.init_mem p = Some ?m |- _ =>
    pose proof (Asm.initial_state_intro tp m (eq_trans (init_mem_ag p tp M) I)) as J end.
  cbv zeta in J. rewrite E in J. exact J.
Qed.

(** THE SIMULATION, for every bijection [b] and every two programs [p] and [tp] with
    [match_asm_rn (fw b) p tp]: [Asm.semantics tp] seen through [b] simulates
    [Asm.semantics p] in lock step, under Globals.v's [ext_rename (fw b)]. *)
Theorem asm_rename_sim p tp :
  match_asm_rn (Frontend.Globals.fw b) p tp -> Frontend.Globals.ext_rename (Frontend.Globals.fw b) ->
  forward_simulation (Asm.semantics p) (Frontend.Globals.rn_sem b (Asm.semantics tp)).
Proof.
  intros M EXT. pose proof (globalenv_ag p tp M) as R.
  apply forward_simulation_step with (match_states := fun (S S' : Asm.state) => S' = S).
  - intros id. exact (public_ag _ _ R id).
  - intros S H. exists S. split; [exact (initial_ag p tp S M H) | reflexivity].
  - intros S S' r E H. subst. exact H.
  - intros S t S1 H S' E. subst. exists S1. split; [|reflexivity].
    exact (step_ag _ _ _ R (senv_ag _ _ R) EXT _ _ _ H).
Qed.

(** A terminating run of [p] of trace [t] and value [r] is one of [tp] of trace [t] renamed. *)
Theorem asm_rename_terminates p tp t r :
  match_asm_rn (Frontend.Globals.fw b) p tp -> Frontend.Globals.ext_rename (Frontend.Globals.fw b) ->
  Bridge.BackendCertificateSemantics.lean_terminates (Asm.semantics p) t r ->
  Bridge.BackendCertificateSemantics.lean_terminates (Asm.semantics tp) (Frontend.Globals.rtr (Frontend.Globals.fw b) t) r.
Proof.
  intros M EXT T. apply Frontend.C5.rn_terminates.
  exact (Bridge.BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
    (Bridge.BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ (asm_rename_sim p tp M EXT))
    t r T).
Qed.

End B.

(** ** Behaviors *)

(** Renaming keeps an output trace, every map [g]. *)
Lemma output_trace_rtr g t : output_trace t -> output_trace (Frontend.Globals.rtr g t).
Proof.
  induction t as [|e t IH]; cbn; [auto|]. intros [E O]. split; [|exact (IH O)].
  destruct e; exact E.
Qed.

(** The behavior [Terminates t r] is a terminating run, every semantics. *)
Lemma terminates_of_behaves (L : semantics) t r :
  program_behaves L (Terminates t r) -> Bridge.BackendCertificateSemantics.lean_terminates L t r.
Proof.
  intros H. inv H.
  match goal with B : state_behaves _ _ _ |- _ => inv B end.
  match goal with St : star _ _ _ _ _ |- _ => destruct (star_starN St) as [n N] end.
  econstructor; eassumption.
Qed.

(** For every bijection [b], every [p] and [tp] with [match_asm_rn (fw b) p tp] and every output
    trace [t]: under [ext_rename (fw b)], when [Asm.semantics p] has the behavior [Terminates t r],
    [Asm.semantics tp] has the behavior [Terminates (rtr (fw b) t) r] and no other. *)
Theorem asm_rename_behaves (b : Frontend.Globals.bij) p tp t r :
  match_asm_rn (Frontend.Globals.fw b) p tp -> Frontend.Globals.ext_rename (Frontend.Globals.fw b) ->
  program_behaves (Asm.semantics p) (Terminates t r) -> output_trace t ->
  program_behaves (Asm.semantics tp) (Terminates (Frontend.Globals.rtr (Frontend.Globals.fw b) t) r) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
     beh = Terminates (Frontend.Globals.rtr (Frontend.Globals.fw b) t) r).
Proof.
  intros M X B O.
  exact (Bridge.ShortPath.terminates_behaves_unique _ _ r
    (asm_rename_terminates b p tp t r M X (terminates_of_behaves _ t r B))
    (output_trace_rtr _ t O) (Asm.semantics_determinate tp)).
Qed.
