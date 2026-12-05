(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/rows/RowVal_Certify2_classify.v (at Make(Row) = Endpoint_Certify2_classify.RowC):
   Make(Row) at the row Certify2_classifyWrap, one program. Definitions and one equation, no claim:
   - [cminorsel_closed] and [cminorsel_closed_eq]: the row's CminorSel program (passes 1-4,
     Row2_Certify2_classify.cminorsel_out) as a closed term, each stuck Cminortyping call computed by
     WfFunction.wf_value (Row3_Certify2_classify's [cminortyping_unstick_in]); [rtl_closed]: RowC.C3's RTLgen at it
     (pass 5, RowCClight_Certify2_classify's [rtlgen_C]);
   - [rtl6], [ltl7], [ltl8], [lin9], [lin10], [mach12], [asm13]: the programs after each prefix of
     RowC.Compiler.transf_rtl_program (RowCVal_Certify2_classify's prefixC6 .. prefixC13; the numbering of the
     passes of transf_clight_program: 1-5 SimplLocals, Cshmgen, Cminorgen, Selection, RTLgen; 6 the RTL
     passes up to Unused globals; 7 Allocation; 8 Tunneling; 9 Linearize; 10 CleanupLabels; 11
     Debugvar (off at the row); 12 Stacking; 13 Asmgen), computed here by vm_compute of the prefix with
     CompCert's opaque iterations replaced by computing copies (pattern substitutions;
     CountedLoop.up too, AccIter's countedloop_up_c).
   They are values only: RowCPass6-10_Certify2_classify.v and RowCRtl_Certify2_classify.v prove that each prefix of RowC at
   [rtl_closed] gives them, with rewrites by proved equations, and RowCClight_Certify2_classify.v that RowC's
   transf_clight_program sends Certify2_classifyWrap.prog to [asm13]. Each value is a closed term of CompCert's own
   syntax types, so another instance (params/at) proves its passes against the same values. *)
From Stdlib Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps Errors AST Compiler.
From compcert Require CminorSel RTL LTL Linear Mach Asm RTLtyping Iteration Postorder Kildall Liveness ValueDomain.
From compcert Require Renumber Unusedglob Linearize CleanupLabels Asmgen.
From LeanCodegenParams Require Import WfFunction AccIter Endpoint_Certify2_classify.
From LeanCodegenParams Require Row2_Certify2_classify RowCVal_Certify2_classify.
From LeanCodegenParams Require Import Row3_Certify2_classify.
Local Open Scope string_scope.

(** The row's CminorSel program (passes 1-4, Row2_Certify2_classify.cminorsel_out) as a closed
    term: its equation computed, each stuck Cminortyping call computed by WfFunction.wf_value
    (Row3_Certify2_classify's [cminortyping_unstick_in]). *)
Definition cminorsel_closed : CminorSel.program.
Proof.
  remember Row2_Certify2_classify.cminorsel_out as p eqn:Hp.
  vm_compute in Hp. cminortyping_unstick_in Hp.
  match type of Hp with _ = ?v => exact v end.
Defined.

Lemma cminorsel_closed_eq : Row2_Certify2_classify.cminorsel_out = cminorsel_closed.
Proof.
  remember Row2_Certify2_classify.cminorsel_out as p eqn:Hp.
  vm_compute in Hp. cminortyping_unstick_in Hp. subst p. vm_compute. reflexivity.
Qed.

Definition rtl_closed : RTL.program :=
  ltac:(let v := eval vm_compute in
          (match RowC.C3.RTLgen.transl_program cminorsel_closed with
           | OK p => p
           | Error _ => {| AST.prog_defs := nil; AST.prog_public := nil; AST.prog_main := 1%positive |}
           end) in exact v).

(** ** The closed values *)
Ltac take_ok v := lazymatch v with OK ?q => exact q | Error ?m => fail 0 "Error:" m | _ => fail 0 "stuck" end.

(** Prefix 6: [p6_rw], then
    vm_compute. ValueAnalysis's transfer down to ValueDomain's inval_after and inval_before
    unfolded too and their CountedLoop.up replaced by AccIter's [countedloop_up_c], so the VM never
    stops at Zwf_up_well_founded (a stuck store state that the analysis joins at each later node). *)
Definition rtl6 : RTL.program :=
  ltac:(let t := eval unfold RowCVal_Certify2_classify.prefixC6 in (RowCVal_Certify2_classify.prefixC6 rtl_closed) in
        let t := eval cbv delta [Renumber.transf_program Renumber.transf_fundef Renumber.transf_function RowC.C5.Constprop.transf_program RowC.C5.Constprop.transf_fundef RowC.C5.Constprop.transf_function RowC.C5.ValueAnalysis.analyze RowC.C5.Liveness.last_uses RowC.C5.Liveness.analyze RowC.C5.Liveness.DS.fixpoint RowC.C5.Liveness.DS.DS.fixpoint_nodeset RowC.C5.Liveness.DS.DS.fixpoint_from RowC.C5.ValueAnalysis.romem_for RowC.C5.ValueAnalysis.alloc_global RowC.C5.ValueAnalysis.store_init_data_list RowC.C5.ValueAnalysis.store_init_data RowC.C5.ValueAnalysis.DS.fixpoint RowC.C5.ValueAnalysis.DS.fixpoint_from Unusedglob.transform_program Unusedglob.used_globals RowC.C5.ValueAnalysis.transfer' RowC.C5.ValueAnalysis.transfer RowC.C5.ValueAnalysis.transfer_builtin RowC.C5.ValueDomain.storev compcert.backend.ValueDomain.store compcert.backend.ValueDomain.storebytes compcert.backend.ValueDomain.ablock_store compcert.backend.ValueDomain.ablock_storebytes compcert.backend.ValueDomain.inval_after compcert.backend.ValueDomain.inval_before] beta in t in
        let t := eval pattern (@Iteration.PrimIter.iterate) in t in
        let t := match t with ?h _ => constr:(h (@primiter_iterate_c)) end in
        let t := eval cbv beta in t in
        let t := eval pattern (@Postorder.postorder) in t in
        let t := match t with ?h _ => constr:(h postorder_c) end in
        let t := eval cbv beta in t in
        let t := eval pattern (@Iteration.CountedLoop.up) in t in
        let t := match t with ?h _ => constr:(h (@countedloop_up_c)) end in
        let t := eval cbv beta in t in
        let v := eval vm_compute in t in take_ok v).

(** Prefix 7, Allocation: as UGH8b's [p7_rw] (RTLtyping's solve_constraints at its fuel-1000
    iteration), then vm_compute. *)
Definition ltl7 : LTL.program :=
  ltac:(let t := eval cbv delta [RowC.C6.Allocation.transf_program RowC.C6.Allocation.transf_fundef
                                 RowC.C6.Allocation.transf_function RowC.C6.Allocation.check_function
                                 RowC.C6.Allocation.analyze RowC.C6.Allocation.DS.fixpoint_allnodes
                                 RowC.C6.Allocation.DS.DS.fixpoint_allnodes RowC.C6.Allocation.DS.DS.fixpoint_from
                                 RowC.C6.RTLtyping.type_function compcert.backend.RTLtyping.type_function
                                 compcert.backend.RTLtyping.S.solve] beta
          in (RowC.C6.Allocation.transf_program rtl6) in
        let t := eval pattern (@Iteration.PrimIter.iterate) in t in
        let t := match t with ?h _ => constr:(h (@primiter_iterate_c)) end in
        let t := eval cbv beta in t in
        let t := eval pattern (compcert.backend.RTLtyping.S.solve_constraints) in t in
        let t := match t with ?h _ => constr:(h (fun e => Recdef.iter _ 1000
                   compcert.backend.RTLtyping.S.solve_constraints_F
                   compcert.backend.RTLtyping.S.solve_constraints e)) end in
        let t := eval cbv beta in t in
        let v := eval vm_compute in t in take_ok v).

(** Prefix 8, Tunneling: as UGH8b's [p8_rw] (record_conds at its fuel-1000 iteration, each union-find
    record's proof behind Acc_intro_generator 30), then vm_compute. *)
Definition ltl8 : LTL.program :=
  ltac:(let t := eval cbv delta [RowC.C6.Tunneling.tunnel_program RowC.C6.Tunneling.tunnel_fundef
                                 RowC.C6.Tunneling.tunnel_function RowC.C6.Tunneling.record_gotos] beta
          in (RowC.C6.Tunneling.tunnel_program ltl7) in
        let t := eval pattern (RowC.C6.Tunneling.record_conds) in t in
        let t := match t with ?h _ => constr:(h (fun cu => Recdef.iter _ 1000 RowC.C6.Tunneling.record_conds_F
                                                             RowC.C6.Tunneling.record_conds cu)) end in
        let t := eval cbv delta [RowC.C6.Tunneling.record_conds_F RowC.C6.Tunneling.record_conds_1
                                 RowC.C6.Tunneling.record_cond RowC.C6.Tunneling.record_branches
                                 RowC.C6.Tunneling.record_branch RowC.C6.Tunneling.U.union] beta in t in
        let t := eval pattern (RowC.C6.Tunneling.U.identify) in t in
        let t := match t with ?h _ => constr:(h (fun uf a b H N =>
                   let r := RowC.C6.Tunneling.U.identify uf a b H N in
                   RowC.C6.Tunneling.U.mk (RowC.C6.Tunneling.U.m r)
                                        (@Acc_intro_generator _ _ 30 (RowC.C6.Tunneling.U.mwf r)))) end in
        let t := eval cbv beta in t in
        let t := eval pattern (RowC.C6.Tunneling.U.empty) in t in
        let t := match t with ?h _ => constr:(h (RowC.C6.Tunneling.U.mk (RowC.C6.Tunneling.U.m RowC.C6.Tunneling.U.empty)
                   (@Acc_intro_generator _ _ 30 (RowC.C6.Tunneling.U.mwf RowC.C6.Tunneling.U.empty)))) end in
        let t := eval cbv beta in t in
        let v := eval vm_compute in t in exact v).

(** Prefix 9, Linearize: as UGH8b's [p9_rw], then vm_compute. *)
Definition lin9 : Linear.program :=
  ltac:(let t := eval cbv delta [RowC.C6.Linearize.transf_program RowC.C6.Linearize.transf_fundef
                                 RowC.C6.Linearize.transf_function RowC.C6.Linearize.enumerate
                                 compcert.backend.Linearize.reachable compcert.backend.Linearize.reachable_aux
                                 compcert.backend.Linearize.DS.fixpoint compcert.backend.Linearize.DS.fixpoint_from] beta
          in (RowC.C6.Linearize.transf_program ltl8) in
        let t := eval pattern (@Iteration.PrimIter.iterate) in t in
        let t := match t with ?h _ => constr:(h (@primiter_iterate_c)) end in
        let t := eval cbv beta in t in
        let v := eval vm_compute in t in take_ok v).

(** Prefixes 10-13: vm_compute alone (Debugvar is off at the row: Row.debug tt = false). *)
Definition lin10 : Linear.program := ltac:(let v := eval vm_compute in (CleanupLabels.transf_program lin9) in exact v).
Definition mach12 : Mach.program := ltac:(let v := eval vm_compute in (RowC.C6.Stacking.transf_program lin10) in take_ok v).
Definition asm13 : Asm.program := ltac:(let v := eval vm_compute in (Asmgen.transf_program mach12) in take_ok v).
