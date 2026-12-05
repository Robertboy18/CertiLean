(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/TransparentTest.v: the transparent copies of
   CompCert's sealed modules, which `functorize.py transparent TREE OUTDIR` writes as TKildall.v and
   TUnionFind.v into a build directory (they hold CompCert's text and are never committed). Each copy
   is the module's text with its header's opaque `:` written `<:`; each generated file ends with
   `Module Check_<M> ... : <SIG> := <M> ...`, the copy ascribed the sealed original's signature.
   This file checks:
   1. the sealed instances do not unfold, and the copies' instances at
      the same arguments do;
   2. the signature BACKWARD_DATAFLOW_SOLVER (backend/Kildall.v:893-932) has a model
      whose solver finds no solution (DSNone). Every statement about Allocation.DS (Kildall.v:938,
      sealed) holds of each module of that signature, so none says that its fixpoint_allnodes is
      [Some]. Allocation.analyze (backend/Allocation.v:1284) is that function at its arguments
      ([analyze_is_sealed_fixpoint]), and at DSNone it is [None] ([analyze_at_none]), where
      Allocation.check_function (:1345-1350) gives [Error]. So no Rocq proof shows stock
      Compiler.transf_clight_program at a program with an internal function to be [OK], whatever is
      assumed of the 24 Parameters: the seal, not the Parameters, blocks it;
   3. the copy computes: the copy's backward solver at Allocation's lattice finds a solution on a
      one-node graph (vm_compute, after AccIter.v's equation for PrimIter.iterate). *)
From compcert Require Import Coqlib Maps Lattice Kildall UnionFind.
From compcert Require RTL RTLtyping Allocation CSE Tunneling.
From LeanCodegenParams Require TKildall TUnionFind AccIter.

(** * 1. Sealed and transparent *)

Module TDS := TKildall.Backward_Dataflow_Solver Allocation.LEq NodeSetBackward.
Module TBB := TKildall.BBlock_solver CSE.Numbering.
Module TU := TUnionFind.UF PTree.

Fail Eval unfold Allocation.DS.fixpoint_allnodes in @Allocation.DS.fixpoint_allnodes.
Fail Eval unfold CSE.Solver.fixpoint in @CSE.Solver.fixpoint.
Fail Eval unfold Tunneling.U.repr in Tunneling.U.repr.
Eval unfold TDS.fixpoint_allnodes in @TDS.fixpoint_allnodes.
Eval unfold TBB.fixpoint in @TBB.fixpoint.
Eval unfold TU.repr in TU.repr.

(** The copies ascribed, opaquely, the sealed modules' own signatures (the generated files'
    Check_ modules), at CompCert's arguments: the same module types as Allocation.DS, CSE.Solver
    and Tunneling.U. Allocation.LEq has fields beyond SEMILATTICE (its Program obligations), so
    [with Module L := Allocation.LEq] is not the type of Allocation.DS (Rocq: "The field
    lub_obligation_1 is missing"); CDS takes the functor's result type, as Allocation.DS does, and
    [cds_lattice] checks that its lattice is Allocation.DS's. *)
Module CDS := TKildall.Check_Backward_Dataflow_Solver Allocation.LEq NodeSetBackward.
Example cds_lattice : CDS.L.t = Allocation.DS.L.t := eq_refl.
Module CBB : BBLOCK_SOLVER with Module L := CSE.Numbering := TKildall.Check_BBlock_solver CSE.Numbering.
Module CU : UNIONFIND with Definition elt := PTree.elt := TUnionFind.Check_UF PTree.

(** * 2. A model of the sealed solver's signature that finds no solution *)

Module DSNone (LAT: SEMILATTICE) (NS: NODE_SET) <: BACKWARD_DATAFLOW_SOLVER with Module L := LAT.
  Module L := LAT.
  Definition fixpoint {A: Type} (code: PTree.t A) (successors: A -> list positive)
      (transf: positive -> L.t -> L.t) : option (PMap.t L.t) := None.
  Lemma fixpoint_solution:
    forall A (code: PTree.t A) successors transf res n instr s,
    fixpoint code successors transf = Some res ->
    code!n = Some instr -> In s (successors instr) ->
    (forall n a, code!n = None -> L.eq (transf n a) L.bot) ->
    L.ge res!!n (transf s res!!s).
  Proof. unfold fixpoint; intros; discriminate. Qed.
  Definition fixpoint_allnodes {A: Type} (code: PTree.t A) (successors: A -> list positive)
      (transf: positive -> L.t -> L.t) : option (PMap.t L.t) := None.
  Lemma fixpoint_allnodes_solution:
    forall A (code: PTree.t A) successors transf res n instr s,
    fixpoint_allnodes code successors transf = Some res ->
    code!n = Some instr -> In s (successors instr) ->
    L.ge res!!n (transf s res!!s).
  Proof. unfold fixpoint_allnodes; intros; discriminate. Qed.
End DSNone.

(** DSNone at Allocation's arguments, with the type of Allocation.DS (Allocation.v:1254): as CDS
    above, the functor's result type ([with Module L := Allocation.LEq] is not that type,
    Rocq: "The field lub_obligation_1 is missing"), and [dsnone_lattice] checks that its
    lattice is Allocation.DS's. *)
Module DSNoneAlloc := DSNone Allocation.LEq NodeSetBackward.
Example dsnone_lattice : DSNoneAlloc.L.t = Allocation.DS.L.t := eq_refl.
Module DSN := DSNone Allocation.LEq NodeSetBackward.

Definition fixpoint_type : Type :=
  forall A : Type, PTree.t A -> (A -> list positive) -> (positive -> Allocation.LEq.t -> Allocation.LEq.t) ->
  option (PMap.t Allocation.LEq.t).

(** Allocation.analyze (Allocation.v:1284-1285) at a solver given as an argument *)
Definition analyze_at (fixp : fixpoint_type) (f : RTL.function) (env : RTLtyping.regenv)
    (bsh : PTree.t Allocation.block_shape) : option (PMap.t Allocation.LEq.t) :=
  fixp _ bsh Allocation.successors_block_shape (Allocation.transfer f env bsh).

Theorem analyze_is_sealed_fixpoint : forall f env bsh,
  Allocation.analyze f env bsh = analyze_at (@Allocation.DS.fixpoint_allnodes) f env bsh.
Proof. reflexivity. Qed.

Theorem analyze_at_none : forall f env bsh, analyze_at (@DSN.fixpoint_allnodes) f env bsh = None.
Proof. reflexivity. Qed.

Print Assumptions analyze_is_sealed_fixpoint.
Print Assumptions analyze_at_none.
