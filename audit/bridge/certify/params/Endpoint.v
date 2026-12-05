(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/Endpoint.v: the
   statements that connect method (i), CompCert as the functor Make(PARAMS) of
   audit/bridge/certify/params/functorize.py, to CompCert's own Parameters.

   (i) The parameter-agreement premise. [Agreement P R] states that two values of the 24
   CompilerParameters give the same answers at the arguments listed in a [queries] record. At
   P = CompilerParams.Stock (each field is CompCert's own Parameter, CompilerParams.v:57-82) and
   R = a row's recorded values, [Agreement Stock R].agree q is a premise about the oracles that
   ccomp-cert ran: at each argument where the row's compilation asks a Parameter, CompCert's
   Parameter (whose value is the OCaml code that extraction attaches) returns the recorded answer.
   The printers have no field: [Compiler.print] discards their result (driver/Compiler.v:102).

   Satisfiability (NON-VACUITY): [AgreeSelf R].agree_self proves [Agreement R R].agree q for
   every q, so a premise [Agreement Stock R].agree q holds when CompCert's Parameters take the
   recorded values R: the recorded values themselves are a model.

   Nothing here is assumed: every statement is a Definition, and the one theorem is Qed. *)
From Stdlib Require Import ZArith List Bool.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Errors Switch.
From compcert Require Cminor CminorSel RTL LTL.
From LeanCodegenParams Require Import CompilerParams.

(** The nine switches of type [unit -> bool] (CompilerParams.v's first nine fields). *)
Inductive flag : Type :=
  | F_optim_for_size | F_propagate_float_constants | F_generate_float_constants | F_va_strict
  | F_optim_tailcalls | F_optim_constprop | F_optim_CSE | F_optim_redundancy | F_debug.

(** The arguments at which one compilation asks each Parameter: the switches it reads, whether
    it reads [win64], and the arguments of each call of the other twelve (the three of
    [Inlining] as one: [should_inline (inlining_analysis p) id f]). *)
Record queries : Type := {
  q_flags : list flag;
  q_win64 : bool;
  q_symbol : list ident;
  q_inline : list (RTL.program * ident * RTL.function);
  q_switch : list (Z * nat * table);
  q_ifconv : list (ident * Cminor.expr * Cminor.expr * Cminor.expr * AST.typ * CminorSel.stmt);
  q_likely : list (CminorSel.condexpr * CminorSel.stmt * CminorSel.stmt);
  q_enum : list (LTL.function * PMap.t bool);
  q_regalloc : list RTL.function
}.

Module Agreement (P R : CompilerParameters).
  Definition flag_of_P (fl : flag) : unit -> bool :=
    match fl with
    | F_optim_for_size => P.optim_for_size | F_propagate_float_constants => P.propagate_float_constants
    | F_generate_float_constants => P.generate_float_constants | F_va_strict => P.va_strict
    | F_optim_tailcalls => P.optim_tailcalls | F_optim_constprop => P.optim_constprop
    | F_optim_CSE => P.optim_CSE | F_optim_redundancy => P.optim_redundancy | F_debug => P.debug
    end.
  Definition flag_of_R (fl : flag) : unit -> bool :=
    match fl with
    | F_optim_for_size => R.optim_for_size | F_propagate_float_constants => R.propagate_float_constants
    | F_generate_float_constants => R.generate_float_constants | F_va_strict => R.va_strict
    | F_optim_tailcalls => R.optim_tailcalls | F_optim_constprop => R.optim_constprop
    | F_optim_CSE => R.optim_CSE | F_optim_redundancy => R.optim_redundancy | F_debug => R.debug
    end.
  Definition agree (q : queries) : Prop :=
    (forall fl, In fl (q_flags q) -> flag_of_P fl tt = flag_of_R fl tt) /\
    (q_win64 q = true -> P.win64 = R.win64) /\
    (forall id, In id (q_symbol q) -> P.symbol_is_relocatable id = R.symbol_is_relocatable id) /\
    (forall p id f, In (p, id, f) (q_inline q) ->
       P.should_inline (P.inlining_analysis p) id f = R.should_inline (R.inlining_analysis p) id f) /\
    (forall m d t, In (m, d, t) (q_switch q) -> P.compile_switch m d t = R.compile_switch m d t) /\
    (forall i a b c ty s, In (i, a, b, c, ty, s) (q_ifconv q) ->
       P.if_conversion_heuristic i a b c ty s = R.if_conversion_heuristic i a b c ty s) /\
    (forall c s1 s2, In (c, s1, s2) (q_likely q) -> P.more_likely c s1 s2 = R.more_likely c s1 s2) /\
    (forall f r, In (f, r) (q_enum q) -> P.enumerate_aux f r = R.enumerate_aux f r) /\
    (forall f, In f (q_regalloc q) -> P.regalloc f = R.regalloc f).
End Agreement.

(** NON-VACUITY: every agreement premise holds at P = R. *)
Module AgreeSelf (R : CompilerParameters).
  Module A := Agreement R R.
  Theorem agree_self : forall q, A.agree q.
  Proof. intro q. unfold A.agree. repeat split; intros; reflexivity. Qed.
End AgreeSelf.

(** The arguments of [RTLgen.more_likely]: RTLgen asks it once at each [Sifthenelse] of a
    function body (backend/RTLgen.v:603), in the order of CompilerParams.ifs_keys. *)
Fixpoint ifs (s : CminorSel.stmt) : list (CminorSel.condexpr * CminorSel.stmt * CminorSel.stmt) :=
  match s with
  | CminorSel.Sseq a b => ifs a ++ ifs b
  | CminorSel.Sifthenelse c a b => (c, a, b) :: (ifs a ++ ifs b)
  | CminorSel.Sloop a | CminorSel.Sblock a | CminorSel.Slabel _ a => ifs a
  | _ => nil
  end.

Definition program_ifs (p : CminorSel.program) : list (CminorSel.condexpr * CminorSel.stmt * CminorSel.stmt) :=
  List.flat_map (fun idg => match snd idg with
                            | Gfun (Internal f) => ifs (CminorSel.fn_body f)
                            | _ => nil
                            end) (prog_defs p).

(** The arguments of [Inlining.should_inline]: [add_globdef] asks it once at each internal
    function of the program that [Inlining.transf_program] receives (backend/Inlining.v:36-47). *)
Definition inline_queries (p : RTL.program) : list (RTL.program * ident * RTL.function) :=
  List.flat_map (fun idg => match snd idg with
                            | Gfun (Internal f) => [(p, fst idg, f)]
                            | _ => nil
                            end) (prog_defs p).
