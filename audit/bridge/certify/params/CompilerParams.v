(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The 24 [Parameter]s that CompCert 3.18's [transf_clight_program] reads, as module types
    (../README.md, "The compilation equation at a row", option 2)

    [CompilerParameters]: the 24, each at the type of its [Parameter] in the 3.18 tree
    ([driver/Compopts.v:21-46] without [thumb], [x86_64/Archi.v:65], [driver/Compiler.v:77-81],
    [x86/SelectOp.v:54], [backend/Inlining.v:30-34], [backend/Selection.v:290,369],
    [backend/RTLgen.v:542], [backend/Linearize.v:97], [backend/Allocation.v:1355]).  [Stock] gives
    each one as CompCert's own [Parameter], so the kernel checks that every type is CompCert's.

    [RecordedParameters]: the 20 of them that a row file (record-params.py rocq) gives as closed
    values recorded from one ccomp-cert compilation: the 9 switches, [win64], the 5 print hooks,
    [symbol_is_relocatable], [inlining_info], [inlining_analysis], [should_inline] and
    [compile_switch].  The other four ([regalloc], [enumerate_aux], [more_likely],
    [if_conversion_heuristic]) are recorded as answers, not as Rocq terms.

    Nothing here is a theorem about [transf_clight_program]: CompCert reads its [Parameter]s, not
    these modules, so the compilation equation at a row stays open (the README's option 2 also
    needs CompCert's [Parameter]s turned into a functor argument). *)

From Stdlib Require Import ZArith List Bool.
From compcert Require Import Coqlib Maps AST Errors Switch.
From compcert Require Clight Cminor CminorSel RTL LTL Mach.
From compcert Require Compopts Archi SelectOp Inlining Selection RTLgen Linearize Allocation Compiler.

Module Type CompilerParameters.
  Parameter optim_for_size : unit -> bool.
  Parameter propagate_float_constants : unit -> bool.
  Parameter generate_float_constants : unit -> bool.
  Parameter va_strict : unit -> bool.
  Parameter optim_tailcalls : unit -> bool.
  Parameter optim_constprop : unit -> bool.
  Parameter optim_CSE : unit -> bool.
  Parameter optim_redundancy : unit -> bool.
  Parameter debug : unit -> bool.
  Parameter win64 : bool.
  Parameter print_Clight : Clight.program -> unit.
  Parameter print_Cminor : Cminor.program -> unit.
  Parameter print_RTL : Z -> RTL.program -> unit.
  Parameter print_LTL : LTL.program -> unit.
  Parameter print_Mach : Mach.program -> unit.
  Parameter symbol_is_relocatable : ident -> bool.
  Parameter inlining_info : Type.
  Parameter inlining_analysis : RTL.program -> inlining_info.
  Parameter should_inline : inlining_info -> ident -> RTL.function -> bool.
  Parameter compile_switch : Z -> nat -> table -> comptree.
  Parameter if_conversion_heuristic :
    ident -> Cminor.expr -> Cminor.expr -> Cminor.expr -> AST.typ -> CminorSel.stmt -> bool.
  Parameter more_likely : CminorSel.condexpr -> CminorSel.stmt -> CminorSel.stmt -> bool.
  Parameter enumerate_aux : LTL.function -> PMap.t bool -> list LTL.node.
  Parameter regalloc : RTL.function -> res LTL.function.
End CompilerParameters.

Module Stock <: CompilerParameters.
  Definition optim_for_size := Compopts.optim_for_size.
  Definition propagate_float_constants := Compopts.propagate_float_constants.
  Definition generate_float_constants := Compopts.generate_float_constants.
  Definition va_strict := Compopts.va_strict.
  Definition optim_tailcalls := Compopts.optim_tailcalls.
  Definition optim_constprop := Compopts.optim_constprop.
  Definition optim_CSE := Compopts.optim_CSE.
  Definition optim_redundancy := Compopts.optim_redundancy.
  Definition debug := Compopts.debug.
  Definition win64 := Archi.win64.
  Definition print_Clight := Compiler.print_Clight.
  Definition print_Cminor := Compiler.print_Cminor.
  Definition print_RTL := Compiler.print_RTL.
  Definition print_LTL := Compiler.print_LTL.
  Definition print_Mach := Compiler.print_Mach.
  Definition symbol_is_relocatable := SelectOp.symbol_is_relocatable.
  Definition inlining_info := Inlining.inlining_info.
  Definition inlining_analysis := Inlining.inlining_analysis.
  Definition should_inline := Inlining.should_inline.
  Definition compile_switch := Selection.compile_switch.
  Definition if_conversion_heuristic := Selection.if_conversion_heuristic.
  Definition more_likely := RTLgen.more_likely.
  Definition enumerate_aux := Linearize.enumerate_aux.
  Definition regalloc := Allocation.regalloc.
End Stock.

Module Type RecordedParameters.
  Parameter optim_for_size : unit -> bool.
  Parameter propagate_float_constants : unit -> bool.
  Parameter generate_float_constants : unit -> bool.
  Parameter va_strict : unit -> bool.
  Parameter optim_tailcalls : unit -> bool.
  Parameter optim_constprop : unit -> bool.
  Parameter optim_CSE : unit -> bool.
  Parameter optim_redundancy : unit -> bool.
  Parameter debug : unit -> bool.
  Parameter win64 : bool.
  Parameter print_Clight : Clight.program -> unit.
  Parameter print_Cminor : Cminor.program -> unit.
  Parameter print_RTL : Z -> RTL.program -> unit.
  Parameter print_LTL : LTL.program -> unit.
  Parameter print_Mach : Mach.program -> unit.
  Parameter symbol_is_relocatable : ident -> bool.
  Parameter inlining_info : Type.
  Parameter inlining_analysis : RTL.program -> inlining_info.
  Parameter should_inline : inlining_info -> ident -> RTL.function -> bool.
  Parameter compile_switch : Z -> nat -> table -> comptree.
End RecordedParameters.

(** The 20 are a part of the 24: CompCert's own [Parameter]s fit the smaller type too. *)
Module StockRecorded : RecordedParameters := Stock.

(** Equality of switch tables, for a row file's [compile_switch] lookup. *)
Fixpoint table_eqb (a b : table) : bool :=
  match a, b with
  | nil, nil => true
  | (k, n) :: a', (k', n') :: b' => Z.eqb k k' && Nat.eqb n n' && table_eqb a' b'
  | _, _ => false
  end.

(** * The key of [more_likely]'s arguments

    A row file's [more_likely] is a table from this key of its three arguments to the answer that
    ccomp-cert's [RTLgen.more_likely] gave (record-params.py's RTLgenaux.ml lines compute the
    same key in OCaml and write it beside the answer).  The key is our own function: a hash of the
    constructors of the condition and of the two statements, in preorder; it reads no identifier,
    constant or operator.  CompCert's heuristic ([backend/RTLgenaux.ml:70-115]) is not copied,
    here or in record-params.py.  A record where one key has two answers is refused. *)
Definition key_mix (h t : Z) : Z := Z.modulo (Z.add (Z.mul h 31%Z) t) 1000000007%Z.

Fixpoint key_expr (h : Z) (e : CminorSel.expr) {struct e} : Z :=
  match e with
  | CminorSel.Evar _ => key_mix h 1%Z
  | CminorSel.Eop _ el => key_exprlist (key_mix h 2%Z) el
  | CminorSel.Eload _ _ el => key_exprlist (key_mix h 3%Z) el
  | CminorSel.Econdition c a b => key_expr (key_expr (key_condexpr (key_mix h 4%Z) c) a) b
  | CminorSel.Elet a b => key_expr (key_expr (key_mix h 5%Z) a) b
  | CminorSel.Eletvar _ => key_mix h 6%Z
  | CminorSel.Ebuiltin _ el => key_exprlist (key_mix h 7%Z) el
  | CminorSel.Eexternal _ _ el => key_exprlist (key_mix h 8%Z) el
  end
with key_exprlist (h : Z) (el : CminorSel.exprlist) {struct el} : Z :=
  match el with
  | CminorSel.Enil => key_mix h 9%Z
  | CminorSel.Econs a l => key_exprlist (key_expr (key_mix h 10%Z) a) l
  end
with key_condexpr (h : Z) (c : CminorSel.condexpr) {struct c} : Z :=
  match c with
  | CminorSel.CEcond _ el => key_exprlist (key_mix h 11%Z) el
  | CminorSel.CEcondition a b c => key_condexpr (key_condexpr (key_condexpr (key_mix h 12%Z) a) b) c
  | CminorSel.CElet a c => key_condexpr (key_expr (key_mix h 13%Z) a) c
  end.

Fixpoint key_exitexpr (h : Z) (x : CminorSel.exitexpr) : Z :=
  match x with
  | CminorSel.XEexit _ => key_mix h 14%Z
  | CminorSel.XEjumptable a _ => key_expr (key_mix h 15%Z) a
  | CminorSel.XEcondition c a b => key_exitexpr (key_exitexpr (key_condexpr (key_mix h 16%Z) c) a) b
  | CminorSel.XElet a x => key_exitexpr (key_expr (key_mix h 17%Z) a) x
  end.

Definition key_eos (h : Z) (e : CminorSel.expr + ident) : Z :=
  match e with
  | inl a => key_expr (key_mix h 18%Z) a
  | inr _ => key_mix h 19%Z
  end.

Fixpoint key_stmt (h : Z) (s : CminorSel.stmt) : Z :=
  match s with
  | CminorSel.Sskip => key_mix h 21%Z
  | CminorSel.Sassign _ a => key_expr (key_mix h 22%Z) a
  | CminorSel.Sstore _ _ al a => key_expr (key_exprlist (key_mix h 23%Z) al) a
  | CminorSel.Scall _ _ eos al => key_exprlist (key_eos (key_mix h 24%Z) eos) al
  | CminorSel.Stailcall _ eos al => key_exprlist (key_eos (key_mix h 25%Z) eos) al
  | CminorSel.Sbuiltin _ _ al => key_mix (key_mix h 26%Z) (Z.of_nat (List.length al))
  | CminorSel.Sseq a b => key_stmt (key_stmt (key_mix h 27%Z) a) b
  | CminorSel.Sifthenelse c a b => key_stmt (key_stmt (key_condexpr (key_mix h 28%Z) c) a) b
  | CminorSel.Sloop a => key_stmt (key_mix h 29%Z) a
  | CminorSel.Sblock a => key_stmt (key_mix h 30%Z) a
  | CminorSel.Sexit _ => key_mix h 31%Z
  | CminorSel.Sswitch x => key_exitexpr (key_mix h 32%Z) x
  | CminorSel.Sreturn None => key_mix h 33%Z
  | CminorSel.Sreturn (Some a) => key_expr (key_mix h 34%Z) a
  | CminorSel.Slabel _ a => key_stmt (key_mix h 35%Z) a
  | CminorSel.Sgoto _ => key_mix h 36%Z
  end.

(** Each branch without the [Sskip] halves of its sequences: a row file reads
    the Clight program that [export/ExportClight.ml] prints, and that printer writes
    [Ssequence Sskip s] and [Ssequence s Sskip] as [s] ([:104-107]).  So the row's CminorSel
    branches are ccomp's up to such [Sskip]s, and the key reads both the same way. *)
Fixpoint skip_norm (s : CminorSel.stmt) : CminorSel.stmt :=
  match s with
  | CminorSel.Sseq a b =>
      match skip_norm a, skip_norm b with
      | CminorSel.Sskip, b' => b'
      | a', CminorSel.Sskip => a'
      | a', b' => CminorSel.Sseq a' b'
      end
  | CminorSel.Sifthenelse c a b => CminorSel.Sifthenelse c (skip_norm a) (skip_norm b)
  | CminorSel.Sloop a => CminorSel.Sloop (skip_norm a)
  | CminorSel.Sblock a => CminorSel.Sblock (skip_norm a)
  | CminorSel.Slabel l a => CminorSel.Slabel l (skip_norm a)
  | s => s
  end.

Definition more_likely_key (c : CminorSel.condexpr) (ifso ifnot : CminorSel.stmt) : Z :=
  key_stmt (key_stmt (key_condexpr 0%Z c) (skip_norm ifso)) (skip_norm ifnot).

(** The keys of a program's [Sifthenelse] statements: RTLgen calls [more_likely] once at each
    ([backend/RTLgen.v:603]), with its condition and its two branches.  A row file checks that
    each is in its table. *)
Fixpoint ifs_keys (s : CminorSel.stmt) : list Z :=
  match s with
  | CminorSel.Sseq a b => List.app (ifs_keys a) (ifs_keys b)
  | CminorSel.Sifthenelse c a b => cons (more_likely_key c a b) (List.app (ifs_keys a) (ifs_keys b))
  | CminorSel.Sloop a | CminorSel.Sblock a | CminorSel.Slabel _ a => ifs_keys a
  | _ => nil
  end.

Definition program_ifs_keys (p : CminorSel.program) : list Z :=
  List.flat_map (fun idg => match snd idg with
                            | Gfun (Internal f) => ifs_keys (CminorSel.fn_body f)
                            | _ => nil
                            end) (prog_defs p).
