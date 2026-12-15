/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Eval
import CompCert4Lean.Prototype.Services

/-!
# Certificate oracles as tables

CompCert's register allocation and its block enumeration are oracles whose answers the compiler
checks (`Allocation.check_function`, `Linearize.enumerate`). This module gives, for every program
and every configuration:
- `rtl`: the RTL program that the driver passes to register allocation;
- `internals`: the internal functions of a program, in the order of its definitions;
- `allocations` and `orders`: the tables of the answers that `Allocator.regalloc` and
  `Prototype.enumeration` give for each internal function, which compiled code evaluates
  (`def_eval`);
- `allocation` and `enumeration`: the oracles that look a function up in such a table, by the
  decidable equality of RTL and LTL functions (derived here, with the `ToExpr` instances of RTL
  syntax that the closed terms of the tables need);
- the kernel variants `Tunneling.tunnel_program.kernel` and `transf_clight_program.kernel` with
  `transf_clight_program.kernel_eq` (`#kernel_variant`), which let the kernel evaluate the whole
  compiler.

The kernel then checks a compile equation at the oracles of the tables of one program by
evaluation (for example `Compiled.compile` and `Witness.compiled`).
-/

open Lean CompCert4Lean CompCert4Lean.Backend CompCert4Lean.Driver CompCert4Lean.Driver.Compiler
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST CompCert4Lean.Lib CompCert4Lean.Lib.Maps

namespace CertiLean

instance : ToExpr Registers.reg := inferInstanceAs (ToExpr positive)
instance : ToExpr RTL.node := inferInstanceAs (ToExpr positive)
deriving instance ToExpr for RTL.instruction
instance : ToExpr RTL.code := inferInstanceAs (ToExpr (PTree.tree RTL.instruction))
deriving instance ToExpr for RTL.function

instance : DecidableEq Registers.reg := inferInstanceAs (DecidableEq positive)
instance : DecidableEq RTL.node := inferInstanceAs (DecidableEq positive)
instance : DecidableEq LTL.node := inferInstanceAs (DecidableEq positive)
deriving instance DecidableEq for builtin_res
deriving instance DecidableEq for PTree.tree'
deriving instance DecidableEq for PTree.tree
deriving instance DecidableEq for RTL.instruction
instance : DecidableEq RTL.code := inferInstanceAs (DecidableEq (PTree.tree RTL.instruction))
deriving instance DecidableEq for RTL.function
deriving instance DecidableEq for LTL.instruction
instance : DecidableEq LTL.bblock := inferInstanceAs (DecidableEq (List LTL.instruction))
instance : DecidableEq LTL.code := inferInstanceAs (DecidableEq (PTree.tree LTL.bblock))
deriving instance DecidableEq for LTL.function

namespace Oracles

variable (cfg : CompCert4Lean.Config.CompilerConfig) (selection : Selection.SelectionOracle)
  (inlining : Inlining.InliningConfig)

/-- The RTL program that `transf_clight_program cfg selection inlining` passes to register
allocation on `p` (every program): the stages before it, as in the driver (without the identity
stages `print` and `time`). -/
def rtl (p : Cfrontend.Clight.program) : Common.Errors.res RTL.program :=
  let p := apply_partial _ _ (.OK p) (Cfrontend.SimplLocals.transf_program cfg)
  let p := apply_partial _ _ p Cfrontend.Cshmgen.transl_program
  let p := apply_partial _ _ p Cfrontend.Cminorgen.transl_program
  let p := apply_partial _ _ p (Selection.sel_program cfg selection)
  let p := apply_partial _ _ p RTLgen.transl_program
  let p := apply_total _ _ p
    (total_if (fun _ => Compopts.optim_tailcalls cfg) (Tailcall.transf_program cfg))
  let p := apply_partial _ _ p (Inlining.transf_program inlining)
  let p := apply_total _ _ p Renumber.transf_program
  let p := apply_total _ _ p
    (total_if (fun _ => Compopts.optim_constprop cfg) (Constprop.transf_program cfg))
  let p := apply_total _ _ p
    (total_if (fun _ => Compopts.optim_constprop cfg) Renumber.transf_program)
  let p := apply_partial _ _ p
    (partial_if (fun _ => Compopts.optim_CSE cfg) (CSE.transf_program cfg))
  let p := apply_partial _ _ p
    (partial_if (fun _ => Compopts.optim_redundancy cfg) (Deadcode.transf_program cfg))
  apply_partial _ _ p Unusedglob.transform_program

/-- The internal functions of a program, in the order of its definitions (none for an error). -/
def internals {F V : Type} : Common.Errors.res (program (fundef F) V) → List F
  | .OK p => p.prog_defs.filterMap fun d => match d.2 with
      | .Gfun (.Internal f) => some f
      | _ => none
  | .Error _ => []

/-- The register-allocation oracle of a table: the answer of the first entry of `table` whose
function is `f`, an error for a function that is not in `table`. -/
def allocation (table : List (RTL.function × LTL.function)) : Allocation.RegallocOracle := fun f =>
  match table.lookup f with
  | some tf => .OK tf
  | none => .Error []

/-- The enumeration service of a table: the block order of the first entry of `table` whose
function is `f`, the empty order for a function that is not in `table`. -/
def enumeration (table : List (LTL.function × List LTL.node)) : Linearize.EnumerationService :=
  fun f => (table.lookup f).getD []

/-- The allocation table of `p`: each internal function of `rtl cfg selection inlining p` with its
register allocation by `Allocator.regalloc cfg {}`, for the functions where it succeeds. -/
def allocations (p : Cfrontend.Clight.program) : List (RTL.function × LTL.function) :=
  (internals (rtl cfg selection inlining p)).filterMap fun f =>
    match Allocator.regalloc cfg {} f with
    | .OK tf => some (f, tf)
    | .Error _ => none

/-- The enumeration table of `p` after register allocation by the oracle of `table`: each internal
function of the tunneled LTL program with its block order by `Prototype.enumeration`. -/
def orders (table : List (RTL.function × LTL.function)) (p : Cfrontend.Clight.program) :
    List (LTL.function × List LTL.node) :=
  (internals (apply_total _ _ (apply_partial _ _ (rtl cfg selection inlining p)
    (Allocation.transf_program cfg (allocation table))) Tunneling.tunnel_program)).map fun f =>
      (f, Prototype.enumeration f)

end Oracles

end CertiLean

/--
info: CompCert4Lean.Backend.Tunneling.tunnel_program.kernel: 22 variants; WellFounded.fix in [CompCert4Lean.Lib.UnionFind.UF.repr,
 _private.CompCert4Lean.Backend.Tunneling.0.CompCert4Lean.Backend.Tunneling.recordCondsCore]
-/
#guard_msgs in
#kernel_variant CompCert4Lean.Backend.Tunneling.tunnel_program

/-- info: CompCert4Lean.Driver.Compiler.transf_clight_program.kernel: 3 variants; WellFounded.fix in [] -/
#guard_msgs in
#kernel_variant reuse CompCert4Lean.Driver.Compiler.transf_clight_program
