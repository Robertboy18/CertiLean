/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.CallChain.Leaf
import LeanCodegen.EndToEnd.FieldOf.Field
import LeanCodegen.EndToEnd.WrapOf.Callee
import LeanCodegen.EndToEnd.ToneOf.Callee
import LeanCodegen.EndToEnd.EmptyByte
import LeanCodegen.EndToEnd.KeepOpt
import LeanCodegen.EndToEnd.MkPair32
import LeanCodegen.EndToEnd.FirstExport.Execution
import LeanCodegen.EndToEnd.JoinLit.Execution
import LeanCodegen.EndToEnd.FlipLoop.Execution
import LeanCodegen.EndToEnd.ShiftLoop.Execution
import LeanCodegen.EndToEnd.ParameterEntry
import LeanCodegen.EndToEnd.Call.Helpers

/-!
# The C locals of the example modules

The injectivity of the C locals (`localNamesInjective`) of CallChain, FieldOf, WrapOf, ToneOf,
EmptyByte, KeepOpt, MkPair32, FirstExport and JoinLit follows from `localNamesInjective_of_nodup`
(EndToEnd/ParameterEntry.lean) and a kernel check that the C names of the local table are pairwise
different, as at FlipLoop and ShiftLoop. The `example`s below restate the retired hand lemmas of
those modules (and `lookup_eq_none_of_not_mem`, last), each in its module's namespace and with its
module's `open`s: the evaluations of the local table by `kernel_rfl`, and the case splits on the
locals (`context_local_eq`, `directContext_local_eq`) from `local_mem_keys` or
`local_mem_localCNames` and a kernel check over the local table.

The retired `localNamesInjective` theorems of those modules and of FlipLoop and ShiftLoop are each
the same application of `localNamesInjective_of_nodup` to a kernel check of the local table, and
each use applies that theorem in place. The last `example` of each namespace below restates one of
them.

The retired `context_local_x1` and `context_local_x4` of CallChain, FieldOf and WrapOf are each a
kernel evaluation of one local of the emitter context, used only as the `localEmission` (or
`argumentEmission`) field of a parameter origin, which runs that evaluation in place by
`kernel_rfl`. Their statements are the `example`s before those of `context_local_x2` and
`context_local_x5` below.
-/

/-- Decidable equality of local ids, by their names, for the kernel checks below. -/
local instance : DecidableEq Lean.FVarId := fun left right =>
  decidable_of_iff (left.name = right.name) (by cases left; cases right; simp)

namespace LeanCodegenTest.EndToEnd.LocalNames

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd

/--
A local that has the C local `name` in a context whose C names come from `locals` is paired with
`name` in `localCNames locals`.
-/
theorem local_mem_localCNames {directContext : Direct.Context} {locals : Resolve.LocalTable}
    (localName_eq :
      ∀ fvarId, directContext.localName fvarId = Resolve.surfaceLocalName? locals fvarId)
    {fvarId : FVarId} {name : String} {type : Surface.CType}
    (emitted : directContext.local fvarId = .ok (.local name type)) :
    (fvarId, name) ∈ localCNames locals := by
  obtain ⟨_, _, _, shape, lookup, _⟩ := Direct.Context.local_certificate emitted
  cases shape
  rw [localName_eq] at lookup
  exact mem_localCNames lookup

/-- A local that has a C local in such a context is one of the keys of `locals`. -/
theorem local_mem_keys {directContext : Direct.Context} {locals : Resolve.LocalTable}
    (localName_eq :
      ∀ fvarId, directContext.localName fvarId = Resolve.surfaceLocalName? locals fvarId)
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : directContext.local fvarId = .ok expression) :
    fvarId ∈ (localCNames locals).map Prod.fst := by
  obtain ⟨_, _, _, shape, _, _⟩ := Direct.Context.local_certificate emitted
  cases shape
  exact List.mem_map_of_mem (local_mem_localCNames localName_eq emitted)

end LeanCodegenTest.EndToEnd.LocalNames

namespace LeanCodegen.EndToEnd.CallChain

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- The original statement of `context_local_x1` in `CallChain.Leaf`. -/
example :
    (resolved.context runtime).local (uniqFVarId 1) = .ok (.local "v_x_1_" .uint8) := by
  kernel_rfl

/-- The original statement of `context_local_x2` in `CallChain.Leaf`. -/
example :
    (resolved.context runtime).local (uniqFVarId 2) =
      .ok (.local "v___x_2_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x3` in `CallChain.Leaf`. -/
example :
    (resolved.context runtime).local (uniqFVarId 3) =
      .ok (.local "v___x_3_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x4` in `CallChain.Leaf`. -/
example :
    (resolved.context runtime).local (uniqFVarId 4) = .ok (.local "v_x_4_" .uint8) := by
  kernel_rfl

/-- The original statement of `context_local_x5` in `CallChain.Leaf`. -/
example :
    (resolved.context runtime).local (uniqFVarId 5) =
      .ok (.local "v___x_5_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x6` in `CallChain.Leaf`. -/
example :
    (resolved.context runtime).local (uniqFVarId 6) = .ok (.local "v_x_6_" .uint8) := by
  kernel_rfl

/-- The original statement of `context_local_x7` in `CallChain.Leaf`. -/
example :
    (resolved.context runtime).local (uniqFVarId 7) =
      .ok (.local "v___x_7_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `params_keys` in `CallChain.Leaf`. -/
example :
    resolved.internalized.locals.params.map Prod.fst =
      [uniqFVarId 1, uniqFVarId 6, uniqFVarId 4] := by
  kernel_rfl

/-- The original statement of `letDecls_keys` in `CallChain.Leaf`. -/
example :
    resolved.internalized.locals.letDecls.map Prod.fst =
      [uniqFVarId 2, uniqFVarId 5, uniqFVarId 7, uniqFVarId 3] := by
  kernel_rfl

/-- The original statement of `funDecls_eq` in `CallChain.Leaf`. -/
example : resolved.internalized.locals.funDecls = [] := by
  kernel_rfl

/-- The original statement of `context_local_eq` in `CallChain.Leaf`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : (resolved.context runtime).local fvarId = .ok expression) :
    fvarId = uniqFVarId 1 ∨ fvarId = uniqFVarId 2 ∨ fvarId = uniqFVarId 3 ∨
      fvarId = uniqFVarId 4 ∨ fvarId = uniqFVarId 5 ∨ fvarId = uniqFVarId 6 ∨
        fvarId = uniqFVarId 7 := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `CallChain.Leaf`,
one application of `localNamesInjective_of_nodup`.
-/
example (declaration : Decl .impure) :
    LocalNamesInjective
      (FunctionContext.forDeclaration (resolved.context runtime) declaration) :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.CallChain

namespace LeanCodegen.EndToEnd.FieldOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- The original statement of `context_local_x1` in `FieldOf.Field`. -/
example :
    (resolved.context runtime).local (uniqFVarId 1) =
      .ok (.local "v_p_1_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x2` in `FieldOf.Field`. -/
example :
    (resolved.context runtime).local (uniqFVarId 2) =
      .ok (.local "v_fst_2_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x3` in `FieldOf.Field`. -/
example :
    (resolved.context runtime).local (uniqFVarId 3) = .ok (.local "v___x_3_" .uint32) := by
  kernel_rfl

/-- The original statement of `context_local_x4` in `FieldOf.Field`. -/
example :
    (resolved.context runtime).local (uniqFVarId 4) =
      .ok (.local "v_p_4_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x5` in `FieldOf.Field`. -/
example :
    (resolved.context runtime).local (uniqFVarId 5) = .ok (.local "v___x_5_" .uint32) := by
  kernel_rfl

/-- The original statement of `params_keys` in `FieldOf.Field`. -/
example :
    resolved.internalized.locals.params.map Prod.fst = [uniqFVarId 1, uniqFVarId 4] := by
  kernel_rfl

/-- The original statement of `letDecls_keys` in `FieldOf.Field`. -/
example :
    resolved.internalized.locals.letDecls.map Prod.fst =
      [uniqFVarId 2, uniqFVarId 5, uniqFVarId 3] := by
  kernel_rfl

/-- The original statement of `funDecls_eq` in `FieldOf.Field`. -/
example : resolved.internalized.locals.funDecls = [] := by
  kernel_rfl

/-- The original statement of `context_local_eq` in `FieldOf.Field`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : (resolved.context runtime).local fvarId = .ok expression) :
    fvarId = uniqFVarId 1 ∨ fvarId = uniqFVarId 2 ∨ fvarId = uniqFVarId 3 ∨
      fvarId = uniqFVarId 4 ∨ fvarId = uniqFVarId 5 := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `FieldOf.Field`,
one application of `localNamesInjective_of_nodup`.
-/
example (declaration : Decl .impure) :
    LocalNamesInjective
      (FunctionContext.forDeclaration (resolved.context runtime) declaration) :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.FieldOf

namespace LeanCodegen.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- The original statement of `context_local_x1` in `WrapOf.Callee`. -/
example :
    (resolved.context runtime).local (uniqFVarId 1) = .ok (.local "v_x_1_" .uint32) := by
  kernel_rfl

/-- The original statement of `context_local_x2` in `WrapOf.Callee`. -/
example :
    (resolved.context runtime).local (uniqFVarId 2) =
      .ok (.local "v___x_2_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x3` in `WrapOf.Callee`. -/
example :
    (resolved.context runtime).local (uniqFVarId 3) =
      .ok (.local "v___x_3_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `context_local_x4` in `WrapOf.Callee`. -/
example :
    (resolved.context runtime).local (uniqFVarId 4) = .ok (.local "v_x_4_" .uint32) := by
  kernel_rfl

/-- The original statement of `context_local_x5` in `WrapOf.Callee`. -/
example :
    (resolved.context runtime).local (uniqFVarId 5) =
      .ok (.local "v___x_5_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `params_keys` in `WrapOf.Callee`. -/
example :
    resolved.internalized.locals.params.map Prod.fst = [uniqFVarId 1, uniqFVarId 4] := by
  kernel_rfl

/-- The original statement of `letDecls_keys` in `WrapOf.Callee`. -/
example :
    resolved.internalized.locals.letDecls.map Prod.fst =
      [uniqFVarId 2, uniqFVarId 5, uniqFVarId 3] := by
  kernel_rfl

/-- The original statement of `funDecls_eq` in `WrapOf.Callee`. -/
example : resolved.internalized.locals.funDecls = [] := by
  kernel_rfl

/-- The original statement of `context_local_eq` in `WrapOf.Callee`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : (resolved.context runtime).local fvarId = .ok expression) :
    fvarId = uniqFVarId 1 ∨ fvarId = uniqFVarId 2 ∨ fvarId = uniqFVarId 3 ∨
      fvarId = uniqFVarId 4 ∨ fvarId = uniqFVarId 5 := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `WrapOf.Callee`,
one application of `localNamesInjective_of_nodup`.
-/
example (declaration : Decl .impure) :
    LocalNamesInjective
      (FunctionContext.forDeclaration (resolved.context runtime) declaration) :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.WrapOf

namespace LeanCodegen.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- The original statement of `context_local_red` in `ToneOf.Callee`. -/
example :
    (resolved.context runtime).local EndToEnd.redLet.fvarId =
      .ok (.local "v___x_2_" .uint32) := by
  kernel_rfl

/-- The original statement of `context_local_green` in `ToneOf.Callee`. -/
example :
    (resolved.context runtime).local EndToEnd.greenLet.fvarId =
      .ok (.local "v___x_3_" .uint32) := by
  kernel_rfl

/-- The original statement of `context_local_blue` in `ToneOf.Callee`. -/
example :
    (resolved.context runtime).local EndToEnd.blueLet.fvarId =
      .ok (.local "v___x_4_" .uint32) := by
  kernel_rfl

/-- The original statement of `context_local_call` in `ToneOf.Callee`. -/
example :
    (resolved.context runtime).local internalCallLet.fvarId =
      .ok (.local "v___x_6_" .uint32) := by
  kernel_rfl

/-- The original statement of `context_local_eq` in `ToneOf.Callee`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : (resolved.context runtime).local fvarId = .ok expression) :
    fvarId = internalToneParameter.fvarId ∨ fvarId = EndToEnd.redLet.fvarId ∨
      fvarId = EndToEnd.greenLet.fvarId ∨ fvarId = EndToEnd.blueLet.fvarId ∨
      fvarId = internalToneOfParameter.fvarId ∨ fvarId = internalCallLet.fvarId := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `ToneOf.Callee`,
one application of `localNamesInjective_of_nodup`.
-/
example (declaration : Decl .impure) :
    LocalNamesInjective
      (FunctionContext.forDeclaration (resolved.context runtime) declaration) :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.ToneOf

namespace LeanCodegen.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- The original statement of `directContext_local_eq` in `EmptyByte`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : directContext.local fvarId = .ok expression) :
    fvarId = internalParameter.fvarId := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `EmptyByte`,
one application of `localNamesInjective_of_nodup`.
-/
example :
    LocalNamesInjective directContext :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.EmptyByte

namespace LeanCodegen.EndToEnd.KeepOpt

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- The original statement of `directContext_local_eq` in `KeepOpt`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : directContext.local fvarId = .ok expression) :
    fvarId = internalParameter.fvarId := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `KeepOpt`,
one application of `localNamesInjective_of_nodup`.
-/
example :
    LocalNamesInjective directContext :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.KeepOpt

namespace LeanCodegen.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- The original statement of `directContext_localResult` in `MkPair32`. -/
example :
    directContext.local (uniqFVarId 4) =
      .ok (.local resultName (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `directContext_local_eq` in `MkPair32`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : directContext.local fvarId = .ok expression) :
    fvarId = uniqFVarId 1 ∨ fvarId = uniqFVarId 2 ∨ fvarId = uniqFVarId 3 ∨
      fvarId = uniqFVarId 4 := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `MkPair32`,
one application of `localNamesInjective_of_nodup`.
-/
example :
    LocalNamesInjective directContext :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.MkPair32

namespace LeanCodegen.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- The original statement of `directContext_local_fst` in `FirstExport.Execution`. -/
example :
    directContext.local (uniqFVarId 2) = .ok (.local "v_fst_2_" (.pointer .leanObject)) := by
  kernel_rfl

/-- The original statement of `directContext_local_eq` in `FirstExport.Execution`. -/
example {fvarId : FVarId} {name : String} {type : Surface.CType}
    (emitted : directContext.local fvarId = .ok (.local name type)) :
    (fvarId = uniqFVarId 1 ∧ name = "v_p_1_") ∨ (fvarId = uniqFVarId 2 ∧ name = "v_fst_2_") := by
  exact (by decide +kernel :
      ∀ entry ∈ localCNames resolved.internalized.locals,
        (entry.1 = uniqFVarId 1 ∧ entry.2 = "v_p_1_") ∨
          (entry.1 = uniqFVarId 2 ∧ entry.2 = "v_fst_2_"))
    _ (LeanCodegenTest.EndToEnd.LocalNames.local_mem_localCNames
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted)

/--
The original statement of `localNamesInjective` in `FirstExport.Execution`,
one application of `localNamesInjective_of_nodup`.
-/
example :
    LocalNamesInjective directContext :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.FirstExport

namespace LeanCodegen.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-- The original statement of `x5_local` in `JoinLit.Execution`. -/
example :
    directContext.local (uniqFVarId 4) = .ok (.local "v___x_5_" .uint8) := by
  kernel_rfl

/-- The original statement of `x6_local` in `JoinLit.Execution`. -/
example :
    directContext.local (uniqFVarId 5) = .ok (.local "v___x_6_" .uint8) := by
  kernel_rfl

/-- The original statement of `x7_local` in `JoinLit.Execution`. -/
example :
    directContext.local (uniqFVarId 6) = .ok (.local "v___x_7_" .uint8) := by
  kernel_rfl

/-- The original statement of `x8_local` in `JoinLit.Execution`. -/
example :
    directContext.local (uniqFVarId 8) = .ok (.local "v___x_8_" .uint8) := by
  kernel_rfl

/-- The original statement of `jp_local` in `JoinLit.Execution`. -/
example :
    directContext.local (uniqFVarId 7) = .ok (.local "v___jp_3_" .uint8) := by
  kernel_rfl

/-- The original statement of `directContext_local_eq` in `JoinLit.Execution`. -/
example
    {fvarId : FVarId} {expression : Surface.Expr}
    (emitted : directContext.local fvarId = .ok expression) :
    fvarId = uniqFVarId 1 ∨ fvarId = uniqFVarId 2 ∨ fvarId = uniqFVarId 3 ∨ fvarId = uniqFVarId 4 ∨
      fvarId = uniqFVarId 5 ∨ fvarId = uniqFVarId 6 ∨ fvarId = uniqFVarId 8 ∨
      fvarId = uniqFVarId 7 := by
  have member :=
    LeanCodegenTest.EndToEnd.LocalNames.local_mem_keys
      (locals := resolved.internalized.locals) (fun _ => rfl) emitted
  clear emitted
  revert fvarId
  decide +kernel

/--
The original statement of `localNamesInjective` in `JoinLit.Execution`,
one application of `localNamesInjective_of_nodup`.
-/
example :
    LocalNamesInjective directContext :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.JoinLit

namespace LeanCodegen.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/--
The original statement of `localNamesInjective` in `FlipLoop.Execution`,
one application of `localNamesInjective_of_nodup`.
-/
example : LocalNamesInjective directContext :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.FlipLoop

namespace LeanCodegen.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/--
The original statement of `localNamesInjective` in `ShiftLoop.Execution`,
one application of `localNamesInjective_of_nodup`.
-/
example : LocalNamesInjective directContext :=
  localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
    (by decide +kernel)

end LeanCodegen.EndToEnd.ShiftLoop

namespace LeanCodegen.EndToEnd

/--
The original statement of `lookup_eq_none_of_not_mem` in `Call.Helpers`, which
only the case splits above used: a corollary of `List.lookup_eq_none_iff`.
-/
example {α β : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List (α × β)}, a ∉ l.map Prod.fst → l.lookup a = none := by
  intro l absent
  simp only [List.lookup_eq_none_iff, bne_iff_ne, ne_eq]
  rintro _ member rfl
  exact absent (List.mem_map_of_mem member)

end LeanCodegen.EndToEnd
