/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.CalleeJoins
import CertiLean.EndToEnd.Closing.Scalar.Shaped

/-!
# The refined calls of the contract calls in counted bodies with join points

The premise `calls` of `CoveredCalleeJoinsReady.contractLet` holds at real calls: for every module
`P` none of whose names is a modeled extern, the closed calls of `P` over a list of header-row and
conversion links refine at the counts with every room and the covered fact of every frame and list
of owned locals (`Header.closedCallsRefineAt_externLinks`). Its invariant law is that a call keeps
the source state and every existing block: the counts by `CountsReady.preserveTarget`, and the
covered fact reads the source state only. For every module, list of links, frame, list of owned
locals and room.
-/

namespace CertiLeanTest.CoveredCalleeJoinsContract

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Decl .impure)} {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (frame : List CertiLean.Runtime.Value) (owned : List FVarId) (room : Nat) :
    CallsRefineAt (WithCounts room fun _ state _ => CoveredFact frame owned state) program runtime
      projectionIds P (fun name => links.lookup name) (Source.Model.prims.closeCalls P).call :=
  Header.closedCallsRefineAt_externLinks certified program checkedProgramInput header runtime
    projectionIds linked undeclared
    fun _ _ _ _ _ _ relation both extension preserved =>
      ⟨both.1.preserveTarget relation extension preserved, both.2⟩

end CertiLeanTest.CoveredCalleeJoinsContract
