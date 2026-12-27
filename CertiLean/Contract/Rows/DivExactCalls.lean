/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.DivExact
public import CertiLean.Contract.Rows.Nat.DivExact
public import CertiLean.Simulation.Concrete.Call.TableCalls
public import CertiLean.Source.Claim.ExactCall

/-!
# The calls of the exact quotients refine under the MPZ tie

* `lp64Function`: the C function of each exact quotient at LP64 (`lean_nat_div_exact`,
  `lean_int_div_exact`).
* `contracts`: the contracts of the runtime functions that each exact quotient calls.
* `clightCallRunAt`: a call of an exact quotient in a program with its slice refines each source
  step, under `MpzTied` at every ghost of the route, for every program and caller.
* `Slices`: each exact quotient that the program defines at its C name is its `lp64Function` and
  has its slice; `Slices.of_both`: a program with both slices and both definitions satisfies it.
* `Slices.refine`: in every such program, the calls of the table `Source.Model.ExactOp.table`
  refine (`TableCallsRefineAt`) under the memory-reading invariant `MpzTied` at the ghost
  `MpzGhost.withWord`, at every call relation within the closed calls over primitives with the
  table. General: every program, every caller and every such call relation.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.DivExact

open Lean.Compiler.LCNF (Decl)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat)
open CertiLean.Tactic.Header.IntArithBig (CallReturnsInt)

/-- The lowered C function of each exact quotient at LP64. -/
def lp64Function : Source.Model.ExactOp → Clight.Function
  | .nat => NatDivExact.lp64Function
  | .int => IntDivExact.lp64Function

/-- The dependencies of an exact quotient in the lowered program. -/
def Slice (program : CheckedProgram) : Source.Model.ExactOp → Prop
  | .nat => NatDivExact.Slice program
  | .int => IntDivExact.Slice program

/-- The contracts of the runtime functions that an exact quotient calls. -/
def contracts : Source.Model.ExactOp → List Contract.Entry
  | .nat => Contract.NatDivExact.family.entries
  | .int => Contract.IntDivExact.callEntries

/-- **A call of an exact quotient refines.** In every program with the slice of the quotient, at
every runtime with the scalar layer, the contract layer and the contracts of the quotient at a
ghost of the route, the call of its C function on the two values before the erased proof
refines each source step under `MpzTied`: the `Nat` one through
`NatArithRun.clightCallRunAt_ofEvaluation` at `Contract.NatDivExact.family`, the `Int` one through
`IntArithRun.clightCallRunAt_ofResult`. -/
theorem clightCallRunAt {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {op : Source.Model.ExactOp} (slice : Slice program op)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    {entry : BlockAllocation} [route : ghost.Route entry]
    (layer : ContractLayer.Includes runtime ghost)
    (includes : ContractLayer.IncludesOf (contracts op) runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : op.Step arguments state finalState result) (typed : resultTyped result) :
    ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds (lp64Function op)
      resultTyped (presentBy op.dropped arguments) state finalState result := by
  cases op with
  | nat =>
    have natSlice : NatDivExact.Slice program := slice
    obtain ⟨a, b, va, vb, p, rfl, ha, hb, dvd, evaluation⟩ := step
    exact NatArithRun.clightCallRunAt_ofEvaluation (family := Contract.NatDivExact.family) ha hb
      (fun _ _ _ memory _ _ reads => natSlice.divExactReturns isScalar layer includes
        route.framed memory dvd reads)
      (fun _ _ _ _ relation tied preserved =>
        NatArithRun.mpzTied_reads Contract.NatDivExact.family relation tied preserved)
      (MpzTied.of_preservesExistingBlocks route.framed)
      (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading _ _ => by
        subst allocates
        exact NatArithRun.mpzTied_grows rfl relation tied extension laterNext preserved reading)
      evaluation typed
  | int =>
    have intSlice : IntDivExact.Slice program := slice
    obtain ⟨a, b, va, vb, p, rfl, ha, hb, dvd, built⟩ := step
    exact IntArithRun.clightCallRunAt_ofResult
      (fun _ _ memory _ relation tied related => by
        cases related with
        | cons relatedX rest =>
          cases rest with
          | cons relatedY rest =>
            cases rest
            exact intSlice.divExactReturns isScalar layer includes route.framed memory dvd
              fun _ preserved =>
                have arith := NatArithRun.mpzTied_reads Contract.IntArith.family relation tied
                  preserved
                have exacts := NatArithRun.mpzTied_reads Contract.IntDivExact.family relation tied
                  preserved
                ⟨arith.1, exacts.1, MpzGhost.intOf_of_intRep arith.2 ha relatedX,
                  MpzGhost.intOf_of_intRep arith.2 hb relatedY⟩)
      (MpzTied.of_preservesExistingBlocks route.framed)
      (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading _ _ => by
        subst allocates
        exact NatArithRun.mpzTied_grows rfl relation tied extension laterNext preserved reading)
      built typed

/-- Each exact quotient defined by the program has the right body and dependencies.
A unit using just one exact quotient need not declare the other. -/
def Slices (program : CheckedProgram) : Prop :=
  ∀ (op : Source.Model.ExactOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
    LP64ClightContext.context.identifier op.symbol = some identifier →
      (identifier, .function fundef) ∈ program.input.definitions →
        fundef = .internal (lp64Function op) ∧ Slice program op

section
variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  (slices : Slices program)
  (natSlice : NatDivExact.Slice program) (intSlice : IntDivExact.Slice program)
  (isScalar : IsScalarRuntimeLayer.Includes runtime)
  {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
  (layer : ContractLayer.Includes runtime (MpzGhost.withWord entry entryHeap))
  (natContracts : ContractLayer.IncludesOf Contract.NatDivExact.family.entries runtime
    (MpzGhost.withWord entry entryHeap))
  (intContracts : ContractLayer.IncludesOf Contract.IntDivExact.callEntries runtime
    (MpzGhost.withWord entry entryHeap))
  (defines :
    ∀ (op : Source.Model.ExactOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
        (identifier, .function fundef) ∈ program.input.definitions →
          fundef = .internal (lp64Function op))
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {caller : Clight.Function} {P : List (Decl .impure)}
  {primitives q : CertiLean.Runtime.Primitives}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}
  (lift :
    ∀ op values state finalState result,
      ¬ primitives.call (Source.Model.ExactOp.name op) values state finalState result →
        ¬ q.call (Source.Model.ExactOp.name op) values state finalState result)
  (closed :
    ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (q.withTable Source.Model.ExactOp.table).call Source.Model.enter Source.Model.leave
        name arguments state finalState result)

include natSlice intSlice defines in
/-- A program with both dependency slices and the two lowered definitions satisfies the
per-operation condition. -/
theorem Slices.of_both : Slices program := by
  intro op identifier fundef resolution member
  refine ⟨defines op identifier fundef resolution member, ?_⟩
  cases op
  · exact natSlice
  · exact intSlice

include isScalar layer natContracts intContracts lift closed

include slices in
/-- **The calls of the exact quotients refine under the MPZ tie.** In every program with `Slices`,
at a runtime with the scalar layer, the contract layer and the contracts of both families at the
ghost `MpzGhost.withWord entry entryHeap`, the calls of `Source.Model.ExactOp.table` refine under
`MpzTied` at that ghost, at every call relation `R` within the closed calls over primitives `q` with
the table (`closed`), where `q` has no call of a name of the table that `primitives` has none of
(`lift`): `TableCallsRefineAt.of_runs`, with each source step run by its function
(`clightCallRunAt`). The definition that a call reaches gives the slice that it needs. -/
theorem Slices.refine :
    TableCallsRefineAt Source.Model.ExactOp.table
      (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime projectionIds P
      primitives directContext caller R :=
  TableCallsRefineAt.of_runs (fun op => .internal (lp64Function op))
    (fun op => (lp64Function op).parameters.map Prod.snd) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => Source.Model.ExactOp.Step.reads step) lift
    (fun op id f h mem => (slices op id f h mem).1) closed
    fun op id f h mem => fun step typed =>
      ClightCallRunAt.fundefCallRunAt
        (clightCallRunAt (slices op id f h mem).2 isScalar layer
          (match op with
            | .nat => natContracts
            | .int => intContracts) step typed)

end

end CertiLean.Tactic.Header.DivExact
