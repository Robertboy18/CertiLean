/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Closing.Number
public import CertiLean.Tactic.Certify.Route.Tables

/-!
# The calls of the number table on the counted route

The operations of `Source.Model.NumberOp` read a number or a word and return a word or a number; a
result outside the range of the tagged numbers is a new big number. `Int.negSucc` consumes its
argument. `TableKeeps.numberCallsRefineAt` proves that all of them refine under the counts and every
tie with the laws of the tables that survives a decrement and an erasure. The tie of a counted body
has these laws at every `need` (`RouteTie.step`), so no switch of the route is needed.

* `TableKeeps.consumed`: the counts and such a tie have the laws of a call that consumes a big number
  (`NumberExternal.Consumed`). The counts of all objects are ready (`CountsReady`), hence those of the
  big numbers.

All results hold for every program, world, ghost of the route and tie with the laws.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF (Decl)
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Tactic.Header.NumberExternal (Consumed)
open CertiLean.Tactic.Certify

/-- The counts and a tie that survives a decrement, an erasure and a jump have the laws of a call that
consumes a big number. -/
theorem TableKeeps.consumed {ghost : MpzGhost} {entry : BlockAllocation}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : TableKeeps ghost entry good) (decrement : KeepsDecrement good)
    (erase : KeepsErase good) : Consumed (WithCounts 0 good) where
  counts _ _ _ held _ _ _ lookup payload :=
    Tactic.Header.NumberExternal.Counts.of_ready held.1 trivial lookup payload
  decrement relation step effect held :=
    ⟨held.1.decrement relation step effect, decrement relation step effect held.2⟩
  erase relation lookup held := ⟨held.1.eraseObject _, erase relation lookup held.2⟩
  jump relation heap_eq extension frontier agrees held :=
    ⟨fun _ _ found => held.1.of_agreesAt relation extension agrees _ _ (heap_eq ▸ found),
      laws.jump relation heap_eq extension frontier agrees held.2⟩

/-- **The calls of the number table refine under the counts and every tie with the laws of the tables
that survives a decrement and an erasure**, at every ghost of the route, in every program that
contains a `unit` with distinct definition names that passes the checks of the table, for the calls
of the C functions of `unit`: `Number.callsRefineAt` at that tie. -/
theorem TableKeeps.numberCallsRefineAt {ghost : MpzGhost} {entry : BlockAllocation}
    [ghost.Route entry]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : TableKeeps ghost entry good) (decrement : KeepsDecrement good)
    (erase : KeepsErase good) {unit program : CheckedProgram}
    (contains : program.input.Contains unit.input) {runtime : Runtime.Interface}
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (checks : Number.Checks unit)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Number.contracts runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.NumberOp.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt Source.Model.NumberOp.table (WithCounts 0 good) program runtime projectionIds
      P primitives directContext caller R (definitions := unit.input.definitions) :=
  Number.callsRefineAt contains (laws.callInvariant projectionIds)
    (fun _ => laws.consumed decrement erase)
    nodup checks isScalar layer contracts closed

end CertiLean.CompCert.V318.Concrete.Runtime
