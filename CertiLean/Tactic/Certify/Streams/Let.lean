/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Table
public import CertiLean.Contract.Counted.CheckedTable

/-!
# A checked getter at the head of a counted body

`step` composes the getter with the simulation of the following code. It checks
the erased call against the actual function definition in the program and
performs the ordinary argument setup, call, return and assignment into the
destination local. Its continuation receives exactly the counted route's
invariant. The continuation is responsible for any applications of closures.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean

variable {roots : StreamChannel → SourceAddress} {slots : StreamChannel → Block}
  {ch : StreamChannel} {initial : BlockAllocation} {need : RouteConfig}
  {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {runtime : Runtime.Interface} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- A getter only increments an object. It preserves all of the source facts
used to justify constructor updates and deletions. -/
theorem keepsInPlace (safe : primitives.KeepsInPlace) (roots : StreamChannel → SourceAddress) :
    (primitives.withTable (StreamChannel.table roots)).KeepsInPlace := by
  refine CheckedTable.keepsInPlace safe ?_
  rintro _ _ _ _ _ ⟨_, _, _, inc⟩
  exact .increment inc

variable {callee : JoinedCallee program runtime} {decl : LetDecl .impure} {next : Code .impure}
  {frame : Option RootFrame} {fieldReads : CertiLean.Runtime.DeleteReads}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {joins : JoinEnv}
  {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
  {resultRelation : ExecResult (CertiLean.Runtime.model { primitives with call := R }) →
    ClightSemantics.State (clightModel program runtime) → Prop}
  {tail : List Clight.Statement} {root : Option LexicalRoot}

/-- The getter runs as the erased Clight call and stores the pointer into the
local. This proof works for every checked continuation and every root frame. -/
theorem step (framed : ghost.Framed) (held : Placed roots slots initial)
    (contracts : ContractLayer.IncludesOf (entries slots) runtime ghost)
    (safe : primitives.KeepsInPlace)
    (absent : ∀ args state later result, ¬ primitives.call ch.name args state later result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable (StreamChannel.table roots)).call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : (LP64ClightContext.sourceIdentifier ch.symbol, .function (entry slots ch).fundef) ∈
      program.input.definitions)
    (checked : CheckedTable.check (StreamChannel.table roots) ch (entry slots ch).fundef
      none callee P decl next = true)
    (rest : LocatedRecursiveWith frame
      (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads joins state next)
      program runtime { primitives with call := R } ids callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation joins sourceResult
      resultRelation next tail root [WithCounts 0 (RouteTie need code strings ghost initial)]) :
    LocatedRecursiveWith frame
      (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads joins state (.let decl next))
      program runtime { primitives with call := R } ids callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation joins sourceResult
      resultRelation (.let decl next) tail root [WithCounts 0 (RouteTie need code strings ghost initial)] := by
  have keeps := (RouteTie.step (need := need) (code := code) (strings := strings)
    (entry := initial) (projectionIds := ids) framed).tieSteps
  refine CheckedTable.step (keeps.withCounts 0)
    (CheckedTable.keepsClosed (keepsInPlace safe roots) closed) absent closed
    (calls framed held contracts closed) ?_ nodup member (declared slots ch) checked rest
  rintro typed _ _ _ _ ⟨_, _, rfl, _⟩
  exact .heap _ _ typed

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
