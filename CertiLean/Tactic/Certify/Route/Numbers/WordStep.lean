/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Numbers.WordStore

/-! # A counted step for the allocating branch of a word literal -/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Literal

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.Inline CertiLean.Tactic.Header.Inline.ToNat
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement
open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header

open CertiLean.CompCert.V318.Concrete.Laws
local notation "ctx" => LP64ClightContext.context
local notation "obj" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry world : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {s : CertiLean.Runtime.State} {memory : Memory.State}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}

variable {primitives : CertiLean.Runtime.Primitives}
  {frame : Option RootFrame} {direct : Direct.Context} {lowered : ToClight.LoweredFunction}
  {k k' : ClightSemantics.Continuation (clightModel program runtime)}
  {joins : JoinEnv} {result : ExecResult (CertiLean.Runtime.model primitives)}
  {post : ExecResult (CertiLean.Runtime.model primitives) →
    ClightSemantics.State (clightModel program runtime) → Prop}
  {tail : List Clight.Statement} {root : Option LexicalRoot}

/-- A word literal enters the generated helper with an immediate argument.
Use its actual return and local assignment, then continue at the generated
statement after the assignment. -/
theorem step (boundary : WordProgramBoundary program) (framed : ghost.Framed)
    [ghost.headed.Route entry] (data : DataRuntimeIncludes runtime program ids)
    (big : ContractLayer.IncludesOf Contract.BigWord.bigUInt64.entries runtime ghost.headed)
    (refines : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (target : direct.target = LP64ClightContext.context.target)
    {d : LetDecl .impure} {next : Code .impure} {n : Nat}
    (literal : d.value = .lit (.nat n)) (large : 2 ^ 63 ≤ n)
    (fits : n < UInt64.size) (object : Direct.isObjectType d.type = true)
    (absent : ∀ {l t a m s}, LocatedEntryRelation program runtime ids direct
      lowered.function lowered.stringTable k l locals t a m joins s (.let d next) tail root →
        locals wordName = none)
    (rest : LocatedRecursiveWith frame none program runtime primitives ids direct lowered
      k k' locals world joins result post next tail root
      [WithCounts 0 (RouteTie need codes strings ghost.headed entry)]) :
    LocatedRecursiveWith frame none program runtime primitives ids direct lowered
      k k' locals world joins result post (.let d next) tail root
      [WithCounts 0 (RouteTie need codes strings ghost.headed entry)] :=
  LocatedRecursiveWith.introWith fun premises located held typed _ growth preserved execution => by
    obtain ⟨state, value, valueStep, further⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
    have concrete : CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64 (.nat n) _ state value :=
      concreteLiteralEvaluation refines (by simpa only [literal] using valueStep)
    obtain ⟨rfl, rfl⟩ := concrete.deterministic (.natMPZ large)
    have notTail := isTailCall_let_literal (context := direct) (next := next) literal
    obtain ⟨dest⟩ := located.entry.leadingLetLocal notTail
    obtain ⟨_, lookup⟩ := located.letTargetLookup dest
    obtain ⟨outcome, kept, counts, run⟩ :=
      store boundary framed data big dest large fits object lowered.function _
        (absent located) lookup located.entry.invariant.state (held _ List.mem_cons_self)
    have notSmall : ¬ n < UInt32.size :=
      Nat.not_lt.mpr (Nat.le_trans (by decide : UInt32.size ≤ 2 ^ 63) large)
    have emit := WordNatural.emitLet target dest notSmall fits literal
    obtain ⟨statement, lowering, singleton⟩ :=
      ToClight.lowerStatements_singleton_success (WordNatural.lowerPrefix dest fits)
    obtain rfl := (List.cons.inj singleton).1
    have nextLocated := located.afterLetCall notTail emit lowering
      (by simp [literalCallClightStatement, Clight.StatementList.declaredLabels,
        Clight.Statement.declaredLabels]) outcome
    obtain ⟨child⟩ := rest.elimWith premises nextLocated
      (fun premise member => by rw [List.mem_singleton.mp member]; exact counts)
      (typed.afterLet ⟨dest.destinationSurfaceType, dest.typeEmission, dest.localEmission⟩
        (by rw [literal]; exact object) refines valueStep)
      trivial (growth.trans outcome.allocationExtension)
      ((preserved.existing premises kept).assignLocation premises outcome.destinationLookup
        outcome.assignment) further
    obtain ⟨traces, ran⟩ := run (.sequence
      (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ tail)) k')
    let resources := RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement
      child.simulation
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail emit child.simulation.emission)
      lowering ran (by simp [literalCallClightStatement])
      (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
    exact ⟨⟨resources.toSimulation,
      .successor child.derivation (.ordinaryLet notTail) resources⟩⟩

end CertiLean.EndToEnd.NumberInit.Literal
