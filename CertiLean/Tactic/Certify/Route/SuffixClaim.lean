/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Held.Reader
import CertiLean.Tactic.Certify.Route.Suffix

/-!
# Counted bodies with a release-free suffix

The contract for allocating an already finished task gives no evidence that the
result can be released. Keep the release evidence for earlier nodes, including
closure applications, and switch to the second table certificate only at a full
application. The two result statements record this distinction explicitly.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Tactic.Certify.ArrayCall (arrayEntries)

namespace Suffix

/-- The suffix drops only the release switch. Its external contracts must be available
at precisely the resulting configuration. -/
def atPhase (need : RouteConfig) (late : Bool) : RouteConfig :=
  { need with drops := if late then false else need.drops }

/-- Field offsets of the generated header. -/
abbrev ids := Program.GeneratedMainInlineHeader.identifiers.projection

/-- Include the same assumed standard contracts as the ordinary counted route. The foreign calls have the
answers `gives`. -/
noncomputable abbrev base (program : CheckedProgram) (gives : Source.Model.ForeignAnswers) :=
  externBase (.tables gives) (routeBase program)

/-- The runtime at the nesting depth of the prefix. -/
noncomputable abbrev runtime (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (depth : Nat) (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :=
  contractArrayRuntimeOver
    (nestedRouteBase program (base program gives) depth (MpzGhost.withMalloc entry heap).headed)
    (MpzGhost.withMalloc entry heap).headed

/-- The two ties share the code map, all other switches and the same entry world. -/
abbrev tie (need : RouteConfig) (program : CheckedProgram) (codes : Name → Value)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) (late : Bool) :=
  RouteTie (atPhase need late) codes (RouteStrings program)
    (MpzGhost.withMalloc entry heap).headed entry

/-- Application of a closure to source values. -/
abbrev Apply := CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
  CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop

/-- No partial applications or ordinary direct calls are admitted by the check. -/
abbrev prims (smallTags : Bool) (applyClosure : Apply) :=
  ((Source.Model.primsAt smallTags).withPartialApply GlobalInfo.empty).withApplyClosure applyClosure

/-- The counted claim from an arbitrary related caller. All parameters and results have
the same interpretation as in the ordinary counted route, with no ordinary call targets. The foreign
calls have the answers `gives` in the source and in the runtime. -/
def CallAt (need : RouteConfig) (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (smallTags : Bool) (codes : Name → Value) (depth : Nat) (applyClosure : Apply) : Prop :=
  ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) arguments
    state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model ((prims smallTags applyClosure).withTables gives))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model ((prims smallTags applyClosure).withTables gives)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunBetween (WithCounts 0 (tie need program codes entry heap false))
      (WithCounts 0 (tie need program codes entry heap true))
      program (runtime program gives depth entry heap) ids function
      (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- Every application and decrement in the prefix has the ordinary entry tie. The
suffix cannot jump back to the prefix. Its external calls have a separate table check. -/
structure Checked (input : Closing.Input) (ready : input.RouteCalleeReady)
    (need : RouteConfig) (smallTags : Bool) (before excluded : List Name)
    (witness : RouteWitness) (gives : Source.Model.ForeignAnswers) (depth : Nat) : Prop where
  drops : need.drops = true
  earlyTables : TablesDefined need input.program before
  lateTables : TablesDefined (atPhase need true) input.program excluded
  joins : joinEntries (input.resolved.context input.runtime).closureMaxArgs
    [input.declaration] = true
  inPlace : CertiLean.Runtime.declsInPlace [input.declaration] = true
  safe : RouteSuffix.check false false input.code = true
  inline : input.inlineClosure = true
  checked : ∀ entry heap,
    witness.check
      (RouteProfile.closures input inline GlobalInfo.empty depth
        (MpzGhost.withMalloc entry heap).headed input.programCertificate.definitionNamesNodup
        (.tables gives) smallTags)
      ({} : BodyModule input.program (fun _ => none)) []
      (ready.callee input.program (runtime input.program gives depth entry heap))
      false (joinsOf input.declaration) true need.tags need.scalars need.closures excluded [] []
      input.code = true

variable {input : Closing.Input} {ready : input.RouteCalleeReady}
  {need : RouteConfig} {smallTags : Bool} {before excluded : List Name}
  {witness : RouteWitness} {gives : Source.Model.ForeignAnswers} {depth : Nat}

/-- The checked body and the two table certificates give the simulation at each entry world.
A bounded callback simulation is required only for a prefix that applies closures. -/
theorem Checked.run
    (checked : Checked input ready need smallTags before excluded witness gives depth)
    {applyClosure : Apply}
    (protects : ((prims smallTags applyClosure).withTables gives).KeepsInPlace)
    {codes : Name → Value}
    (nodes : need.closures = true → ∀ entry heap reserved rootMemory
      (targetLocals : ClightSemantics.LocalEnvironment
        (clightModel input.program (runtime input.program gives depth entry heap))) rootAllocation,
      ClosureNodes input.program (runtime input.program gives depth entry heap) ids input.directContext
        codes applyClosure 0 (tie need input.program codes entry heap false)
        (RootFrame.WarmWithin (fun _ _ _ => True) reserved rootMemory input.declaration.type
          targetLocals rootAllocation)) :
    CallAt need input.program gives input.function input.declaration input.code smallTags codes depth
      applyClosure := by
  intro entry heap arguments state entryState result bodyState typed bound execution
  have framed := MpzGhost.withMalloc_framed entry heap
  let callee := ready.callee input.program (runtime input.program gives depth entry heap)
  have body := RouteWitness.check_sound (certified := input.programCertificate)
    witness [] input.code (checked.checked entry heap)
  refine RouteBodyReady.suffixCall (certified := input.programCertificate)
    (ties := tie need input.program codes entry heap) (callee := callee)
    (primitives := prims smallTags applyClosure) (before := before) (excluded := excluded)
    (codes := codes) (joins := joinsOf input.declaration) (tags := need.tags)
    (scalars := need.scalars) (closures := need.closures) rfl rfl
    (fun _ _ _ held => held.restrictTo
      ⟨nofun, id, id, id, id, id, id, id, id, id, id⟩ id)
    (fun late => RouteTie.step (need := atPhase need late) framed.headed)
    (fun _ _ _ held => held.releasedTie checked.drops) (fun _ _ _ held => held.mpzHeaders)
    (fun _ on _ _ _ held => held.others on) (fun _ on _ _ _ held => held.scalarHeap on)
    ?_ (fun on => nodes on entry heap) ?_ checked.inPlace protects
    (body.map (fun _ node => node.withApplyClosure applyClosure) rfl)
    checked.safe typed bound execution
  · intro late
    have defined : TablesDefined (atPhase need late) input.program
        (if late then excluded else before) := by
      cases late
      · exact checked.earlyTables
      · exact checked.lateTables
    have union := ContractLayer.includesOf_union
      (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
      (nestedRouteBase input.program (base input.program gives) depth
        (MpzGhost.withMalloc entry heap).headed)
      (MpzGhost.withMalloc entry heap).headed
    have scalar := nestedRouteBase_of_lift (program := input.program)
      (holds := fun _ => IsScalarRuntimeLayer.Includes) (fun added includes => includes.lift added)
      (externBase_isScalar (.tables gives) input.program) depth (MpzGhost.withMalloc entry heap).headed
    have contracts := nestedRouteBase_of_lift (program := input.program)
      (holds := fun ghost runtime =>
        ContractLayer.IncludesOf (routeTableEntries gives) runtime ghost)
      (fun added includes => includes.lift added)
        (externBase_contracts gives (routeBase input.program)) depth (MpzGhost.withMalloc entry heap).headed
    exact RouteTie.tablesRefineAt framed (defined.unit _) (scalar.lift _)
      (union.mono fun _ found => List.mem_append_left _ (List.mem_append_left _
        (Contract.mem_layerRegistry_of_mem_registry found)))
      (union.mono fun _ found => List.mem_append_left _ (List.mem_append_right _ found))
      (contracts.lift _) (fun _ _ _ _ _ call => call)
      (fun _ _ _ _ _ call => Source.closedCall_prim call)
  · intro on
    have passed := List.all_eq_true.mp checked.joins input.declaration List.mem_cons_self
    rw [on, Bool.not_true, Bool.false_or, decide_eq_true_eq] at passed
    exact ⟨input.declaration_mem, passed⟩

end Suffix

/-- The generated-main counted claim with an empty ordinary call map. Full applications
use the standard tables, where the foreign calls have the answers `gives`. The result tie no longer
requires releasability of every object. -/
def HeaderSuffixRefines (need : RouteConfig) (program : CheckedProgram)
    (gives : Source.Model.ForeignAnswers) (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (smallTags : Bool) : Prop :=
  ∀ codes : Name → Value, Suffix.CallAt need program gives function declaration code smallTags codes 0
    (Source.Model.primsAt smallTags).applyClosure

/-- The same checked suffix after calls of foreign closures. All applications are in
the prefix and require the ordinary `RouteForeignClosuresAt` premise at their depth. -/
def HeaderSuffixClosuresRefines (need : RouteConfig) (program : CheckedProgram)
    (gives : Source.Model.ForeignAnswers) (context : Direct.Context) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (smallTags : Bool) : Prop :=
  ∀ codes : Name → Value, CodePointers program context codes →
    ∀ (calls : SourceCalls) (depth : Nat),
      RouteForeignClosuresAt need (Suffix.base program gives) program Suffix.ids codes []
        (fun _ _ _ => True) calls depth →
      Suffix.CallAt need program gives function declaration code smallTags codes (depth + 1)
        (MatchedApplyClosure calls)

namespace Suffix

variable {input : Closing.Input} {ready : input.RouteCalleeReady}
  {need : RouteConfig} {smallTags : Bool} {before excluded : List Name}
  {witness : RouteWitness} {gives : Source.Model.ForeignAnswers}

/-- A checked non-applicative body refines without any callback premise. -/
theorem Checked.header
    (checked : Checked input ready need smallTags before excluded witness gives 0)
    (none : need.closures = false) :
    HeaderSuffixRefines need input.program gives input.function input.declaration input.code
      smallTags :=
  fun _ => checked.run
    ((Source.Model.routePrims_keepsInPlace (.tables gives) smallTags).withPartialApply
      GlobalInfo.empty)
    (fun on => False.elim (Bool.false_ne_true (none.symm.trans on)))

/-- Every application in a checked prefix runs at the advertised nesting depth and
preserves the entry tie. No closure call follows a full application on a checked path. -/
theorem Checked.closures
    (checked : ∀ depth : Nat,
      Checked input ready need smallTags before excluded witness gives (depth + 1)) :
    HeaderSuffixClosuresRefines need input.program gives (input.resolved.context input.runtime)
      input.function input.declaration input.code smallTags := by
  intro codes pointers calls depth foreign
  refine (checked depth).run
    (((Source.Model.routePrims_keepsInPlace (.tables gives) smallTags).withPartialApply
      GlobalInfo.empty).withApplyClosure foreign.keeps) ?_
  intro _ entry heap reserved rootMemory targetLocals rootAllocation
  have step := RouteTie.step (need := need) (code := codes)
    (strings := RouteStrings input.program) (entry := entry)
    (projectionIds := ids) (MpzGhost.withMalloc_framed entry heap).headed
  let callee := ready.callee input.program (runtime input.program gives (depth + 1) entry heap)
  exact
    { closureHeap := fun _ _ _ held => held.closureHeap (by
        change (need.drops || need.closures) = true
        rw [(checked depth).drops, Bool.true_or])
      codePointers := .directContext callee pointers
      applications :=
        CalleesRunWith.applicationsWithin
          (fun _ _ _ _ _ called =>
            foreign.runs entry heap ⟨by simp, called⟩ _ reserved rootMemory input.declaration.type
              targetLocals rootAllocation)
          (fun _ _ _ _ _ called fvarId => by
            simp only [CertiLean.Runtime.State.read, (foreign.keeps called).1.1])
          step.increment step.decrement step.release _
      resultsObjects := fun applied =>
        have ⟨_, _, _, _, called⟩ := MatchedApplyClosure.called applied
        foreign.objects called }

end Suffix

variable {need : RouteConfig} {program : CheckedProgram} {gives : Source.Model.ForeignAnswers}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure} {smallTags : Bool}

/-- The caller memory can be built from the initial world without any explicit
heap premises. Only the entry needs to support all releases. -/
theorem HeaderSuffixRefines.reachedRuns (noScalars : need.scalars = false)
    (refines : HeaderSuffixRefines need program gives function declaration code smallTags) :
    CountedReachedRuns program
      (fun entry heap => contractArrayRuntimeOver
        (externBase (.tables gives) (routeBase program) (MpzGhost.withMalloc entry heap).headed)
        (MpzGhost.withMalloc entry heap).headed)
      Suffix.ids
      ((Source.Model.routePrims (.tables gives) smallTags).withPartialApply GlobalInfo.empty)
      (nonvoidEntries declaration.params.toList) function declaration code := by
  intro arguments state entryState result bodyState typed _ bound execution codes allocation memory
    values reached related casted caller locals temps continuation temporary
  have tied : TieReady Suffix.ids (Suffix.tie need program codes allocation state.heap false)
      allocation state memory :=
    reached.tieReady _ fun on => absurd (noScalars.symm.trans on) Bool.false_ne_true
  obtain ⟨value, final, later, traces, steps, extension, -, relation, -, returned, resultType⟩ :=
    refines codes allocation state.heap arguments state entryState result bodyState typed bound
      execution (fun _ => False) allocation memory values caller locals temps continuation
      temporary tied.1 tied.2 (fun _ => False.elim) related casted
  exact ⟨value, final, later, traces, steps, extension, relation, returned, resultType⟩

/-- Starting from a reached memory supplies the entire entry tie for the prefix.
Every callback still requires its run and preservation premise. -/
theorem HeaderSuffixClosuresRefines.reachedRuns {context : Direct.Context}
    (noScalars : need.scalars = false)
    (refines :
      HeaderSuffixClosuresRefines need program gives context function declaration code smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
    ∀ (calls : SourceCalls) (depth : Nat),
      RouteForeignClosuresAt need (Suffix.base program gives) program Suffix.ids codes []
        (fun _ _ _ => True) calls depth →
      CountedStaticReachedRunsAt codes program
        (fun entry heap => contractArrayRuntimeOver
          (nestedRouteBase program (externBase (.tables gives) (routeBase program)) (depth + 1)
            (MpzGhost.withMalloc entry heap).headed)
          (MpzGhost.withMalloc entry heap).headed)
        Suffix.ids ((Suffix.prims smallTags (MatchedApplyClosure calls)).withTables gives)
        (nonvoidEntries declaration.params.toList) (fun _ _ _ _ => True)
        function declaration code := by
  intro codes pointers calls depth foreign arguments state entryState result bodyState typed
    bound execution reserved allocation memory values reached _ related casted caller locals temps
    continuation temporary
  obtain ⟨⟨relation, counts, -⟩, valid⟩ :=
    ClosureStaticReached.ready (program := program) reached Suffix.ids
  have tied : Suffix.tie need program codes allocation state.heap false allocation state memory :=
    ClosureStaticReached.routeTie (program := program) reached
      fun on => absurd (noScalars.symm.trans on) Bool.false_ne_true
  obtain ⟨value, final, later, traces, steps, extension, frame, finalRelation, -, returned,
      resultType⟩ :=
    refines codes pointers calls depth foreign allocation state.heap arguments state entryState result
      bodyState typed bound execution reserved allocation memory values caller locals temps
      continuation temporary relation ⟨counts, tied⟩ valid related casted
  exact ⟨value, final, later, traces, steps, extension, frame, finalRelation, returned, resultType⟩

end CertiLean.EndToEnd
