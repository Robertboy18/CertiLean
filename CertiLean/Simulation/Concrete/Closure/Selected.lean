/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.ObjTagOthers
public import CertiLean.Simulation.Concrete.Closure.PathLive

import all Lean.Compiler.LCNF.Basic

/-! # Object tag reads justified by the selected case arm -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

section

variable
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {code : Name → Value}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)

/-- The heap values at a local have a constructor block or a closure block.
There is no restriction on a tagged scalar. -/
def HasBlock (s : CertiLean.Runtime.State) (x : FVarId) : Prop :=
  ∀ a o, s.read x = some (.heap a) → s.heap a = some o →
    (∃ vs us bs, o.payload = .constructor vs us bs) ∨
    (∃ f n vs, o.payload = .closure f n vs)

/-- A successful case selection fixes the tag. A tagged scalar has no additional
bound on entry. For an object use the block at the discriminant only. -/
private def SelectedTag (x : FVarId) (s : CertiLean.Runtime.State) : Prop :=
  ∀ v, s.read x = some v → v.IsObject ∧ ∀ t, v.caseTag? s = some t → t < 256

include discriminantLookup objectType in
/-- The selected arm provides the bound on either representation. -/
private theorem selectedTag {s : CertiLean.Runtime.State}
    (typed : SourceStateTyped directContext s)
    (safe : ∀ t body, selectAlt? t alternatives = some body → t < 256)
    (ran : Exec (Runtime.model primitives) sourceJoins s
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) sourceResult) :
    SelectedTag discriminant s := by
  obtain ⟨v, t, body, read, tag, selection, _⟩ := (Exec.cases_iff ..).mp ran
  change s.read discriminant = some v at read
  have found := CertiLean.Runtime.Value.caseTag?_of_readTag?
    (small := primitives.smallTags) (state := s) (value := v) tag
  intro w eq
  cases Option.some.inj (read.symm.trans eq)
  refine ⟨(typed.generatedAt read discriminantLookup).isObject_of_isObjectType objectType, ?_⟩
  intro n h
  cases Option.some.inj (found.symm.trans h)
  exact safe _ _ selection

include slice in
/-- The object tag callee reads a constructor through the ordinary projection
relation and a closure through the closure heap. -/
private theorem selectedCallee (shapes : ∀ s, fact s → HasBlock s discriminant) :
    ObjectTagCalleeRuns program base ids projectionIds (fun s => fact s ∧ SelectedTag discriminant s)
      [fun a s m => EmbeddedClosureHeapRelation a.embedding code s.heap m] discriminant := by
  intro reserved a s m h prem rel v read t tag target related result locals temps
  obtain ⟨obj, bound⟩ := h.2 v read
  have small := bound t tag
  have fits : t < UInt32.size := Nat.lt_of_lt_of_le small (by decide)
  cases v with
  | scalar => contradiction
  | tagged n =>
    cases Option.some.inj tag
    exact exists_clight1ObjectTagCallee program base slice rel related (.tagged _ fits)
      tag result locals temps
  | heap address =>
    obtain ⟨o, lookup, rfl⟩ := Option.map_eq_some_iff.mp tag
    rcases shapes s h.1 address o read lookup with ⟨vs, us, bs, ctor⟩ | ⟨f, n, vs, closure⟩
    · exact exists_clight1ObjectTagCallee program base slice rel related
        (.heap address o lookup vs us bs ctor) tag result locals temps
    · have block := prem _ (List.mem_singleton.mpr rfl) address o f n vs lookup closure
      cases related.representation with
      | heap =>
        exact ⟨fits, IsScalarRuntimeLayer.exists_clight1ObjectTagHeapCallee program
          base slice block.validBlock (block.tagLoad small) result locals temps⟩

include slice identifier leanObjectType compatibility objectTagAbsent discriminantLookup objectType

/-- Strengthen the local invariant with the tag bound obtained by inverting
the source `cases`, then forget the bound before simulating the chosen arm. -/
theorem ClosureCountedRecursiveWith.selected
    (shapes : ∀ s, fact s → HasBlock s discriminant)
    (safe : ∀ t body, selectAlt? t alternatives = some body → t < 256)
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (armsJoins :
      ∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base)),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
            projectionIds directContext lowered functionContinuation armContinuation targetLocals
            rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code
            headroom fact extra alt.getCode) :
    ClosureCountedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation code headroom
      fact extra (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  intro rv av rb un ls temps a m s loc counts holds closures
  refine withEntryPremises_iff.mpr fun extraHeld typed extendsRoot frame ran => ?_
  have stronger := ClosureCountedRecursiveWith.objectTag
    (fact := fun s => fact s ∧ SelectedTag discriminant s)
    (primitives := primitives) (typeName := typeName) (resultType := resultType)
    (sourceResult := sourceResult) (resultRelation := resultRelation)
    (functionContinuation := functionContinuation)
    (executionContinuation := executionContinuation) (rootAllocation := rootAllocation)
    (headroom := headroom) (reserved := reserved) (rootMemory := rootMemory)
    (lowered := lowered) (sourceJoins := sourceJoins) (code := code)
    slice identifier leanObjectType compatibility objectTagAbsent discriminantLookup objectType
    (fun reserved a s m held pre => selectedCallee (code := code) slice shapes reserved a s m held
      (fun _ mem => by
        cases List.mem_singleton.mp mem
        exact pre _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons_self ..)))))))
    keeps armsJoins (fun alt mem k eq => by
      intro valid avoids below free l ts w target source located c h heap
      exact armsRecursive alt mem k eq valid avoids below free located c h.1 heap)
  exact withEntryPremises_iff.mp (stronger rv av rb un loc counts
    ⟨holds, selectedTag discriminantLookup objectType typed safe ran⟩ closures)
    extraHeld typed extendsRoot frame ran

end

/-- A live path supplies a constructor or closure at a discriminant. -/
theorem LivePaths.block {spines : List (FVarId × List Nat)}
    {owned borrowed : List FVarId} {state : CertiLean.Runtime.State} {x : FVarId}
    {indices : List Nat} (holds : LivePaths true spines owned borrowed state)
    (member : (x, indices) ∈ spines) (live : x ∈ owned ∨ x ∈ borrowed) : HasBlock state x := by
  intro a o read lookup
  have held : FieldBlocks state (.heap a) := holds x indices member live _ read
  obtain ⟨_, found, kind⟩ := held a (.root rfl)
  cases Option.some.inj (lookup.symm.trans found)
  exact kind

end CertiLean.CompCert.V318.Concrete.Runtime
