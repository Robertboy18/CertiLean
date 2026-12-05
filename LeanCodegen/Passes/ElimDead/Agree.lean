/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.ElimDead.Trace

/-!
# State and environment agreement for dead-local elimination

The relations under which dead-local elimination compares source and target executions.
`State.AgreesOn` requires equal heaps, allocation frontiers and live locals.
`State.AgreesOnUsed` and `State.AgreesOnUsedOr` specialize it to a used-local
set, optionally adding protected locals captured by retained join bodies.
`UsedLocalDecls.ExcludesName` and the `DeadCodeTrace.checkCapturedExcludesName` checkers
show that an overwritten name is absent from the relevant live sets.

For join environments, `JoinEnv.AgreesOnUsed`, `JoinEnv.RelatedOnUsed` and
`JoinEnv.RelatedOnUsedOr` relate live lookups while allowing dead joins on one side
only. `DeadJoinDeclTrace` relates a retained join whose body carries an exact
dead-local trace. Scope accounting (`Scope.UsedExtends`, and `CodeReadyWithJoinNames`
over the `Scope.JoinNamesUsed` invariant of `LeanCodegen.Impure.Ready`) carries lexical join
information alongside `CodeReady`, with projection lemmas for every continuation and selected case
body. `DeadCodeTrace.JoinFree` marks traces that contain no retained join.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
Two concrete runtime states agree on the heap, allocation frontier, and every
local selected by `live`.

Dead-local elimination may change locals outside `live`; those differences are
deliberately absent from this relation.
-/
structure State.AgreesOn
    (live : FVarId → Prop) (left right : State) : Prop where
  heap_eq : left.heap = right.heap
  next_eq : left.next = right.next
  read_eq :
    ∀ fvarId, live fvarId →
      left.read fvarId = right.read fvarId

/-- The live-local predicate represented by a used-local set. -/
def UsedLocalDecls.Live
    (used : UsedLocalDecls) (fvarId : FVarId) : Prop :=
  used.contains fvarId = true

/--
A used-local set excludes the name overwritten by a dead write.

This proposition is kept separate from the tree-set implementation theorem
that derives it from a failed membership test.
-/
def UsedLocalDecls.ExcludesName
    (used : UsedLocalDecls) (writtenId : FVarId) : Prop :=
  ∀ candidateId,
    UsedLocalDecls.Live used candidateId →
    candidateId.name ≠ writtenId.name

/--
A failed membership test excludes the free-variable name from the
used-local set.
-/
theorem UsedLocalDecls.excludesName_of_not_contains
    {used : UsedLocalDecls} {writtenId : FVarId}
    (hdead : used.contains writtenId = false) :
    UsedLocalDecls.ExcludesName used writtenId := by
  intro candidateId hlive hname
  have hid : candidateId = writtenId := by
    cases candidateId
    cases writtenId
    simp_all
  subst candidateId
  simp [UsedLocalDecls.Live, hdead] at hlive

mutual

  /--
  Check that every retained-join live set in an exact code trace excludes one
  binder name.

  A successful result is a kernel-checked proof over the recursive `Captured`
  predicate, not merely a Boolean scan.
  -/
  def DeadCodeTrace.checkCapturedExcludesName :
      {start finish : UsedLocalDecls} →
        {source target : Code .impure} →
        (trace : DeadCodeTrace start source finish target) →
        (binderId : FVarId) →
          Except String
            (PLift (trace.CapturedExcludesName binderId))
    | _, _, _, _, .keepLet hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .eraseLet hnext _ _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, finish, _, _, .keepJoin hnext _ hbody, binderId => do
        if hdead : finish.contains binderId = false then
          let ⟨hnextFresh⟩ ←
            DeadCodeTrace.checkCapturedExcludesName hnext binderId
          let ⟨hbodyFresh⟩ ←
            DeadCodeTrace.checkCapturedExcludesName hbody binderId
          return ⟨by
            intro candidateId hcaptured
            rcases hcaptured with hcurrent | hnextCaptured | hbodyCaptured
            · exact
                UsedLocalDecls.excludesName_of_not_contains
                  hdead candidateId hcurrent
            · exact hnextFresh candidateId hnextCaptured
            · exact hbodyFresh candidateId hbodyCaptured⟩
        else
          .error
            "retained-join captured live set contains an eliminated binder"
    | _, _, _, _, .eraseJoin hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .jump, _ =>
        .ok ⟨by
          intro _ hcaptured
          exact hcaptured.elim⟩
    | _, _, _, _, .cases halts, binderId => do
        let ⟨hfresh⟩ ←
          DeadAltsTrace.checkCapturedExcludesName halts binderId
        return ⟨hfresh⟩
    | _, _, _, _, .return, _ =>
        .ok ⟨by
          intro _ hcaptured
          exact hcaptured.elim⟩
    | _, _, _, _, .unreachable, _ =>
        .ok ⟨by
          intro _ hcaptured
          exact hcaptured.elim⟩
    | _, _, _, _, .keepObjectSet hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .eraseObjectSet hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .keepUSizeSet hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .eraseUSizeSet hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .keepScalarSet hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .eraseScalarSet hnext _, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .setTag hnext, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .increment hnext, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .decrement hnext, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId
    | _, _, _, _, .delete hnext, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hnext binderId

  /-- Check captured-name exclusion in one case alternative. -/
  def DeadAltTrace.checkCapturedExcludesName :
      {start finish : UsedLocalDecls} →
        {source target : Alt .impure} →
        (trace : DeadAltTrace start source finish target) →
        (binderId : FVarId) →
          Except String
            (PLift
              (∀ candidateId, trace.Captured candidateId →
                candidateId.name ≠ binderId.name))
    | _, _, _, _, .constructor hcode, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hcode binderId
    | _, _, _, _, .default hcode, binderId =>
        DeadCodeTrace.checkCapturedExcludesName hcode binderId

  /-- Check captured-name exclusion in an alternative list. -/
  def DeadAltsTrace.checkCapturedExcludesName :
      {start finish : UsedLocalDecls} →
        {source target : List (Alt .impure)} →
        (trace : DeadAltsTrace start source finish target) →
        (binderId : FVarId) →
          Except String
            (PLift
              (∀ candidateId, trace.Captured candidateId →
                candidateId.name ≠ binderId.name))
    | _, _, _, _, .nil, _ =>
        .ok ⟨by
          intro _ hcaptured
          exact hcaptured.elim⟩
    | _, _, _, _, .cons hhead htail, binderId => do
        let ⟨hheadFresh⟩ ←
          DeadAltTrace.checkCapturedExcludesName hhead binderId
        let ⟨htailFresh⟩ ←
          DeadAltsTrace.checkCapturedExcludesName htail binderId
        return ⟨by
          intro candidateId hcaptured
          exact hcaptured.elim
            (hheadFresh candidateId)
            (htailFresh candidateId)⟩

end

/-- State agreement specialized to a used-local set. -/
abbrev State.AgreesOnUsed
    (used : UsedLocalDecls) (left right : State) : Prop :=
  State.AgreesOn (UsedLocalDecls.Live used) left right

/--
State agreement on the union of the live set and an ambient
protected-local predicate.

The protected component is used for locals captured by retained join bodies:
the continuation may not currently read them, but a later jump into the join
body may.
-/
abbrev State.AgreesOnUsedOr
    (used : UsedLocalDecls)
    (ambient : FVarId → Prop)
    (left right : State) : Prop :=
  State.AgreesOn
    (fun fvarId =>
      UsedLocalDecls.Live used fvarId ∨ ambient fvarId)
    left right

/--
Two join environments agree on every identifier retained by the
used-local set.

This relation permits dead join declarations to remain on only one side of a
simulation while requiring every observable lookup to return the same
declaration.
-/
def JoinEnv.AgreesOnUsed
    (used : UsedLocalDecls) (left right : JoinEnv) : Prop :=
  ∀ fvarId, UsedLocalDecls.Live used fvarId →
    left fvarId = right fvarId

namespace JoinEnv.AgreesOnUsed

/-- Every join environment agrees with itself on any used-local set. -/
theorem refl
    (used : UsedLocalDecls) (joins : JoinEnv) :
    JoinEnv.AgreesOnUsed used joins joins := by
  intro _ _
  rfl

end JoinEnv.AgreesOnUsed

/--
Every live source join lookup has a related target lookup.

This directional relation is the form required by execution simulation:
target environments may contain additional dead declarations, while every
source declaration reachable through `used` must have a related target.
-/
def JoinEnv.RelatedOnUsed
    (used : UsedLocalDecls)
    (relation : FunDecl .impure → FunDecl .impure → Prop)
    (source target : JoinEnv) : Prop :=
  ∀ fvarId, UsedLocalDecls.Live used fvarId →
    ∀ sourceDecl, source fvarId = some sourceDecl →
      ∃ targetDecl,
        target fvarId = some targetDecl ∧
          relation sourceDecl targetDecl

namespace JoinEnv.RelatedOnUsed

/--
Exact agreement induces directional relatedness for any reflexive declaration
relation.
-/
theorem of_agrees
    {used : UsedLocalDecls}
    {relation : FunDecl .impure → FunDecl .impure → Prop}
    {source target : JoinEnv}
    (hagrees : JoinEnv.AgreesOnUsed used source target)
    (hrefl : ∀ decl, relation decl decl) :
    JoinEnv.RelatedOnUsed used relation source target := by
  intro fvarId hlive sourceDecl hsource
  exact
    ⟨sourceDecl,
      (hagrees fvarId hlive).symm.trans hsource,
      hrefl sourceDecl⟩

/--
Relatedness on a larger live set implies relatedness on any contained live
set.
-/
theorem mono
    {smaller larger : UsedLocalDecls}
    {relation : FunDecl .impure → FunDecl .impure → Prop}
    {source target : JoinEnv}
    (hrelated :
      JoinEnv.RelatedOnUsed larger relation source target)
    (hlive :
      ∀ fvarId, UsedLocalDecls.Live smaller fvarId →
        UsedLocalDecls.Live larger fvarId) :
    JoinEnv.RelatedOnUsed smaller relation source target := by
  intro fvarId hsmaller
  exact hrelated fvarId (hlive fvarId hsmaller)

/--
Inserting a source join excluded from the live set preserves directional
relatedness.
-/
theorem insertSourceDead
    {used : UsedLocalDecls}
    {relation : FunDecl .impure → FunDecl .impure → Prop}
    {source target : JoinEnv}
    (hrelated :
      JoinEnv.RelatedOnUsed used relation source target)
    (decl : FunDecl .impure)
    (hdead : used.contains decl.fvarId = false) :
    JoinEnv.RelatedOnUsed used relation (source.insert decl) target := by
  intro fvarId hlive sourceDecl hsource
  have hname :
      fvarId.name ≠ decl.fvarId.name :=
    UsedLocalDecls.excludesName_of_not_contains hdead fvarId hlive
  unfold JoinEnv.insert at hsource
  split at hsource
  · rename_i heq
    exfalso
    apply hname
    exact Name.beq_iff_eq.mp heq
  · exact hrelated fvarId hlive sourceDecl hsource

end JoinEnv.RelatedOnUsed

/--
Every source join selected either by the current live set or by a stable
protected predicate has a related target declaration.

The protected predicate retains declarations needed by a later jump into a
join body even after ordinary backward liveness has moved past the join's
definition site.
-/
def JoinEnv.RelatedOnUsedOr
    (used : UsedLocalDecls)
    (ambient : FVarId → Prop)
    (relation : FunDecl .impure → FunDecl .impure → Prop)
    (source target : JoinEnv) : Prop :=
  ∀ fvarId,
    (UsedLocalDecls.Live used fvarId ∨ ambient fvarId) →
      ∀ sourceDecl, source fvarId = some sourceDecl →
        ∃ targetDecl,
          target fvarId = some targetDecl ∧
            relation sourceDecl targetDecl

namespace JoinEnv.RelatedOnUsedOr

/-- Relatedness is preserved when the selected identifier predicate shrinks. -/
theorem mono
    {smaller larger : UsedLocalDecls}
    {smallerProtected largerProtected : FVarId → Prop}
    {relation : FunDecl .impure → FunDecl .impure → Prop}
    {source target : JoinEnv}
    (hrelated :
      JoinEnv.RelatedOnUsedOr larger largerProtected relation
        source target)
    (hselected :
      ∀ fvarId,
        (UsedLocalDecls.Live smaller fvarId ∨
            smallerProtected fvarId) →
          UsedLocalDecls.Live larger fvarId ∨
            largerProtected fvarId) :
    JoinEnv.RelatedOnUsedOr smaller smallerProtected relation
      source target := by
  intro fvarId hsmaller
  exact hrelated fvarId (hselected fvarId hsmaller)

/--
Inserting a source-only declaration preserves relatedness when its name is
excluded from every live or protected identifier.
-/
theorem insertSourceExcluded
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {relation : FunDecl .impure → FunDecl .impure → Prop}
    {source target : JoinEnv}
    (hrelated :
      JoinEnv.RelatedOnUsedOr used ambient relation source target)
    (decl : FunDecl .impure)
    (hexcluded :
      ∀ fvarId,
        (UsedLocalDecls.Live used fvarId ∨ ambient fvarId) →
          fvarId.name ≠ decl.fvarId.name) :
    JoinEnv.RelatedOnUsedOr used ambient relation
      (source.insert decl) target := by
  intro fvarId hselected sourceDecl hsource
  have hname := hexcluded fvarId hselected
  unfold JoinEnv.insert at hsource
  split at hsource
  · rename_i heq
    exfalso
    apply hname
    exact Name.beq_iff_eq.mp heq
  · exact hrelated fvarId hselected sourceDecl hsource

/--
Inserting related declarations at the same identifier extends live-or-
protected environment relatedness.
-/
theorem insert
    {used : UsedLocalDecls}
    {ambient : FVarId → Prop}
    {relation : FunDecl .impure → FunDecl .impure → Prop}
    {source target : JoinEnv}
    (hrelated :
      JoinEnv.RelatedOnUsedOr used ambient relation source target)
    (sourceDecl targetDecl : FunDecl .impure)
    (hids : sourceDecl.fvarId = targetDecl.fvarId)
    (hdecls : relation sourceDecl targetDecl) :
    JoinEnv.RelatedOnUsedOr used ambient relation
      (source.insert sourceDecl) (target.insert targetDecl) := by
  intro fvarId hselected foundSource hsource
  unfold JoinEnv.insert at hsource ⊢
  split at hsource
  · rename_i hsourceId
    have hfound : foundSource = sourceDecl := by
      exact (Option.some.inj hsource).symm
    subst foundSource
    refine ⟨targetDecl, ?_, hdecls⟩
    rw [← hids]
    simp only [hsourceId, ↓reduceIte]
  · rename_i hsourceId
    obtain ⟨foundTarget, htarget, hfound⟩ :=
      hrelated fvarId hselected foundSource hsource
    refine ⟨foundTarget, ?_, hfound⟩
    have htargetId :
        (fvarId == targetDecl.fvarId) = false := by
      rw [← hids]
      cases hcomparison : (fvarId == sourceDecl.fvarId) with
      | false => rfl
      | true => exact (hsourceId hcomparison).elim
    simp only [htargetId]
    exact htarget

end JoinEnv.RelatedOnUsedOr

/--
Two join declarations are related by one dead-local trace on
their bodies while preserving every declaration field used by parameter
binding and jump lookup.
-/
inductive DeadJoinDeclTrace :
    FunDecl .impure → FunDecl .impure → Prop where
  | mk
      {start finish : UsedLocalDecls}
      {joinId : FVarId}
      {binderName : Name}
      {params : Array (Param .impure)}
      {type : Expr}
      {sourceBody targetBody : Code .impure}
      (body :
        DeadCodeTrace start sourceBody finish targetBody) :
      DeadJoinDeclTrace
        (.mk joinId binderName params type sourceBody)
        (.mk joinId binderName params type targetBody)

namespace DeadJoinDeclTrace

/-- Traced join declarations bind the same parameter list. -/
theorem params_eq
    {source target : FunDecl .impure}
    (htrace : DeadJoinDeclTrace source target) :
    source.params = target.params := by
  cases htrace
  rfl

end DeadJoinDeclTrace

/--
One lexical scope contains every local identifier recorded by another scope.

Only the `used` component is relevant here: retained join bodies need their
captured locals protected when execution later enters the body.
-/
def Scope.UsedExtends (smaller larger : Scope) : Prop :=
  ∀ fvarId, smaller.used fvarId → larger.used fvarId

/--
Code readiness together with lexical accounting for every join
identifier admitted by the current scope.

The accounting field is threaded beside `CodeReady` because readiness may be
stated at an arbitrary scope, while retained-join simulation starts from
`Scope.empty` and must preserve this invariant through every lexical
transition.
-/
structure CodeReadyWithJoinNames
    (globals : GlobalInfo)
    (limits : RuntimeLimits)
    (scope : Scope)
    (code : Code .impure) : Prop where
  ready :
    CodeReady globals limits scope code
  joinNamesUsed :
    Scope.JoinNamesUsed scope

namespace CodeReadyWithJoinNames

/-- A ready let continuation inherits readiness and join-name accounting. -/
theorem letNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {decl : LetDecl .impure}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.let decl next)) :
    CodeReadyWithJoinNames globals limits
      (scope.addVariable decl.fvarId) next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | letDecl hvalue hfresh hnext =>
          exact
            ⟨hnext,
              Scope.JoinNamesUsed.addVariable
                hjoins decl.fvarId⟩

/--
A ready join body inherits readiness in the captured scope extended by its
parameters.
-/
theorem joinBody
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {decl : FunDecl .impure}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.jp decl next)) :
    CodeReadyWithJoinNames globals limits
      (scope.addParams decl.params.toList) decl.value := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | joinPoint hjoinFresh hparamsFresh hparamsDistinct hbody hnext =>
          exact
            ⟨hbody,
              Scope.JoinNamesUsed.addParams
                hjoins decl.params.toList⟩

/--
A ready join continuation inherits readiness in the scope extended by the new
join declaration.
-/
theorem joinNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {decl : FunDecl .impure}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.jp decl next)) :
    CodeReadyWithJoinNames globals limits
      (scope.addJoin decl.fvarId decl.params.size) next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | joinPoint hjoinFresh hparamsFresh hparamsDistinct hbody hnext =>
          exact
            ⟨hnext,
              Scope.JoinNamesUsed.addJoin
                hjoins decl.fvarId decl.params.size⟩

/-- A selected case body inherits readiness and lexical join-name accounting. -/
theorem caseBody
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {typeName : Name}
    {resultType : Expr}
    {discr : FVarId}
    {alts : List (Alt .impure)}
    {tag : Nat}
    {body : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.cases <| .mk typeName resultType discr alts.toArray))
    (hselect :
      selectAlt? tag alts = some body) :
    CodeReadyWithJoinNames globals limits scope body := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | cases _ _ halts =>
          exact
            ⟨CodeReady.of_selectAlt?_some halts hselect,
              hjoins⟩

/-- Every arm of a ready case expression carries readiness. -/
theorem caseAlts
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {typeName : Name}
    {resultType : Expr}
    {discr : FVarId}
    {alts : List (Alt .impure)}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.cases <| .mk typeName resultType discr alts.toArray)) :
    ∀ alt ∈ alts, AltReady globals limits scope alt := by
  cases hready.ready with
  | cases _ _ halts =>
      intro alt hmem
      exact
        halts alt
          (Array.mem_toList_iff.mpr
            (List.mem_toArray.mpr hmem))

/-- A ready object-field write exposes readiness of its continuation. -/
theorem objectSetNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {objectId : FVarId}
    {index : Nat}
    {value : Arg .impure}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.oset objectId index value next)) :
    CodeReadyWithJoinNames globals limits scope next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | objectSet _ _ hnext =>
          exact ⟨hnext, hjoins⟩

/-- A ready machine-word write exposes readiness of its continuation. -/
theorem usizeSetNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {objectId valueId : FVarId}
    {index : Nat}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.uset objectId index valueId next)) :
    CodeReadyWithJoinNames globals limits scope next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | usizeSet _ _ hnext =>
          exact ⟨hnext, hjoins⟩

/-- A ready scalar-byte write exposes readiness of its continuation. -/
theorem scalarSetNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {objectId valueId : FVarId}
    {index offset : Nat}
    {type : Expr}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.sset objectId index offset valueId type next)) :
    CodeReadyWithJoinNames globals limits scope next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | scalarSet _ _ _ hnext =>
          exact ⟨hnext, hjoins⟩

/-- A ready tag write exposes readiness of its continuation. -/
theorem setTagNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {objectId : FVarId}
    {tag : Nat}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.setTag objectId tag next)) :
    CodeReadyWithJoinNames globals limits scope next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | setTag _ _ hnext =>
          exact ⟨hnext, hjoins⟩

/-- A ready reference-count increment exposes readiness of its continuation. -/
theorem incrementNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.inc objectId count check persistent next)) :
    CodeReadyWithJoinNames globals limits scope next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | increment _ hnext =>
          exact ⟨hnext, hjoins⟩

/-- A ready reference-count decrement exposes readiness of its continuation. -/
theorem decrementNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {objectId : FVarId}
    {count : Nat}
    {check persistent : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.dec objectId count check persistent objects next)) :
    CodeReadyWithJoinNames globals limits scope next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | decrement _ _ hnext =>
          exact ⟨hnext, hjoins⟩

/-- A ready direct deletion exposes readiness of its continuation. -/
theorem deleteNext
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {objectId : FVarId}
    {next : Code .impure}
    (hready :
      CodeReadyWithJoinNames globals limits scope
        (.del objectId next)) :
    CodeReadyWithJoinNames globals limits scope next := by
  cases hready with
  | mk hcode hjoins =>
      cases hcode with
      | delete _ hnext =>
          exact ⟨hnext, hjoins⟩

end CodeReadyWithJoinNames

namespace AltReadyBody

/-- Readiness of a constructor alternative exposes readiness of its body. -/
theorem constructorCode
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {info : CtorInfo}
    {code : Code .impure}
    (hready :
      AltReady globals limits scope (.ctorAlt info code)) :
    CodeReady globals limits scope code := by
  cases hready
  assumption

/-- Readiness of a default alternative exposes readiness of its body. -/
theorem defaultCode
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {code : Code .impure}
    (hready :
      AltReady globals limits scope (.default code)) :
    CodeReady globals limits scope code := by
  cases hready
  assumption

end AltReadyBody

mutual

  /--
  A dead-local trace contains no retained join.

  This is a structural property only. It does not package semantic refinement
  for the trace.
  -/
  def DeadCodeTrace.JoinFree :
      (trace : DeadCodeTrace start source finish target) → Prop
    | .keepLet hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .eraseLet hnext _ _ =>
        DeadCodeTrace.JoinFree hnext
    | .keepJoin .. =>
        False
    | .eraseJoin hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .jump =>
        True
    | .cases halts =>
        DeadAltsTrace.JoinFree halts
    | .return =>
        True
    | .unreachable =>
        True
    | .keepObjectSet hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .eraseObjectSet hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .keepUSizeSet hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .eraseUSizeSet hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .keepScalarSet hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .eraseScalarSet hnext _ =>
        DeadCodeTrace.JoinFree hnext
    | .setTag hnext =>
        DeadCodeTrace.JoinFree hnext
    | .increment hnext =>
        DeadCodeTrace.JoinFree hnext
    | .decrement hnext =>
        DeadCodeTrace.JoinFree hnext
    | .delete hnext =>
        DeadCodeTrace.JoinFree hnext

  /-- One case alternative contains no retained join. -/
  def DeadAltTrace.JoinFree :
      (trace : DeadAltTrace start source finish target) → Prop
    | .constructor hcode =>
        DeadCodeTrace.JoinFree hcode
    | .default hcode =>
        DeadCodeTrace.JoinFree hcode

  /-- Every case alternative contains no retained join. -/
  def DeadAltsTrace.JoinFree :
      (trace : DeadAltsTrace start source finish target) → Prop
    | .nil =>
        True
    | .cons hhead htail =>
        DeadAltTrace.JoinFree hhead ∧
          DeadAltsTrace.JoinFree htail

end

end Runtime

end LeanCodegen
