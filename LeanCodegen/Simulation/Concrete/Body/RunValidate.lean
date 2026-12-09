/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Body.Validate
import LeanCodegen.Simulation.Concrete.Heap.CountedCascade

/-!
# The checked counted route on owned locals

`BodyProfile.checkRun` is the validator of `LocalsRunReady` (`Heap/CountedCascade.lean`), the
counted route whose nonpersistent `dec x 1 false false none` (`lean_dec_ref`) may be final and
free the fields of its object. The check walks a body against a `BodyWitness`, carrying the
headroom and the owned and borrowed locals; its soundness `BodyProfile.checkRun_sound` builds the
`LocalsRunReady` run, and `BodyProfile.checkRun_argumentsCountedRefines` the claim
`ArgumentsCountedRefines` of a generated function whose body passes it on its parameters: its
runs from callers whose arguments are `Runtime.ArgumentsReady` are counted calls (claim
level (1)).

The route is separate from `BodyModule.checkAt`: a `CalleeBodyReadyWith` body is simulated at
every caller state (`CalleeBodyReadyAt.countedReturnRecursive`), while the release of a
nonpersistent `dec` needs the entry precondition `Runtime.ArgumentsReady` of the arguments (a
`ReleaseReady` worklist on a single-threaded heap below its frontier), which the call contract of
this route carries (`LocalsRunReady.countedClightCallReturn`).

* `OwnedLocals.has`, `.fresh`, `.take`, `.takeAll`, `.ofArguments`: the list operations of the
  check on local identifiers, compared by the UTF-8 bytes of their names
  (`EmitC.Utf8.Name.bytesEq`), with their soundness lemmas.
* `ReleaseFacts`: the release header and the object layout that the `dec` node takes, or the
  external decrement header that the `decCall` node takes. `EndToEnd.inlineDecrementHeader`,
  `ReleaseFacts.of_inlineBuild`: every replacement runtime header of
  `InlineRuntimeHeaderClight.build` has that external decrement header.
* `BodyProfile.runLet`, `BodyProfile.runLet_sound`: the check of a `let` of a projection, a
  constructor or a scalar literal, and the owned and borrowed locals after it.
* `BodyProfile.checkRun`, `BodyProfile.checkRunArms`, `BodyProfile.checkRun_sound`: the check of
  a body and its soundness.
* `LocalsRunReady.emitJoinPoints_eq`: a run emits no join point outside its `cases` arms.
* `ArgumentsCountedRefines`, `BodyProfile.checkRun_argumentsCountedRefines`: the claim of the
  route, the refinement of a body from every caller whose arguments are
  `Runtime.ArgumentsReady`, and the claim of every function whose body passes the check on its
  parameters. A nonpersistent `dec` takes `ReleaseFacts`: at a runtime header with the Clight1
  bodies of `lean_dec` and `lean_dec_ref` (`DataRuntimeHeaderClight.build`) the release header
  and the object layout, for the `dec` node; at a header that declares them as external
  functions, their header certificate, for the `decCall` node, whose cold release is the
  external contract `RefCountRuntimeLayer.ColdRelease`.

Scope of the `dec` node: the object is a single-threaded constructor or an uncounted value; the
target model has no release rule for thread-shared counts or for objects other than
constructors (closures, arrays, strings, big numbers, thunks, references, tasks), and
`ArgumentsReady` excludes them. Not covered: calls and partial applications in the body, `lean_dec`
(`dec x 1 true false none`), scalar constructors, boxes and branches with join points.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

/-! ## Locals -/

namespace OwnedLocals

/-- `has fvarId locals`: `locals` has `fvarId`, the names compared by their UTF-8 bytes. -/
def has (fvarId : FVarId) (locals : List FVarId) : Bool :=
  locals.any fun other => Utf8.Name.bytesEq other.name fvarId.name

/-- Two local identifiers whose names `Utf8.Name.bytesEq` identifies are equal. -/
theorem eq_of_bytesEq {other fvarId : FVarId}
    (same : Utf8.Name.bytesEq other.name fvarId.name = true) : other = fvarId := by
  cases other
  cases fvarId
  exact congrArg FVarId.mk (Utf8.Name.bytesEq_iff.mp same)

/-- `has` is sound. -/
theorem mem_of_has {fvarId : FVarId} {locals : List FVarId} (checked : has fvarId locals = true) :
    fvarId ∈ locals := by
  obtain ⟨other, member, same⟩ := List.any_eq_true.mp checked
  exact eq_of_bytesEq same ▸ member

/-- `fresh fvarId locals`: no local of `locals` has the name of `fvarId`. -/
def fresh (fvarId : FVarId) (locals : List FVarId) : Bool :=
  locals.all fun other => !Utf8.Name.bytesEq other.name fvarId.name

/-- `fresh` is sound. -/
theorem ne_of_fresh {fvarId : FVarId} {locals : List FVarId}
    (checked : fresh fvarId locals = true) :
    ∀ other ∈ locals, other.name ≠ fvarId.name := by
  intro other member same
  have distinct := List.all_eq_true.mp checked other member
  rw [same, Utf8.Name.bytesEq_iff.mpr rfl] at distinct
  cases distinct

/-- `take fvarId locals`: `locals` without its first occurrence of `fvarId`, if it has one. -/
def take (fvarId : FVarId) : List FVarId → Option (List FVarId)
  | [] => none
  | other :: locals =>
      if Utf8.Name.bytesEq other.name fvarId.name then some locals
      else (take fvarId locals).map (other :: ·)

/-- `take` is sound: `fvarId` and the rest are a permutation of the locals. -/
theorem perm_of_take {fvarId : FVarId} :
    ∀ {locals rest : List FVarId}, take fvarId locals = some rest → locals.Perm (fvarId :: rest)
  | [], _, taken => by simp [take] at taken
  | other :: locals, rest, taken => by
      unfold take at taken
      split at taken
      · rename_i same
        cases taken
        rw [eq_of_bytesEq same]
      · cases restTaken : take fvarId locals with
        | none => simp [restTaken] at taken
        | some others =>
            simp only [restTaken, Option.map_some, Option.some.injEq] at taken
            subst taken
            exact ((perm_of_take restTaken).cons other).trans (List.Perm.swap fvarId other others)

/-- `takeAll fvarIds locals`: `locals` without one occurrence of each of `fvarIds`, if it has
them. -/
def takeAll : List FVarId → List FVarId → Option (List FVarId)
  | [], locals => some locals
  | fvarId :: fvarIds, locals => (take fvarId locals).bind (takeAll fvarIds)

/-- `takeAll` is sound: `fvarIds` and the rest are a permutation of the locals. -/
theorem perm_of_takeAll :
    ∀ {fvarIds locals rest : List FVarId}, takeAll fvarIds locals = some rest →
      locals.Perm (fvarIds ++ rest)
  | [], _, _, taken => by
      simp only [takeAll, Option.some.injEq] at taken
      subst taken
      exact .refl _
  | fvarId :: fvarIds, locals, rest, taken => by
      cases first : take fvarId locals with
      | none => simp [takeAll, first] at taken
      | some middle =>
          have restTaken : takeAll fvarIds middle = some rest := by
            simpa [takeAll, first] using taken
          exact (perm_of_take first).trans ((perm_of_takeAll restTaken).cons fvarId)

/-- `ofArguments arguments`: the local identifiers of the arguments, when every argument is a
local. -/
def ofArguments : List (Arg .impure) → Option (List FVarId)
  | [] => some []
  | argument :: arguments =>
      match argument with
      | .fvar fvarId => (ofArguments arguments).map (fvarId :: ·)
      | _ => none

/-- `ofArguments` is sound. -/
theorem eq_of_ofArguments :
    ∀ {arguments : List (Arg .impure)} {fvarIds : List FVarId},
      ofArguments arguments = some fvarIds → arguments = fvarIds.map .fvar
  | [], _, found => by
      simp only [ofArguments, Option.some.injEq] at found
      subst found
      rfl
  | argument :: arguments, fvarIds, found => by
      cases argument
      case fvar fvarId =>
        cases rest : ofArguments arguments with
        | none => simp [ofArguments, rest] at found
        | some restIds =>
            simp only [ofArguments, rest, Option.map_some, Option.some.injEq] at found
            subst found
            rw [eq_of_ofArguments rest]
            rfl
      all_goals simp [ofArguments] at found

end OwnedLocals

/-! ## The check -/

/--
`ReleaseFacts program projectionIds runtimeHeader`: either `runtimeHeader` has the Clight1 release
chain of `lean_dec_ref` at identifiers `ids` whose projection identifiers are `projectionIds`, and
`program` has the `lean_object` layout at them, the facts of the `dec` node of `LocalsRunReady`;
or `runtimeHeader` declares `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` as external
functions, the fact of its `decCall` node.
-/
def ReleaseFacts (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (runtimeHeader : Program.HeaderBoundary) : Prop :=
  (∃ ids : CtorReleaseHeaderClight.Identifiers,
    GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate LP64ClightContext.context
        runtimeHeader ids ∧
      projectionIds = ids.projection ∧
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection)) ∨
    Nonempty
      (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)

/-- The replacement runtime header built by `InlineRuntimeHeaderClight.build` (`headerBuilt`)
declares `lean_dec`, `lean_dec_ref` and `lean_dec_ref_known` as externals, since its inline slice
does not define them, and so has their header certificate. -/
theorem _root_.LeanCodegen.EndToEnd.inlineDecrementHeader
    {imports : List String} {header : Program.HeaderBoundary}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
        .ok header) :
    Nonempty
      (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        header) := by
  obtain ⟨dec⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (OwnershipDecrementHeaderClight.decSpec LP64ClightContext.context)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipDecrementHeaderClight.decSpec_mem_externalSpecs _) (by decide))
      headerBuilt
  obtain ⟨decRef⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (OwnershipDecrementHeaderClight.decRefSpec LP64ClightContext.context)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipDecrementHeaderClight.decRefSpec_mem_externalSpecs _) (by decide))
      headerBuilt
  obtain ⟨knownLayout⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (OwnershipDecrementHeaderClight.knownLayoutSpec LP64ClightContext.context)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (OwnershipDecrementHeaderClight.knownLayoutSpec_mem_externalSpecs _) (by decide))
      headerBuilt
  exact ⟨{ dec := dec, decRef := decRef, knownLayout := knownLayout }⟩

/-- The release facts hold at every replacement runtime header built by
`InlineRuntimeHeaderClight.build`, for every program and projection identifiers: the external
decrement declarations (`EndToEnd.inlineDecrementHeader`). -/
theorem ReleaseFacts.of_inlineBuild {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {imports : List String}
    {header : Program.HeaderBoundary}
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports =
        .ok header) :
    ReleaseFacts program projectionIds header :=
  .inr (EndToEnd.inlineDecrementHeader headerBuilt)

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives}

/-- `profile.runLet declaration headroom owned borrowed`: the owned and borrowed locals after the
`let` of `declaration`, when it passes its check: a projection of an object type of an owned or
borrowed local, which borrows the result; a constructor with a field of local arguments that
are owned, with room for the headroom in the count `1` of the object, which takes the place of
its arguments; or a scalar literal. The result is not an owned local. -/
def BodyProfile.runLet
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) (headroom : Nat) (owned borrowed : List FVarId) :
    Option (List FVarId × List FVarId) :=
  match declaration.value with
  | .oproj _ objectId =>
      if profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
          profile.composites.isSome && Direct.isObjectType declaration.type &&
          OwnedLocals.has objectId (owned ++ borrowed) &&
          OwnedLocals.fresh declaration.fvarId owned then
        some (owned, declaration.fvarId :: borrowed)
      else none
  | .ctor info arguments =>
      if profile.constructorLayer.isSome && profile.setterHeader.isSome &&
          !(info.size = 0 && info.usize = 0 && info.ssize = 0) &&
          decide (1 + headroom < 2 ^ 31) then
        match OwnedLocals.ofArguments arguments.toList with
        | some argumentIds =>
            match OwnedLocals.takeAll argumentIds owned with
            | some others =>
                if OwnedLocals.fresh declaration.fvarId others then
                  some (declaration.fvarId :: others, borrowed)
                else none
            | none => none
        | none => none
      else none
  | .lit literal =>
      if profile.literal.isSome && isScalarLiteral literal &&
          OwnedLocals.fresh declaration.fvarId owned then
        some (owned, borrowed)
      else none
  | _ => none

mutual

/-- `profile.checkRun release callee finalHeadroom witness headroom owned borrowed code`: the
witness matches the body `code` of `callee` node by node, from `headroom` with the owned locals
`owned` and the borrowed ones `borrowed` to `finalHeadroom` at each return: a `leaf` for a
`return`; a `value` for a `let` that passes `BodyProfile.runLet`; an `rc` for a persistent
`inc`, a persistent `dec` when the profile has the decrement steps, a nonpersistent `inc` by at
most `0x10000` and the headroom of an owned or borrowed local when the profile has `counts`, or
`dec x 1 false false none` of an owned local when the profile has the decrement steps and
`counts` and `release` has the release facts, after which no local is borrowed; and a `cases`
that passes `checkCases`, whose arms pass on the same locals. -/
def BodyProfile.checkRun
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (callee : GeneratedCallee program runtime) (finalHeadroom : Nat) :
    BodyWitness → Nat → List FVarId → List FVarId → Code .impure → Bool
  | .leaf, headroom, _, _, code =>
      match code with
      | .return _ => decide (finalHeadroom ≤ headroom)
      | _ => false
  | .value next, headroom, owned, borrowed, code =>
      match code with
      | .let declaration rest =>
          match profile.runLet declaration headroom owned borrowed with
          | some (owned', borrowed') =>
              BodyProfile.checkRun profile release callee finalHeadroom next headroom owned'
                borrowed' rest
          | none => false
      | _ => false
  | .rc next, headroom, owned, borrowed, code =>
      match code with
      | .inc objectId count _ persistent rest =>
          if persistent then
            BodyProfile.checkRun profile release callee finalHeadroom next headroom owned
              borrowed rest
          else
            profile.counts.isSome && decide (count ≤ 0x10000) && decide (count ≤ headroom) &&
              OwnedLocals.has objectId (owned ++ borrowed) &&
              BodyProfile.checkRun profile release callee finalHeadroom next (headroom - count)
                (List.replicate count objectId ++ owned) borrowed rest
      | .dec objectId count check persistent objects rest =>
          if persistent then
            profile.decrement.isSome &&
              BodyProfile.checkRun profile release callee finalHeadroom next headroom owned
                borrowed rest
          else
            match OwnedLocals.take objectId owned with
            | some others =>
                release.isSome && profile.decrement.isSome && profile.counts.isSome &&
                  decide (count = 1) && !check && objects.isNone &&
                  BodyProfile.checkRun profile release callee finalHeadroom next headroom others
                    [] rest
            | none => false
      | _ => false
  | .cases arms, headroom, owned, borrowed, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          checkCases callee discriminant alternatives.toList &&
            BodyProfile.checkRunArms profile release callee finalHeadroom arms headroom owned
              borrowed alternatives.toList
      | _ => false
  | _, _, _, _, _ => false
  termination_by structural witness => witness

/-- `profile.checkRunArms release callee finalHeadroom arms headroom owned borrowed
alternatives`: one witness of `arms` for each alternative of `alternatives`, in order, and each
passes `BodyProfile.checkRun` on the same locals. -/
def BodyProfile.checkRunArms
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (callee : GeneratedCallee program runtime) (finalHeadroom : Nat) :
    List BodyWitness → Nat → List FVarId → List FVarId → List (Alt .impure) → Bool
  | [], _, _, _, [] => true
  | arm :: arms, headroom, owned, borrowed, alternative :: alternatives =>
      BodyProfile.checkRun profile release callee finalHeadroom arm headroom owned borrowed
          alternative.getCode &&
        BodyProfile.checkRunArms profile release callee finalHeadroom arms headroom owned borrowed
          alternatives
  | _, _, _, _, _ => false
  termination_by structural arms => arms

end

end

/-! ## The claim -/

/--
`ArgumentsCountedRefines program runtime projectionIds primitives function declaration code
headroom finalHeadroom`: the Clight function `function` of `program` refines the impure LCNF body
`code` of `declaration` from every caller whose arguments are `Runtime.ArgumentsReady`. In the
model of `primitives`, every terminating run of `code` entered with arguments of the parameter
types of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in `bodyState`
is a `CountedClightCallReturn` of `function` in `clightModel program runtime` at `projectionIds`,
from `headroom` to `finalHeadroom`, from `state` to `Source.Model.leave state bodyState` with
`result`, which has the generated type of the result type of `declaration`, when the arguments
are `ArgumentsReady` in `state`.

The premise `ArgumentsReady arguments state`, stated on the source state of the caller: every
object that the arguments reach (through the object fields of single-threaded constructors) is
allocated and is uncounted or a single-threaded constructor whose count is at least the number
of times the arguments and the object fields of the heap name it; every object of the heap is
single-threaded, below the allocation frontier, and names only addresses below it. The target
model has no release rule for thread-shared counts or for objects other than constructors
(closures, arrays, strings, big numbers, thunks, references, tasks), and the premise excludes
them. `CountedClightCallReturn` adds the caller-side premises `AllocationStateRelation` and
`CountsReady headroom` of the memory.
-/
def ArgumentsCountedRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List LeanCodegen.Runtime.Value) (state entryState : LeanCodegen.Runtime.State)
    (result : LeanCodegen.Runtime.Value) (bodyState : LeanCodegen.Runtime.State),
    LeanCodegen.Runtime.ArgumentsReady arguments state →
    ParametersTyped declaration.params.toList arguments →
    bindParams (LeanCodegen.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturn program runtime projectionIds function
      (GeneratedValueType · declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result

/-! ## Soundness -/

/-- A run on owned locals emits no join point outside its `cases` arms. -/
theorem LocalsRunReady.emitJoinPoints_eq
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {finalHeadroom headroom : Nat}
    {owned borrowed : List FVarId} {code : Code .impure}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom headroom owned borrowed code) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  induction ready
  all_goals first
    | assumption
    | (simp only [Direct.emitJoinPoints]; assumption)
    | simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
  {callee : GeneratedCallee program runtime} {finalHeadroom : Nat}

/-- `BodyProfile.runLet` is sound: a `let` that passes the check, followed by a run on the locals
after it, is a run on the locals before it. -/
theorem BodyProfile.runLet_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure} {headroom : Nat}
    {owned borrowed owned' borrowed' : List FVarId}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ran : profile.runLet declaration headroom owned borrowed = some (owned', borrowed'))
    (nextReady :
      LocalsRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom headroom owned' borrowed' next) :
    LocalsRunReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type finalHeadroom headroom owned borrowed (.let declaration next) := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  unfold BodyProfile.runLet at ran
  split at ran
  · rename_i valueShape
    split at ran
    · rename_i checked
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
      obtain ⟨⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
        objectType⟩, source⟩, fresh⟩ := checked
      cases ran
      exact .projection projectionIds_eq certificate composites_eq valueShape objectType
        (List.mem_append.mp (OwnedLocals.mem_of_has source)) (OwnedLocals.ne_of_fresh fresh)
        nextReady
    · cases ran
  · rename_i info _ valueShape
    split at ran
    · rename_i checked
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
      obtain ⟨⟨⟨⟨⟨includes⟩, _⟩, ⟨⟨⟨setterHeader⟩⟩, _⟩⟩, reference⟩, room⟩ := checked
      split at ran
      · rename_i argumentIds argumentsShape
        split at ran
        · rename_i others taken
          split at ran
          · rename_i fresh
            cases ran
            exact .perm (OwnedLocals.perm_of_takeAll taken)
              (.constructor includes directContext_eq setterHeader valueShape
                (fun both => by rw [both] at reference; cases reference)
                (OwnedLocals.eq_of_ofArguments argumentsShape) (of_decide_eq_true room)
                (OwnedLocals.ne_of_fresh fresh) nextReady)
          · cases ran
        · cases ran
      · cases ran
    · cases ran
  · rename_i literal valueShape
    split at ran
    · rename_i checked
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
      obtain ⟨⟨⟨⟨refinement⟩, _⟩, scalar⟩, fresh⟩ := checked
      cases ran
      exact .scalarLiteral directContext_eq refinement valueShape (isScalarLiteral_sound scalar)
        (OwnedLocals.ne_of_fresh fresh) nextReady
    · cases ran
  · cases ran

/-- `checkCases` is sound for runs: a `cases` that passes the check, each of whose alternatives
is a run on the same locals, is a run on them. -/
theorem checkCases_run {headroom : Nat} {owned borrowed : List FVarId} {typeName : Name}
    {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
    (checked : checkCases callee discriminant alternatives = true)
    (armsReady :
      ∀ alternative ∈ alternatives,
        LocalsRunReady certified program runtime projectionIds primitives callee.directContext
          callee.declaration.type finalHeadroom headroom owned borrowed alternative.getCode) :
    LocalsRunReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type finalHeadroom headroom owned borrowed
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  have joinPoints :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [] :=
    fun alternative member => (armsReady alternative member).emitJoinPoints_eq
  unfold checkCases at checked
  split at checked
  · rename_i type lookup
    split at checked
    · rename_i route
      split at checked
      · rename_i uint8
        exact .scalarSwitch route lookup uint8 joinPoints armsReady
      · cases checked
    · rename_i route
      have uint8 := eq_of_isConstType checked
      subst uint8
      exact .scalarIf lookup route joinPoints armsReady
  · cases checked

mutual

/-- `BodyProfile.checkRun` is sound: a body of `callee` whose returns have the representation of
its result type and that passes the check against a witness from `headroom` with the owned locals
`owned` and the borrowed ones `borrowed` is a `LocalsRunReady` run on them to `finalHeadroom`. -/
theorem BodyProfile.checkRun_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary) :
    ∀ (witness : BodyWitness) (headroom : Nat) (owned borrowed : List FVarId)
      (code : Code .impure),
      ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code →
      profile.checkRun release callee finalHeadroom witness headroom owned borrowed code = true →
      LocalsRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom headroom owned borrowed code
  | .leaf, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | «return» fvarId =>
          simp only [BodyProfile.checkRun, decide_eq_true_eq] at checked
          exact .return fvarId returns.returned checked
      | _ => simp [BodyProfile.checkRun] at checked
  | .value next, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyProfile.checkRun] at checked
          split at checked
          · rename_i owned' borrowed' ran
            exact BodyProfile.runLet_sound baseContext_eq ran
              (BodyProfile.checkRun_sound baseContext_eq next headroom owned' borrowed' rest
                returns.letDecl_next checked)
          · cases checked
      | _ => simp [BodyProfile.checkRun] at checked
  | .rc next, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | inc objectId count check persistent rest =>
          cases persistent with
          | true =>
              simp only [BodyProfile.checkRun, ↓reduceIte] at checked
              exact .persistentInc
                (BodyProfile.checkRun_sound baseContext_eq next headroom owned borrowed rest
                  returns.increment_next checked)
          | false =>
              simp only [BodyProfile.checkRun, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at checked
              obtain ⟨⟨⟨⟨counts, small⟩, le⟩, source⟩, nextChecked⟩ := checked
              obtain ⟨⟨includes, ⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp counts
              have ready :=
                LocalsRunReady.inc (check := check) includes header small
                  (List.mem_append.mp (OwnedLocals.mem_of_has source))
                  (BodyProfile.checkRun_sound baseContext_eq next (headroom - count) _ borrowed
                    rest returns.increment_next nextChecked)
              rwa [Nat.sub_add_cancel le] at ready
      | dec objectId count check persistent objects rest =>
          cases persistent with
          | true =>
              simp only [BodyProfile.checkRun, ↓reduceIte, Bool.and_eq_true] at checked
              obtain ⟨decrement, nextChecked⟩ := checked
              obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
              exact .persistentDec decrementRefinement
                (BodyProfile.checkRun_sound baseContext_eq next headroom owned borrowed rest
                  returns.decrement_next nextChecked)
          | false =>
              simp only [BodyProfile.checkRun, Bool.false_eq_true, ↓reduceIte] at checked
              split at checked
              · rename_i others taken
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  Option.isNone_iff_eq_none] at checked
                obtain ⟨⟨⟨⟨⟨⟨releaseSome, decrement⟩, counts⟩, one⟩, unchecked⟩, noObjects⟩,
                  nextChecked⟩ := checked
                subst one unchecked noObjects
                obtain ⟨⟨facts⟩, _⟩ := Option.isSome_iff_exists.mp releaseSome
                obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
                obtain ⟨⟨includes, _⟩, _⟩ := Option.isSome_iff_exists.mp counts
                have nextReady :=
                  BodyProfile.checkRun_sound baseContext_eq next headroom others [] rest
                    returns.decrement_next nextChecked
                rcases facts with ⟨ids, releaseCertificate, projectionIds_eq, objectLayout⟩ |
                  header
                · exact .perm (OwnedLocals.perm_of_take taken)
                    (.dec decrementRefinement releaseCertificate projectionIds_eq includes
                      objectLayout nextReady)
                · obtain ⟨header⟩ := header
                  exact .perm (OwnedLocals.perm_of_take taken)
                    (.decCall decrementRefinement header includes nextReady)
              · cases checked
      | _ => simp [BodyProfile.checkRun] at checked
  | .cases arms, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyProfile.checkRun, Bool.and_eq_true] at checked
          cases returns with
          | cases alternativesReady =>
              exact checkCases_run checked.1
                (BodyProfile.checkRunArms_sound baseContext_eq arms headroom owned borrowed
                  alternatives alternativesReady checked.2)
      | _ => simp [BodyProfile.checkRun] at checked
  | .hole, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .setters _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .call _ _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .pap _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .read _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .once _ _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  termination_by structural witness => witness

/-- `BodyProfile.checkRunArms` is sound: alternatives whose returns have the representation of
the result type of `callee` and that pass the check against the witnesses `arms` are runs on the
same locals. -/
theorem BodyProfile.checkRunArms_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary) :
    ∀ (arms : List BodyWitness) (headroom : Nat) (owned borrowed : List FVarId)
      (alternatives : List (Alt .impure)),
      (∀ alternative ∈ alternatives,
        ReturnTypeReadiness.AltReady callee.directContext callee.declaration.type alternative) →
      profile.checkRunArms release callee finalHeadroom arms headroom owned borrowed
          alternatives = true →
      ∀ alternative ∈ alternatives,
        LocalsRunReady certified program runtime projectionIds primitives callee.directContext
          callee.declaration.type finalHeadroom headroom owned borrowed alternative.getCode
  | [], _, _, _, [], _, _ => fun _ member => nomatch member
  | [], _, _, _, _ :: _, _, checked => by simp [BodyProfile.checkRunArms] at checked
  | _ :: _, _, _, _, [], _, checked => by simp [BodyProfile.checkRunArms] at checked
  | arm :: arms, headroom, owned, borrowed, first :: alternatives, returns, checked => by
      simp only [BodyProfile.checkRunArms, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.mp member with same | member
      · subst same
        have codeReady :
            ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type
              alternative.getCode := by
          cases returns alternative List.mem_cons_self with
          | constructor hcode => exact hcode
          | default hcode => exact hcode
        exact BodyProfile.checkRun_sound baseContext_eq arm headroom owned borrowed
          alternative.getCode codeReady checked.1
      · exact BodyProfile.checkRunArms_sound baseContext_eq arms headroom owned borrowed
          alternatives (fun other member => returns other (List.mem_cons_of_mem _ member))
          checked.2 alternative member
  termination_by structural arms => arms

end

/--
**A generated function whose body passes the run check on its parameters refines it from
`ArgumentsReady` arguments (claim level (1)).** When the body of `callee` passes
`BodyProfile.checkRun` against a witness from `headroom` with all its parameters owned and no
borrowed local, and the parameters have distinct names, the function has
`ArgumentsCountedRefines` from `headroom` to `finalHeadroom` (`BodyProfile.checkRun_sound`,
`LocalsRunReady.countedClightCallReturn`). This holds for every body the check accepts.
-/
theorem BodyProfile.checkRun_argumentsCountedRefines
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {witness : BodyWitness} {headroom : Nat}
    (checked :
      profile.checkRun release callee finalHeadroom witness headroom
        (callee.declaration.params.toList.map Param.fvarId) [] callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup) :
    ArgumentsCountedRefines program runtime projectionIds primitives callee.lowered.function
      callee.declaration callee.code headroom finalHeadroom :=
  fun _ _ _ _ _ entry typed bound execution =>
    LocalsRunReady.countedClightCallReturn callee
      (BodyProfile.checkRun_sound (certified := certified) baseContext_eq witness headroom _ []
        callee.code callee.returnTypesReady checked)
      checkedProgramInput baseContext_eq entry nodup typed bound execution

end

end LeanCodegen.CompCert.V318.Concrete.Runtime
