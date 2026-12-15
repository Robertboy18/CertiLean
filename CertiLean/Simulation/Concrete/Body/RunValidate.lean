/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.CoveredCheck
import CertiLean.Simulation.Concrete.Body.Validate
import CertiLean.Simulation.Concrete.Heap.CountedCascade
import CertiLean.Simulation.Concrete.Heap.StaticsCall

/-!
# The checked counted route on owned locals

`BodyProfile.checkRun` is the validator of `LocalsRunReady` (`Heap/CountedCascade.lean`), the
counted route whose nonpersistent `dec x 1 false false none` (`lean_dec_ref`), `dec x 1 true
false none` (`lean_dec`) and `dec x 1 c false (some n)` (`lean_dec_ref_known`) may be final and
free the fields of their object. The check walks a body
against a `BodyWitness`, carrying the headroom and the owned and borrowed locals; its soundness
`BodyProfile.checkRun_sound` builds the `LocalsRunReady` run, and
`BodyProfile.checkRun_argumentsCountedRefines` the claim `ArgumentsCountedRefines` of a generated
function whose body passes it on its parameters: its runs from callers whose arguments are
`Runtime.ArgumentsReady` are counted calls (claim level (1)).

The route is separate from `BodyModule.checkAt`: a `CalleeBodyReadyWith` body is simulated at
every caller state (`CalleeBodyReadyWith.countedReturnRecursive`), while the release of a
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
* `RunCallTarget`, `.functions`, `.module`: a function of the program that the `call` node calls,
  with the call relation that covers its calls in `primitives`, the facts of its calls that
  `LocalsRunReady.call` takes, and its call table.
* `BodyProfile.runLet`, `BodyProfile.runLet_sound`: the check of a `let` of a projection, a
  constructor or a scalar literal, and the owned and borrowed locals after it.
* `BodyProfile.checkRun`, `BodyProfile.checkRunArms`, `BodyProfile.checkRun_sound`: the check of
  a body and its soundness.
* `LocalsRunReady.emitJoinPoints_eq`: a run emits no join point outside its `cases` arms.
* `globalsAbsent`, `globalsAbsent_sound`: the check that no identifier of a definition of the
  program is a parameter or variable of a function.
* `ArgumentsCountedRefines`, `BodyProfile.checkRun_argumentsCountedRefines`: the claim of the
  route, the refinement of a body from every caller whose arguments are
  `Runtime.ArgumentsReady`, and the claim of every function whose body passes the check on its
  parameters. A nonpersistent `dec` takes `ReleaseFacts`: at a runtime header with the Clight1
  bodies of `lean_dec` and `lean_dec_ref` (`DataRuntimeHeaderClight.build`) the release header
  and the object layout, for the `dec` node; at a header that declares them as external
  functions, their header certificate, for the `decCall` node, whose cold release is the
  external contract `RefCountRuntimeLayer.ColdRelease`. The check takes `lean_dec` only through
  its second argument `decHeader`, the header certificate of the external declarations, which
  the `decCall` node takes at every check flag.
* `BodyProfile.checkRun_countedClightCallReturn`: the counted call of such a function from
  `Runtime.CountedArgumentsReady` arguments, which may share the heap with the caller's other
  values (the form of a call of the function from another run).

Scope of the `dec` node: the object is a single-threaded constructor or an uncounted value; the
target model has no release rule for thread-shared counts or for objects other than
constructors (closures, arrays, strings, big numbers, thunks, references, tasks), and
`ArgumentsReady` excludes them. Scope of the `call` node: ordinary calls of the functions of
`runCalls`, whose facts are premises of the target. Not covered: other calls and partial
applications in the body,
`lean_dec` (`dec x 1 true false none`) without the external decrement header, scalar
constructors, boxes and branches with join points.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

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
theorem _root_.CertiLean.EndToEnd.inlineDecrementHeader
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

/-- The entry `(name, type, once, slot, cell, init)` of a once target in a table of once cells of
the run route (`LocalsRunReady`). -/
def OnceTarget.runEntry {program : CheckedProgram} (target : OnceTarget program) :
    Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident :=
  (target.name, .const target.typeName [], target.ids.once, target.slot, target.cell, target.init)

/--
`RunCallTarget program runtime projectionIds primitives` is a call target of the run check: a
declaration `declaration` whose Clight function `function` the program defines under `identifier`,
in a program whose definition names are distinct, and a relation `calls` of its calls from the
headroom `headroom` to the headroom `finalHeadroom`. Every call of `primitives` at the
declaration's name on arguments is one of `calls` (`covers`); each of them keeps the locals, and
every frame of `CountedArgumentsReady` values beside its arguments from the room of the counts for
`headroom` increments to the room for `finalHeadroom` increments (`keeps`), is a counted run of
`function` from `headroom` to `finalHeadroom` from `CountedArgumentsReady` arguments of the types
of the declaration's parameters whose result has the declaration's type (`callRun`), and, from a
heap below its next address, keeps every persistent value persistent (`callPersistent`).
-/
structure RunCallTarget (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives) :
    Type where
  /-- The called declaration. -/
  declaration : Decl .impure
  /-- The identifier the program defines the function under. -/
  identifier : Clight.Ident
  /-- The Clight function of the declaration. -/
  function : Clight.Function
  /-- The program defines the function under `identifier`. -/
  member : (identifier, .function (.internal function)) ∈ program.input.definitions
  /-- The definition names of the assembled program are distinct. -/
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup
  /-- The headroom of the counts before a call. -/
  headroom : Nat
  /-- The headroom of the counts after a call. -/
  finalHeadroom : Nat
  /-- The calls of the declaration. -/
  calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop
  /-- Every call of `primitives` at the declaration's name on arguments is one of `calls`. -/
  covers :
    ∀ {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.call declaration.name values state finalState result →
        values = [] ∨ calls declaration.name values state finalState result
  /-- The calls keep the locals and every frame of `CountedArgumentsReady` values, from the room
  of the counts for `headroom` increments to the room for `finalHeadroom` increments. -/
  keeps : Runtime.RunCallsKeep calls declaration.name headroom finalHeadroom
  /-- The calls on arguments of the parameter types are counted runs of `function` from
  `headroom` to `finalHeadroom`. -/
  callRun :
    ∀ {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
      calls declaration.name values state finalState result →
        ParametersTyped declaration.params.toList values →
        Runtime.CountedArgumentsReady values state →
          CountedClightCallRun program runtime projectionIds function
            (fun value => GeneratedValueType value declaration.type) headroom finalHeadroom
            values state finalState result
  /-- The calls from a heap below its next address keep every persistent value persistent. -/
  callPersistent :
    ∀ {values : List Runtime.Value} {state finalState : Runtime.State}
      {result value : Runtime.Value},
      calls declaration.name values state finalState result → state.HeapBelowNext →
        state.Persistent value → finalState.Persistent value

/-- The function table of a run call target: its function at the name of its declaration. -/
def RunCallTarget.functions {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (target : RunCallTarget program runtime projectionIds primitives) :
    Name → Option Clight.Function :=
  fun name => if name = target.declaration.name then some target.function else none

/-- The call table of a run call target: its single call target. -/
def RunCallTarget.module {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    (target : RunCallTarget program runtime projectionIds primitives) :
    BodyModule program target.functions :=
  .ofTargets
    [{ name := target.declaration.name, identifier := target.identifier,
       function := target.function, functionLookup := by simp [RunCallTarget.functions],
       member := target.member, definitionNamesNodup := target.definitionNamesNodup }]

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives}

/-- `profile.runLet declaration headroom owned borrowed`: the owned and borrowed locals after the
`let` of `declaration`, when it passes its check: a value that lowers to `lean_box(index)` at an
object type (`boxedScalarLet`) when the profile has the literal steps and the header certificate
of `lean_box`, whose result becomes owned; a projection of an object type of an owned or borrowed
local, which borrows the result; a constructor with a field of local arguments that are owned,
with room for the headroom in the count `1` of the object, which takes the place of its
arguments; or a scalar literal. The result is not an owned local before the `let`. -/
def BodyProfile.runLet
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (declaration : LetDecl .impure) (headroom : Nat) (owned borrowed : List FVarId) :
    Option (List FVarId × List FVarId) :=
  if profile.literal.isSome && profile.boxHeader.isSome && boxedScalarLet declaration &&
      OwnedLocals.fresh declaration.fvarId owned then
    some (declaration.fvarId :: owned, borrowed)
  else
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

/-- `profile.checkRun release decHeader callee statics onces runCalls strict finalHeadroom witness
headroom owned borrowed code`: the witness matches the body `code` of `callee` node by node, from
`headroom` with the owned locals `owned` and the borrowed ones `borrowed` to `finalHeadroom` at each
return: a `leaf` for a `return` (of an owned local when `strict`); a `value` for a `let` that passes
`BodyProfile.runLet`; an `rc` for a persistent `inc`, a persistent `dec` when the profile has the
decrement steps, a nonpersistent `inc` by at most `0x10000` and the headroom of an owned or borrowed
local when the profile has `counts`, or `dec x 1 c false none` of an owned local when the profile
has the decrement steps and `counts` and either `decHeader` has the header certificate of the
external decrement declarations (every check flag `c`, `lean_dec` included) or `release` has the
release facts and `c` is `false`, or `dec x 1 c false (some n)` (`lean_dec_ref_known`) of an owned
local with `n < 2 ^ 32` under the same profile when `decHeader` has that header certificate, after
which no local is borrowed; a `read` for a `let` of a ground
read of the table of statics `statics` that passes `BodyModule.checkGroundRead` and binds a name of
no owned or borrowed local, after which the locals are the same (the read value is persistent,
neither owned nor borrowed); a `once i` for a `let` of a once read that passes
`BodyModule.checkOnceRead` against the once target `i` of `onces` and binds a name of no owned or
borrowed local, after which the locals are the same; a `call i` for a `let` of an object type of an
ordinary call of the run call target `i` of `runCalls` that passes `BodyModule.checkCall` against
its call table, from the headroom of the target with no borrowed local, on owned locals that it
consumes, binding a name of no other owned local, which is owned after it, at the final headroom
of the target; and a `cases` that passes `checkCases`, whose arms pass on the same locals. -/
def BodyProfile.checkRun
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (callee : GeneratedCallee program runtime) (statics : List (Name × Clight.Ident))
    (onces : List (OnceTarget program))
    (runCalls : List (RunCallTarget program runtime projectionIds primitives))
    (strict : Bool) (finalHeadroom : Nat) :
    BodyWitness → Nat → List FVarId → List FVarId → Code .impure → Bool
  | .leaf, headroom, owned, _, code =>
      match code with
      | .return fvarId =>
          decide (finalHeadroom ≤ headroom) && (!strict || OwnedLocals.has fvarId owned)
      | _ => false
  | .value next, headroom, owned, borrowed, code =>
      match code with
      | .let declaration rest =>
          match profile.runLet declaration headroom owned borrowed with
          | some (owned', borrowed') =>
              BodyProfile.checkRun profile release decHeader callee statics onces runCalls strict
                  finalHeadroom next headroom owned' borrowed' rest
          | none => false
      | _ => false
  | .rc next, headroom, owned, borrowed, code =>
      match code with
      | .inc objectId count _ persistent rest =>
          if persistent then
            BodyProfile.checkRun profile release decHeader callee statics onces runCalls strict
                finalHeadroom next headroom owned borrowed rest
          else
            profile.counts.isSome && decide (count ≤ 0x10000) && decide (count ≤ headroom) &&
              OwnedLocals.has objectId (owned ++ borrowed) &&
              BodyProfile.checkRun profile release decHeader callee statics onces runCalls strict
                finalHeadroom next (headroom - count) (List.replicate count objectId ++ owned)
                borrowed rest
      | .dec objectId count check persistent objects rest =>
          if persistent then
            profile.decrement.isSome &&
              BodyProfile.checkRun profile release decHeader callee statics onces runCalls strict
                  finalHeadroom next headroom owned borrowed rest
          else
            match OwnedLocals.take objectId owned with
            | some others =>
                (decHeader.isSome || release.isSome && !check) && profile.decrement.isSome &&
                  profile.counts.isSome && decide (count = 1) &&
                  (objects.isNone || decHeader.isSome && decide (objects.getD 0 < 2 ^ 32)) &&
                  BodyProfile.checkRun profile release decHeader callee statics onces runCalls
                    strict
                      finalHeadroom next headroom others [] rest
            | none => false
      | _ => false
  | .read next, headroom, owned, borrowed, code =>
      match code with
      | .let declaration rest =>
          ({ statics } : BodyModule program fun _ => none).checkGroundRead callee declaration &&
            OwnedLocals.fresh declaration.fvarId owned &&
            OwnedLocals.fresh declaration.fvarId borrowed &&
            BodyProfile.checkRun profile release decHeader callee statics onces runCalls strict
                finalHeadroom next headroom owned borrowed rest
      | _ => false
  | .once index next, headroom, owned, borrowed, code =>
      match code with
      | .let declaration rest =>
          ({ onces } : BodyModule program fun _ => none).checkOnceRead callee index declaration &&
            OwnedLocals.fresh declaration.fvarId owned &&
            OwnedLocals.fresh declaration.fvarId borrowed &&
            BodyProfile.checkRun profile release decHeader callee statics onces runCalls strict
                finalHeadroom next headroom owned borrowed rest
      | _ => false
  | .call index next, headroom, owned, borrowed, code =>
      match code, runCalls[index]? with
      | .let declaration rest, some target =>
          match declaration.value with
          | .fap name arguments =>
              target.module.checkCall profile [target.declaration] callee 0 declaration rest &&
                (match Direct.requireFunction callee.directContext name with
                  | .ok info =>
                      match info.callMode with
                      | .ordinary => true
                      | _ => false
                  | .error _ => false) &&
                decide (headroom = target.headroom) && Direct.isObjectType declaration.type &&
                borrowed.isEmpty &&
                match OwnedLocals.ofArguments arguments.toList with
                | some argumentIds =>
                    match OwnedLocals.takeAll argumentIds owned with
                    | some others =>
                        OwnedLocals.fresh declaration.fvarId others &&
                          BodyProfile.checkRun profile release decHeader callee statics onces
                            runCalls strict finalHeadroom next target.finalHeadroom
                            (declaration.fvarId :: others) [] rest
                    | none => false
                | none => false
          | _ => false
      | _, _ => false
  | .cases arms, headroom, owned, borrowed, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          checkCases callee discriminant alternatives.toList &&
            BodyProfile.checkRunArms profile release decHeader callee statics onces runCalls strict
                finalHeadroom arms headroom owned borrowed alternatives.toList
      | _ => false
  | _, _, _, _, _ => false
  termination_by structural witness => witness

/-- `profile.checkRunArms release decHeader callee statics onces runCalls strict
    finalHeadroom arms headroom owned
borrowed alternatives`: one witness of `arms` for each alternative of `alternatives`, in order, and
each passes `BodyProfile.checkRun` on the same locals. -/
def BodyProfile.checkRunArms
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (callee : GeneratedCallee program runtime) (statics : List (Name × Clight.Ident))
    (onces : List (OnceTarget program))
    (runCalls : List (RunCallTarget program runtime projectionIds primitives))
    (strict : Bool) (finalHeadroom : Nat) :
    List BodyWitness → Nat → List FVarId → List FVarId → List (Alt .impure) → Bool
  | [], _, _, _, [] => true
  | arm :: arms, headroom, owned, borrowed, alternative :: alternatives =>
      BodyProfile.checkRun profile release decHeader callee statics onces runCalls strict
        finalHeadroom arm
          headroom owned
          borrowed alternative.getCode &&
        BodyProfile.checkRunArms profile release decHeader callee statics onces runCalls strict
            finalHeadroom arms
          headroom owned borrowed alternatives
  | _, _, _, _, _ => false
  termination_by structural arms => arms

end

end

/-- `globalsAbsent program function`: no identifier of a definition of `program` is a parameter
or an automatic variable of `function`, compared by `Positive.toNat`. -/
def globalsAbsent (program : CheckedProgram) (function : Clight.Function) : Bool :=
  program.input.definitions.all fun entry =>
    !((function.parameters ++ function.variables).any fun binding =>
      binding.1.toNat == entry.1.toNat)

/-- The identifiers of the definitions of a program that passes `globalsAbsent` are not locals of
the function. -/
theorem globalsAbsent_sound {program : CheckedProgram} {function : Clight.Function}
    (absent : globalsAbsent program function = true) :
    ∀ entry ∈ program.input.definitions,
      entry.1 ∉ (function.parameters ++ function.variables).map Prod.fst := by
  intro entry member found
  obtain ⟨binding, bindingMember, same⟩ := List.mem_map.mp found
  have checked := List.all_eq_true.mp absent entry member
  have hit :
      ((function.parameters ++ function.variables).any fun binding =>
        binding.1.toNat == entry.1.toNat) = true :=
    List.any_eq_true.mpr ⟨binding, bindingMember, by rw [same]; exact beq_self_eq_true _⟩
  rw [hit] at checked
  exact Bool.false_ne_true checked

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
object that the arguments reach (through the object fields of single-threaded constructors and
the fixed arguments of single-threaded closures) is allocated and is uncounted or a
single-threaded constructor whose count is at least the number of times the arguments, the
object fields of the constructors of the heap and the fixed arguments of the closures of the heap
name it (`State.heapRefs`); every object of the heap is single-threaded, below the allocation
frontier, and names only addresses below it. A closure of the heap that names a reached object
counts against that object's count, whether or not it is reached; on a heap without closures
this is the premise that counts constructor fields only. The target
model has no release rule for thread-shared counts or for objects other than constructors
(closures, arrays, strings, big numbers, thunks, references, tasks), and the premise excludes
them. `CountedClightCallReturn` adds the caller-side premises `AllocationStateRelation` and
`CountsReady headroom` of the memory.
-/
def ArgumentsCountedRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.ArgumentsReady arguments state →
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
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
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    {owned borrowed : List FVarId} {code : Code .impure}
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed code) :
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
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
  {onces : List (OnceTarget program)}
  {runCalls : List (RunCallTarget program runtime projectionIds primitives)} {strict : Bool}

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
        callee.declaration.type finalHeadroom pointers cells strict headroom owned' borrowed' next)
          :
    LocalsRunReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type finalHeadroom pointers cells strict headroom owned borrowed
        (.let declaration next) := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  unfold BodyProfile.runLet at ran
  split at ran
  · rename_i checked
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at checked
    obtain ⟨⟨⟨⟨⟨refinement⟩, _⟩, ⟨⟨⟨boxHeader⟩⟩, _⟩⟩, boxed⟩, fresh⟩ := checked
    obtain ⟨⟨index, valueShape, fit⟩, objectType⟩ := boxedScalarLet_sound boxed
    cases ran
    exact .boxedScalar directContext_eq boxHeader refinement valueShape fit objectType
      (OwnedLocals.ne_of_fresh fresh) nextReady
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
          callee.declaration.type finalHeadroom pointers cells strict headroom owned borrowed
            alternative.getCode) :
    LocalsRunReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type finalHeadroom pointers cells strict headroom owned borrowed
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

/-- What `BodyModule.checkGroundRead` checks of a `let` of a ground read, as propositions: the
premises of `CalleeBodyReadyWith.groundRead` and `LocalsRunReady.closedRead`. -/
theorem BodyModule.checkGroundRead_spec {functions : Name → Option Clight.Function}
    {module : BodyModule program functions} {declaration : LetDecl .impure}
    (checked : module.checkGroundRead callee declaration = true) :
    ∃ name info identifier, declaration.value = .fap name #[] ∧
      Direct.isObjectType declaration.type = true ∧
      (callee.directContext.currentFunction == name) = false ∧
      Direct.requireFunction callee.directContext name = .ok info ∧
      info.callMode = .ordinary ∧ info.referenceMode ≠ .closedTerm ∧
      info.signature.params = #[] ∧ Direct.isObjectType info.signature.type = true ∧
      LP64ClightContext.context.identifier info.cName = some identifier ∧
      identifier ∉
        (callee.lowered.function.parameters ++ callee.lowered.function.variables).map Prod.fst ∧
      (name, identifier) ∈ module.statics := by
  unfold BodyModule.checkGroundRead at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i info infoRequired
      split at checked
      · rename_i callMode
        split at checked
        · rename_i identifier identifierResolution
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
            Array.isEmpty_iff] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨empty, objectType⟩, notCurrent⟩, referenceMode⟩, parameters⟩,
            signatureObject⟩, notLocal⟩, member⟩ := checked
          subst empty
          rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
          exact ⟨name, info, identifier, valueShape, objectType, notCurrent, infoRequired, callMode,
            referenceMode, parameters, signatureObject, identifierResolution, notLocal, member⟩
        · cases checked
      · cases checked
    · cases checked
  · cases checked

mutual

/-- A `let` of a once read that passes `BodyModule.checkOnceRead` against the once target `index`
of `module`, with a name fresh among the owned and borrowed locals, followed by a run at the table
of once cells of `module`, is a run at that table (`LocalsRunReady.onceRead`). -/
theorem BodyModule.checkOnceRead_localsRunReady {functions : Name → Option Clight.Function}
    {module : BodyModule program functions} {index headroom : Nat}
    {owned borrowed : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkOnceRead callee index declaration = true)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
    (nextReady :
      LocalsRunReady certified program runtime projectionIds primitives callee.directContext
        returnType finalHeadroom pointers (module.onces.map OnceTarget.runEntry) strict headroom
          owned
        borrowed next) :
    LocalsRunReady certified program runtime projectionIds primitives callee.directContext
      returnType finalHeadroom pointers (module.onces.map OnceTarget.runEntry) strict headroom owned
      borrowed (.let declaration next) := by
  unfold BodyModule.checkOnceRead BodyModule.checkOnceReadAt at checked
  split at checked
  · rename_i target found
    split at checked
    · rename_i name arguments valueShape
      split at checked
      · rename_i info infoRequired
        split at checked
        · rename_i callMode
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
            Array.isEmpty_iff] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨same, empty⟩, typed⟩, notCurrent⟩, referenceMode⟩, parameters⟩,
            slotResolution⟩, cellResolution⟩, initResolution⟩, _⟩ := checked
          subst same empty
          rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
          have type := eq_of_isConstType typed
          have member :
              (target.name, declaration.type, target.ids.once, target.slot, target.cell,
                target.init) ∈ module.onces.map OnceTarget.runEntry := by
            rw [type]
            exact List.mem_map_of_mem (f := OnceTarget.runEntry) (List.mem_of_getElem? found)
          exact .onceRead member valueShape
            (by rw [type]; exact target.surfaceEmission) target.slotLowering
            (by rw [type]; exact target.readName) notCurrent infoRequired callMode referenceMode
            parameters target.onceResolution target.cellIdentifiers slotResolution cellResolution
            initResolution namesNodup target.onceMember target.separated target.stateOffset
            fresh freshBorrowed nextReady
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `BodyProfile.checkRun` is sound: a body of `callee` whose returns have the representation of
its result type and that passes the check against a witness from `headroom` with the owned locals
`owned` and the borrowed ones `borrowed` is a `LocalsRunReady` run on them to `finalHeadroom`. -/
theorem BodyProfile.checkRun_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ∀ (witness : BodyWitness) (headroom : Nat) (owned borrowed : List FVarId)
      (code : Code .impure),
      ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code →
      profile.checkRun release decHeader callee pointers onces runCalls strict finalHeadroom witness
          headroom owned borrowed code = true →
      LocalsRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
          headroom owned borrowed code
  | .leaf, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | «return» fvarId =>
          simp only [BodyProfile.checkRun, Bool.and_eq_true, decide_eq_true_eq] at checked
          exact .return fvarId returns.returned checked.1
            (fun strictly => OwnedLocals.mem_of_has (by simpa [strictly] using checked.2))
      | _ => simp [BodyProfile.checkRun] at checked
  | .value next, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyProfile.checkRun] at checked
          split at checked
          · rename_i owned' borrowed' ran
            exact BodyProfile.runLet_sound baseContext_eq ran
              (BodyProfile.checkRun_sound baseContext_eq namesNodup next headroom owned' borrowed'
                  rest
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
                (BodyProfile.checkRun_sound baseContext_eq namesNodup next headroom owned borrowed
                    rest
                  returns.increment_next checked)
          | false =>
              simp only [BodyProfile.checkRun, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at checked
              obtain ⟨⟨⟨⟨counts, small⟩, le⟩, source⟩, nextChecked⟩ := checked
              obtain ⟨⟨includes, ⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp counts
              have ready :=
                LocalsRunReady.inc (check := check) includes header small
                  (List.mem_append.mp (OwnedLocals.mem_of_has source))
                  (BodyProfile.checkRun_sound baseContext_eq namesNodup next (headroom - count) _
                      borrowed
                    rest returns.increment_next nextChecked)
              rwa [Nat.sub_add_cancel le] at ready
      | dec objectId count check persistent objects rest =>
          cases persistent with
          | true =>
              simp only [BodyProfile.checkRun, ↓reduceIte, Bool.and_eq_true] at checked
              obtain ⟨decrement, nextChecked⟩ := checked
              obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
              exact .persistentDec decrementRefinement
                (BodyProfile.checkRun_sound baseContext_eq namesNodup next headroom owned borrowed
                    rest
                  returns.decrement_next nextChecked)
          | false =>
              simp only [BodyProfile.checkRun, Bool.false_eq_true, ↓reduceIte] at checked
              split at checked
              · rename_i others taken
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                  Bool.not_eq_true', Option.isNone_iff_eq_none] at checked
                obtain ⟨⟨⟨⟨⟨route, decrement⟩, counts⟩, one⟩, objectsChecked⟩, nextChecked⟩ :=
                  checked
                subst one
                obtain ⟨⟨decrementRefinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
                obtain ⟨⟨includes, _⟩, _⟩ := Option.isSome_iff_exists.mp counts
                have nextReady :=
                  BodyProfile.checkRun_sound baseContext_eq namesNodup next headroom others [] rest
                    returns.decrement_next nextChecked
                cases objects with
                | some objects =>
                    obtain ⟨headerSome, fit⟩ := objectsChecked.resolve_left (Option.some_ne_none _)
                    obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp headerSome
                    exact .perm (OwnedLocals.perm_of_take taken)
                      (.decKnown decrementRefinement header includes fit nextReady)
                | none =>
                    rcases route with headerSome | ⟨releaseSome, unchecked⟩
                    · obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp headerSome
                      exact .perm (OwnedLocals.perm_of_take taken)
                        (.decCall decrementRefinement header includes nextReady)
                    subst unchecked
                    obtain ⟨⟨facts⟩, _⟩ := Option.isSome_iff_exists.mp releaseSome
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
                (BodyProfile.checkRunArms_sound baseContext_eq namesNodup arms headroom owned
                    borrowed
                  alternatives alternativesReady checked.2)
      | _ => simp [BodyProfile.checkRun] at checked
  | .hole, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .setters _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .call index next, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | «let» declaration rest =>
          cases found : runCalls[index]? with
          | none => simp [BodyProfile.checkRun, found] at checked
          | some target =>
            simp only [BodyProfile.checkRun, found] at checked
            split at checked
            · rename_i name arguments valueShape
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at checked
              obtain ⟨⟨⟨⟨⟨called, ordinaryMode⟩, headroom_eq⟩, objectType⟩, borrowedNil⟩, taking⟩ :=
                checked
              subst headroom_eq borrowedNil
              split at taking
              · rename_i argumentIds argumentsFound
                split at taking
                · rename_i others taken
                  simp only [Bool.and_eq_true] at taking
                  obtain ⟨fresh, nextChecked⟩ := taking
                  have nextReady :=
                    BodyProfile.checkRun_sound baseContext_eq namesNodup next target.finalHeadroom
                      (declaration.fvarId :: others) [] rest returns.letDecl_next nextChecked
                  refine BodyModule.checkCall_elim called
                    (fun call parametersChecked _ resultType => ?_)
                    (fun call _ _ _ _ => ?_)
                  · have lookup := call.functionLookup
                    simp only [RunCallTarget.functions] at lookup
                    split at lookup
                    · rename_i named
                      have function_eq : target.function = call.function := Option.some.inj lookup
                      have value := call.value_eq
                      rw [valueShape] at value
                      injection value with _ arguments_eq
                      refine .perm (OwnedLocals.perm_of_takeAll taken)
                        (LocalsRunReady.call (calls := target.calls)
                          (parameters := target.declaration.params.toList) call.value_eq
                          (by
                            rw [← arguments_eq]
                            exact OwnedLocals.eq_of_ofArguments argumentsFound)
                          objectType call.member call.definitionNamesNodup call.argumentTypes
                          call.resultEmission call.resultTranslation call.infoRequired call.callMode
                          call.referenceMode call.parametersPresent call.globalEmission
                          call.identifierResolution call.functionTypeTranslation
                          call.parameterCount call.parametersNonempty
                          (by rw [named]; exact target.covers) (by rw [named]; exact target.keeps)
                          ?_ (by rw [named]; exact target.callPersistent)
                          (OwnedLocals.ne_of_fresh fresh)
                          (BodyModule.checkCall_isTailCall_eq_false called) nextReady
                          (CallParameterTypes.of_checkModule parametersChecked _
                            (List.mem_singleton_self _) named.symm))
                      rw [named, ← function_eq]
                      intro _ _ _ _ run parametersTyped counted
                      exact (target.callRun run parametersTyped counted).mono
                        (fun typed => CallResultType.of_checkModule resultType _ fun _ =>
                          ⟨target.declaration, List.mem_singleton_self _, named.symm, typed⟩)
                        (Nat.le_refl _) (Nat.le_refl _)
                    · cases lookup
                  · exfalso
                    have value := call.value_eq
                    rw [valueShape] at value
                    injection value with name_eq
                    simp [name_eq, call.infoRequired, call.callMode] at ordinaryMode
                · cases taking
              · cases taking
            · cases checked
      | _ => simp [BodyProfile.checkRun] at checked
  | .pap _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .read next, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyProfile.checkRun, Bool.and_eq_true] at checked
          obtain ⟨⟨⟨ground, fresh⟩, freshBorrowed⟩, nextChecked⟩ := checked
          obtain ⟨_, _, _, valueShape, objectType, notCurrent, infoRequired, callMode,
            referenceMode, parameters, signatureObject, identifierResolution, _, member⟩ :=
            BodyModule.checkGroundRead_spec ground
          exact .closedRead member valueShape objectType notCurrent infoRequired callMode
            referenceMode parameters signatureObject identifierResolution
            (OwnedLocals.ne_of_fresh fresh) (OwnedLocals.ne_of_fresh freshBorrowed)
            (BodyProfile.checkRun_sound baseContext_eq namesNodup next headroom owned borrowed rest
              returns.letDecl_next nextChecked)
      | _ => simp [BodyProfile.checkRun] at checked
  | .once index next, headroom, owned, borrowed, code, returns, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyProfile.checkRun, Bool.and_eq_true] at checked
          obtain ⟨⟨⟨once, fresh⟩, freshBorrowed⟩, nextChecked⟩ := checked
          exact BodyModule.checkOnceRead_localsRunReady once namesNodup
            (OwnedLocals.ne_of_fresh fresh) (OwnedLocals.ne_of_fresh freshBorrowed)
            (BodyProfile.checkRun_sound baseContext_eq namesNodup next headroom owned borrowed rest
              returns.letDecl_next nextChecked)
      | _ => simp [BodyProfile.checkRun] at checked
  | .arrayCall _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .rowCall _ _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .isShared _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .objectSet _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  | .setTag _, _, _, _, _, _, checked => by simp [BodyProfile.checkRun] at checked
  termination_by structural witness => witness

/-- `BodyProfile.checkRunArms` is sound: alternatives whose returns have the representation of
the result type of `callee` and that pass the check against the witnesses `arms` are runs on the
same locals. -/
theorem BodyProfile.checkRunArms_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ∀ (arms : List BodyWitness) (headroom : Nat) (owned borrowed : List FVarId)
      (alternatives : List (Alt .impure)),
      (∀ alternative ∈ alternatives,
        ReturnTypeReadiness.AltReady callee.directContext callee.declaration.type alternative) →
      profile.checkRunArms release decHeader callee pointers onces runCalls strict finalHeadroom
        arms
          headroom owned borrowed alternatives = true →
      ∀ alternative ∈ alternatives,
        LocalsRunReady certified program runtime projectionIds primitives callee.directContext
          callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
          headroom owned borrowed
            alternative.getCode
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
        exact BodyProfile.checkRun_sound baseContext_eq namesNodup arm headroom owned borrowed
          alternative.getCode codeReady checked.1
      · exact BodyProfile.checkRunArms_sound baseContext_eq namesNodup arms headroom owned borrowed
          alternatives (fun other member => returns other (List.mem_cons_of_mem _ member))
          checked.2 alternative member
  termination_by structural arms => arms

end

/--
**A generated function whose body passes the run check on its parameters refines it from
`CountedArgumentsReady` arguments (claim level (1)).** When the body of `callee` passes
`BodyProfile.checkRun` at the run call targets `runCalls` against a witness from `headroom` with all
its parameters owned and no borrowed local, the parameters have distinct names, and no identifier of
a definition of the program is a local of the function (`globalsAbsent`), every terminating run of
the body entered with `CountedArgumentsReady` arguments of the parameter types is a
`CountedClightCallReturn` of the function from `headroom` to `finalHeadroom`: the run
(`BodyProfile.checkRun_sound`) simulated by `LocalsRunReady.countedClightCallReturnAt` at the empty
tables of statics and once cells, whose caller premise holds in every memory
(`StaticValues.placed_nil`). This holds for every body the check accepts; the arguments may share
the heap with other values, so it is the form a caller's call needs.
-/
theorem BodyProfile.checkRun_countedClightCallReturn
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {witness : BodyWitness} {headroom : Nat}
    (checked :
      profile.checkRun release decHeader callee [] [] runCalls strict finalHeadroom witness headroom
        (callee.declaration.params.toList.map Param.fvarId) [] callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (globals : globalsAbsent program callee.lowered.function = true)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (entry : CertiLean.Runtime.CountedArgumentsReady arguments state)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues relation counts valid related casted
  exact
    LocalsRunReady.countedClightCallReturnAt (staticValue := fun _ => .tagged 0) callee
      (BodyProfile.checkRun_sound (certified := certified) baseContext_eq
        (by rw [checkedProgramInput]; exact certified.definitionNamesNodup) witness headroom _ []
        callee.code callee.returnTypesReady checked)
      checkedProgramInput baseContext_eq (fun _ member => nomatch member)
      (fun _ member => nomatch member) (fun _ member => nomatch member)
      (fun _ member => nomatch member) (fun _ member => nomatch member)
      (globalsAbsent_sound globals) entry (fun _ member => nomatch member)
      (fun _ member => nomatch member) nodup typed bound execution reserved allocation memory
      argumentValues relation counts valid
      ⟨StaticValues.placed_nil _ _ _ _ _, fun _ member => nomatch member⟩ related casted

/--
**A generated function whose body passes the run check on its parameters refines it from
`ArgumentsReady` arguments (claim level (1)).** When the body of `callee` passes
`BodyProfile.checkRun` at the run call targets `runCalls` against a witness from `headroom` with all
its parameters owned and no borrowed local, the parameters have distinct names, and no identifier of
a definition of the program is a local of the function (`globalsAbsent`), the function has
`ArgumentsCountedRefines` from `headroom` to `finalHeadroom`: `ArgumentsReady` arguments are
`CountedArgumentsReady` (`ArgumentsReady.counted`), and
`BodyProfile.checkRun_countedClightCallReturn` applies. This holds for every body the check
accepts.
-/
theorem BodyProfile.checkRun_argumentsCountedRefines
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader)))}
    {witness : BodyWitness} {headroom : Nat}
    (checked :
      profile.checkRun release decHeader callee [] [] runCalls strict finalHeadroom witness headroom
        (callee.declaration.params.toList.map Param.fvarId) [] callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (globals : globalsAbsent program callee.lowered.function = true) :
    ArgumentsCountedRefines program runtime projectionIds primitives callee.lowered.function
      callee.declaration callee.code headroom finalHeadroom :=
  fun _ _ _ _ _ entry typed bound execution =>
    BodyProfile.checkRun_countedClightCallReturn checked checkedProgramInput baseContext_eq nodup
      globals entry.counted typed bound execution

end

end CertiLean.CompCert.V318.Concrete.Runtime
