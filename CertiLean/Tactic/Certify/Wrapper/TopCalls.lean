/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Wrapper

/-!
# Bodies that pass parameters to members with object `cases`

`Wrapper.topCallsCandidate?`: a candidate of the wrapper route whose body takes the place of the
body of `g` (`Wrapper.Candidate.top`), for a body that `Wrapper.topCandidate?` does not take
because it does not start with a field read, or because it passes a parameter to a member whose
object `cases` is on that parameter. The body is in the grammar of the scalar shaped witness
(`Shaped.fieldReadTree`): scalar and natural literals, calls of the members, calls of the functions
of `lean.h` with a header row, scalar field reads and `cases` on bytes, the destinations of such
calls and the parameters passed to the members. For each parameter that the body passes at the
parameter of the object `cases` of a member, the shape context of the body claims the layouts of
all the constructors of its inductive type (`Shaped.memberClaims`), which is what the shape
context of the member claims for that parameter. The body of `Std.Http.Status.isClientError`, which
binds `400` and calls `Std.Http.Status.toCode`, whose body is an object `cases` with a scalar field
read in one arm, then compares the result, is one.

`Wrapper.topJoinCallsCandidate?`: the same members for a body with join points, which the join
route takes with the calls of members (`Verdict.joinMembersRefines`,
`Closing.Input.CalleeEntryReady.joinMembersRefines_header`). The body of `Std.Http.Status.isError`,
which combines two tests of `Std.Http.Status.toCode` with `∨`, is one.

The candidate is only a choice of the route: the claim comes from the shaped route with field
reads at the module of the body and its members (`Shaped.certify?` with the member route of
`Wrapper.certify?`), whose checks the kernel evaluates; a body that they reject is not certified.
-/

public meta section

namespace CertiLean.Tactic.Certify.Wrapper

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.EmitC

/-- The shaped member (`Module.ShapedMember`) of a leaf at the position `k` of `evaluation` whose
route is the shaped route with an object `cases` on a parameter (`Shaped.Candidate.constructors`
not empty), for the claims of the parameters passed to it (`Shaped.memberClaims`); `none` for
another leaf. -/
def leafMember? (evaluation : Evaluation) : Nat × LeafRoute → MetaM (Option Module.ShapedMember)
  | (k, .shaped candidate) => do
      let some definition := evaluation.definitions[k]? | return none
      let some first := candidate.constructors.head? | return none
      let some (.ctorInfo info) := (← getEnv).find? first.name | return none
      return some
        { declaration := definition.declaration, parameter := candidate.discriminant,
          typeName := info.induct, constructors := candidate.constructors }
  | (_, .scalarPrefix) => pure none

/-- The candidate of the route for the definition `f` of the evaluation `compiled?` under
`Config.lp64` whose body takes the place of the body of `g` (`Candidate.top`) and passes
parameters to members (see the module documentation), or `none`; `none` when the body is a
candidate of the shaped route (`shaped?`); the route flags ask it when `topCandidate?` does not
take the body. As for `topCandidate?`: the body
reaches other definitions, each a member that reaches no other one and that `leafCandidates?`
takes, its increments and decrements are persistent, and the search of the module route leaves a
hole in a body of a member. The body is in the grammar of `Shaped.fieldReadTree` with the names of
the members, first without call targets, else with the functions of `lean.h` with a header row
that it calls (`Shaped.Candidate.headerCalls`), with a call of a member; the parameters it passes
to the members with object `cases` are claimed with all the constructors of their types
(`Shaped.memberClaims`, `Shaped.Candidate.others`), and the first of them, or else the first
parameter, is the discriminant, which the shape context claims nothing for itself
(`Shaped.Candidate.constructors` is empty). -/
def topCallsCandidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code code := definition.declaration.value | return none
  unless Module.persistentCounts code do return none
  let some (first :: rest@(_ :: _)) := Module.members? evaluation index | return none
  unless first == index do return none
  let some leaves ← leafCandidates? evaluation rest | return none
  let leafNames := rest.toArray.filterMap fun k =>
    evaluation.definitions[k]?.map (·.declaration.name)
  let members ← leaves.toList.filterMapM (leafMember? evaluation)
  let parameters := definition.declaration.params
  let others ← Shaped.memberClaims parameters members code []
  let objects := (others.map (·.1)).toArray
  let headerNames := ((← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map
    fun header => some header.row.function).toArray
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused, targetNames := #[],
      checkNodes := false }
  let plain ← Shaped.fieldReadTree context code (objectCases := false) (objects := objects)
    (memberNames := leafNames)
  let headerCalls ← if plain == some true || headerNames.isEmpty then pure false else
    pure ((← Shaped.fieldReadTree { context with targetNames := headerNames } code
      (objectCases := false) (objects := objects) (memberNames := leafNames)
      (externCalls := true)) == some true)
  unless plain == some true || headerCalls do return none
  -- The search of the module route last: it is the costly check.
  let some (targetNames, bodies) := Module.memberBodies? evaluation index | return none
  if ← Module.holeFree (targetNames.extract 1 targetNames.size) bodies then return none
  let some discriminant := (others.head?.map (·.1)) <|> (parameters[0]?.map (·.fvarId))
    | return none
  let shaped : Shaped.Candidate :=
    { discriminant, constructors := [], scalarReads := true, headerCalls, others }
  return some { callee := f, shaped, argument := discriminant, leaves, top := true }

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete.Runtime in
/-- The candidate of the join route with calls of members for the definition `f` of the evaluation
`compiled?` under `Config.lp64`, or `none`: a body with join points that calls members of its
module, which the join route takes at the shape context of its claims and the entry facts
`Closing.Input.CalleeEntryReady` (`RouteFlags.joinMembers?`, `Verdict.joinMembersRefines`), with
the members of the candidate certified as for `topCallsCandidate?` (`Candidate.top`); `none` when
the body is a candidate of the shaped route (`shaped?`). As for `topCallsCandidate?`, the body
reaches other definitions, each a member that `leafCandidates?` takes, its increments and
decrements are persistent, and the search of the module route leaves a hole in a body of a member.
Its parameters are those of the callee route, and every `let` of the body, in its join points too,
is one that the `let` check of `Closing.Input.CalleeEntryReady.joinMembersRefines_header` can
accept: a scalar or natural literal, a scalar or `usize` field read (`ScalarPrefix.readCheck`), an
object field at an object type, an unbox at a type of `ScalarUnbox.check`, or a call of a member or
of a function of `lean.h` with a header row (`Calls.untargetedCallees` gives only members); it has
no object `cases` on a parameter of its own (`JoinShaped.candidate?`), which the join route takes
at those claims. Its claims (`Candidate.joinClaims`) are those of the parameters it passes to the
members with object `cases`, through its join points (`Shaped.memberClaims` with `joins`); there
is at least one. -/
def topJoinCallsCandidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code code := definition.declaration.value | return none
  let parameters := definition.declaration.params
  unless !CodeJoinFree.check code && (calleeParameterRejection parameters.toList).isNone &&
      Module.persistentCounts code do
    return none
  -- A body with an object `cases` on a parameter of its own takes the join route.
  if (← JoinShaped.candidate? compiled? f).isSome then return none
  let some (first :: rest@(_ :: _)) := Module.members? evaluation index | return none
  unless first == index do return none
  let some leaves ← leafCandidates? evaluation rest | return none
  let leafNames := rest.filterMap fun k => evaluation.definitions[k]?.map (·.declaration.name)
  unless letsAll (fun declaration =>
      JoinBodyReady.scalarLiteralValue declaration.value ||
        JoinBodyReady.naturalValue declaration || ScalarPrefix.readCheck declaration ||
        match declaration.value with
        | .fap name _ => name != f
        | .oproj .. => Direct.isObjectType declaration.type
        | .unbox _ => ScalarUnbox.check declaration.type
        | _ => false) code do
    return none
  let headers ← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)
  unless (Calls.untargetedCallees headers code).all leafNames.contains do return none
  let members ← leaves.toList.filterMapM (leafMember? evaluation)
  let claims ← Shaped.memberClaims parameters members code [] (joins := true)
  let some (discriminant, _, constructors) := claims.head? | return none
  -- The search of the module route last: it is the costly check.
  let some (targetNames, bodies) := Module.memberBodies? evaluation index | return none
  if ← Module.holeFree (targetNames.extract 1 targetNames.size) bodies then return none
  return some
    { callee := f, shaped := { discriminant, constructors }, argument := discriminant, leaves,
      top := true, joinClaims := claims }

end CertiLean.Tactic.Certify.Wrapper
