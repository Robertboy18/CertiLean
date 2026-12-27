/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.WrapperChain
public import CertiLean.EndToEnd.Closing.Counted.WrapperChecked
public import CertiLean.EndToEnd.Closing.Join.Members
public import CertiLean.EndToEnd.Closing.Joined.Calls
public import CertiLean.EndToEnd.Closing.Scalar.Member
public import CertiLean.EndToEnd.Closing.Scalar.PrefixMembers
public import CertiLean.Tactic.Certify.Calls
public import CertiLean.Tactic.Certify.Join.ContractWrapper
public import CertiLean.Tactic.Certify.Join.Fields
public import CertiLean.Tactic.Certify.Join.ShapedCalls
public import CertiLean.Tactic.Certify.Scalar.Prefix
public import CertiLean.Tactic.Certify.Shaped
public import CertiLean.Tactic.Certify.Shaped.Table
public import CertiLean.Tactic.Certify.Statics
public import CertiLean.Tactic.Certify.Wrapper.Member

/-!
# The wrapper route of `certilean`

A body `let y := g arguments; return x` of the callee route is a candidate of the wrapper route
(`candidate?`) when `g` is the only other definition of the evaluation that it reaches
(`Module.members?`; or `g` and the members it calls, below), the body of `g` is a candidate of the shaped route (`Shaped.candidate?`)
without call targets, or with the functions of `lean.h` with a header row as call targets
(`Shaped.Candidate.headerCalls`) and only persistent increments and decrements
(`Module.persistentCounts`), whose route has no claim context (`Shaped.Candidate.field`), and the
argument at the parameter of `g` that its object `cases` is on is a parameter of the body. The
wrapper `f` calls `g` and then returns a local value `x`, which need not be the result `y` of the
call. The body of `T.ctorIdx`, for an inductive type `T` with a
parameter, which calls `T.ctorIdx._redArg` and returns its result, is one. The body may bind
literals and constructors without fields before the call (`afterLiterals`), as `lastOr xs 0` and
`Zipper.prependMap t .done` do, when the route of `g` is the
counted one and the body of `g` has none of the forms that the shape checker rejects at every
witness (`codeShapeOk` at the signature `unclaimed`). `certify?` adds, for `g`:

* `f.certified.callee.g.input`, evaluated with the inline-closure header, and
  `f.certified.callee.g.ready`, its readiness for the line route (`Module.addMembers`);
* `f.certified.callee.g.links`, when the body of `g` calls functions of `lean.h`: those functions
  (`Calls.lineHeaders`) with their Clight functions, the call targets of the shaped route of `g`;
* `f.certified.callee.g.function`, `f.certified.callee.g.declaration` and `f.certified.callee.g.code`,
  and the theorems of the shaped route of `g` under `f.certified.callee.g` (`Shaped.certify?`), the
  last `f.certified.callee.g.refines`: `ShapedCallRefines` of the Clight function of `g`, or
  `CountedShapedCallRefines` when the route of `g` is the counted one
  (`Shaped.Candidate.counted`: its body has a nonpersistent increment), among them the body of `g`
  that calls `g` in tail position (`Shaped.tailCandidate?`), whose claim comes from
  `Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails` at the tree shape of its
  parameter, with `f.certified.callee.g.module_checked`, the shape checker on its declaration; such
  a body may call functions of `lean.h` with a header row, as a sum of `UInt64` words calls
  `lean_uint64_add`, at any increments and decrements, and its claim then comes from the `_linked`
  form of that theorem, at the links of the C file and the call table of those functions;

and, for `f`:

* `f.certified.inline_closure`: the input is evaluated with the inline-closure header;
* `f.certified.body_ready`: the body of `f` is certified over its generated callee at the program
  and the runtime interface of that header (`CalleeBodyReady`) in the module `[g]`, by one kernel
  evaluation of `BodyModule.validate` under the profile `BodyProfile.header`
  (`Module.memberBodyReady`);
* `f.certified.shapes`: the shape context that claims, for the parameter of `f` that `f` passes at
  the parameter of the `cases` of `g`, the shape that `f.certified.callee.g.shapes` claims for that
  parameter, and nothing for the other locals;
* `f.certified.refines`: `ShapedModuleCallRefines` of the Clight function of `f` over the
  declaration of `g` (`Closing.Input.wrapperCallRefines`), or, when the claim of `g` is
  `CountedShapedCallRefines`, `CountedShapedModuleCallRefines`
  (`CountedShapedCallRefines.wrapper_of_readyCallee` at the function map of the module, with
  `Closing.moduleFunctions_eq_none_of_prims_call`); the form of the body and `argumentsFit` are
  checked by the kernel, by `rfl`;
* with a callee with no field claims, `f.certified.types`, `f.certified.types_constructors_<i>`,
  `f.certified.types_covers` and `f.certified.typed` (`candidateTyped?`, `Shaped.typedClaim?`): the
  type context gives each parameter of `f` with a shape the layouts of all the constructors of the
  inductive type of the parameter of `g` it is passed at (that of the object `cases` of `g`, or of
  a claim of the join route), and `f.certified.typed` is `TypedModuleCallRefines`
  (`ShapedModuleCallRefines.typed`), or on the counted route `CountedTypedModuleCallRefines`
  (`CountedShapedModuleCallRefines.typed`, with the premise `CountsReady 0` of the counted claim),
  from arguments of the parameter types with no shape premise;
* for a body with literals before the call, `f.certified.callee_checked` and
  `f.certified.shapes_checked`: the shape checker accepts the declaration of `g` (`checkModule`) and
  the body of `f` at `f.certified.shapes` (`codeShapeOk`), at the signature that claims the shape
  context of `g` at every name and no result shape, each by one kernel evaluation to `true`; and
  `f.certified.refines`, `CountedShapedModuleCallRefines`
  (`CountedShapedCallRefines.checkedWrapper_of_readyCallee`).

When the body returns the result of the call (`let y := g arguments; return y`), the body of `g`
may also be a candidate of the shaped route with field reads (`Shaped.Candidate.scalarReads`),
whose claim `f.certified.callee.g.refines` is `ScalarShapedCallRefines` at `[g]`. `certify?` then
adds, for `f` (`scalarTail`):

* `f.certified.shapes` and `f.certified.claims`: the shape context and the claim context that claim,
  for each variable argument of the call, what the shape and claim contexts of `g` claim for the
  parameter it is passed at (the first such parameter for an argument passed twice), and nothing
  for the other locals;
* `f.certified.tail_checked`: `BodyModule.checkMemberTail` is `true`, by one kernel evaluation, for
  the call table of `g` over `Closing.moduleFunctions [g]`: the call is an ordinary call of `g`
  whose arguments fit the parameter shapes of `g` (`callArgumentsFit`) and carry its parameter
  claims (`argumentsClaimed`), and the body returns its result;
* `f.certified.refines`: `ScalarShapedCallRefines` of the Clight function of `f` at `[g]`
  (`Closing.Input.scalarMemberTailCallRefines_of_memberClaims`).

The body of `g` may then also call the other members `h` of the module, when each reaches no other
definition and its body is a candidate of the shaped route with field reads (`leafCandidates?`),
whose call targets are the functions of `lean.h` with a header row that it calls, and the body of
`g` is a candidate with field reads that calls them (`Shaped.candidate?` with `memberNames`).
`certify?` then adds, for each such `h`, under `f.certified.callee.h`: its input, readiness,
function, declaration and body; `f.certified.callee.h.links` when it calls functions of `lean.h`;
the theorems of the shaped route with field reads at the module of the members `g` and `h`
(`Shaped.MemberRoute` without calls of members), the last
`f.certified.callee.h.refines`; and `f.certified.callee.h.member_refines`, its `MemberCallRefines
ScalarHeapReady` (`memberClaim`, `Closing.Input.scalarMemberCallRefines`). The shaped route of `g`
is at that module, with the calls of members of the callees `h` (`Closing.Input.memberCallsOf`),
whose witness has a `memberLet` or `memberTail` node at each call; `scalarTail` is at the module of
all the members, with the signature of their shape and claim contexts (`memberSignature`).

A member `h` whose body the shaped route does not take may instead have a spine that starts with
join points and reads of scalar or usize fields (`ScalarPrefix.prefixRead`,
`LeafRoute.scalarPrefix`). Its readiness is then the entry facts of the join route
(`Closing.Input.CalleeEntryReady`), and `f.certified.callee.h.member_refines` is its
`MemberCallRefines ScalarHeapReady` at the empty shape and claim contexts (`prefixMemberClaim`,
`Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees`), whose `let`s are calls
of the functions of `lean.h` it calls and of the members of the prefix route that it reaches
(`JoinCallStep.check`), from their claims. Such a member may reach only members of the prefix route,
and no two members may reach each other; `certify?` adds the claims of the members in callee-first
order (`calleeFirst?`). `scalarTail` takes the claim as a member claim to `True`
(`MemberCallRefines.weaken`).

A body that is not a wrapper may itself take the place of the body of `g` (`topCandidate?`,
`Candidate.top`): when it calls members `h` as above and is a candidate of the shaped route with
field reads that calls them, `certify?` adds the constants and theorems of each `h` under
`f.certified.callee.h` as above, and the theorems of the shaped route of `f` at the module of `f` and
the members `h` under `f.certified`, with the calls of members of the callees `h`; the last is
`f.certified.refines`, `ScalarShapedCallRefines` at that module. The body of `IO.FileRight.flags`,
with three calls of `IO.AccessRight.flags` (join points, field reads and literals), is one.

The callee `g` may itself be a wrapper of the counted route (`wrappedCandidate?`,
`Candidate.wrapped`): the module of `f` is `f`, `g` and one more definition `h`, that of `g` is `g`
and `h`, the body of `g` is a candidate of the counted route above without other members (literals
before its call of `h` allowed), no body of the module but that of `f` calls `g`, and no parameter
of `g` is void. The body of `Tree.iter`, which calls `Tree.iter._redArg`, which binds `Path.done`
and calls the counted `Path.prependMap._redArg`, is one. `certifyWrapped?` then adds the constants
and theorems of the route above for `g` under `f.certified.callee.g` (with those of `h` under
`f.certified.callee.g.certified.callee.h`), the last `CountedShapedModuleCallRefines` of the Clight
function of `g` over the declaration of `h`, and, for `f`, `f.certified.inline_closure`,
`f.certified.body_ready` in the module of `g` and `h`, `f.certified.shapes` and `f.certified.refines`:
`CountedShapedModuleCallRefines` over the declarations of `g` and `h`
(`CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons` on the claim of `g`, moved to that
module by `CountedShapedModuleCallRefines.cons_of_letsAll`).

The body of `g` may instead declare join points and take the join route with object `cases` on
parameters and call `let`s (`joinCandidate?`, `Candidate.joinClaims`): the body of `f` is
`let y := g arguments; return x`, its module is `f` and `g`, the body of `g` is a candidate of that
route (`JoinShaped.candidate?`) whose calls are of the functions of `lean.h` with a header row
(`Calls.untargetedCallees`), whose other `let`s are literals, object fields or unboxes at `UInt8`,
`UInt16` or `UInt32` and whose increments and decrements are persistent
(`Module.persistentCounts`), and `f` passes a parameter of its own at each parameter of `g` that
the claims of that route are on. The body of `Random.sample01` with an unused parameter, a call of
its callee `_redArg`, whose join point subtracts with `UInt64.sub` after an object `cases` on an
`Option` parameter, is one. The body of `g` may also read object fields of its parameters at the
fields shapes of `JoinFields.candidate?` (`Candidate.joinFields`) and read scalar or `usize` fields
(`ScalarPrefix.readCheck`); the body of `canAcceptData` of the HTTP/1.1 writer at any direction, a
call of its callee `_redArg`, which dispatches on the state field of the writer and reads its flag
`userClosedBody`, is one. `certify?` then adds, under `f.certified.callee.g`, the input, its entry
facts `f.certified.callee.g.ready` (`Closing.Input.CalleeEntryReady`), the links, the function,
declaration and body, `f.certified.callee.g.inline_closure`, the shape context
`f.certified.callee.g.shapes` of the claims (`JoinFields.shapesE`) and `f.certified.callee.g.refines`,
its `ShapedCallRefines` (`joinClaim`, `Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked`
at the call table of the header targets), or, when it reads scalar or `usize` fields, its
`ScalarShapedCallRefines` (`Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header`), with
the theorems of `scalarTail` for `f`; otherwise, for `f`, the theorems of the first route above,
with `f.certified.shapes` claiming, for each variable argument of the call, the shape that
`f.certified.callee.g.shapes` claims for the parameter it is passed at (`argumentContext`), and
`f.certified.refines` by `Closing.Input.wrapperCallRefines`.

A body of `g` of the join route with a join point may also call comparisons of the contract
registry or the Nat arithmetic of `lean.h` outside the header rows (`Candidate.contract`), as the
body of `instBEqSearchStep.beq._redArg` of string patterns does with `Nat.decEq`: `certify?` then
takes the claim of `g` on the contract route of the join route and that of `f` at the runtime of the
contracts, `HeaderContractShapedModuleCallRefines` or `HeaderNatArithShapedModuleCallRefines`
over `[g]` (`JoinShaped.wrapperClaim?`, `Closing.Input.CalleeEntryReady.joinHeaderCallerRefines`),
with `f.certified.shapes` as above.

A body of `g` without join points of the counted self tail route of the contract scope
(`ContractShaped.candidate?`, `Candidate.tailContract`), an object `cases` on a parameter whose
arms call comparisons of the contract registry and `g` itself, as the body of
`Lean.RArray.getImpl._redArg` does with `Nat.decLt`, is a callee too: `certify?` then takes the
claim `HeaderContractShapedCallRefines` of `g` on that route and that of `f` at the runtime of the
contracts, `HeaderContractShapedModuleCallRefines` over `[g]` (`JoinShaped.wrapperClaim?` with
`JoinShaped.tailClaim`), with `f.certified.shapes` as above.

The closing theorems hold for every body and callee of these forms; the route instantiates them at
the body at hand. The claim is by compiler IR → C refinement, with the premises `Shaped.premises` at the entry, those
of `Shaped.countedPremises` when it is counted, or those of `Shaped.scalarPremises` when the callee
has field reads. The route states no total. `certify?` returns
`none`, with the environment restored, when it does not take the body.
-/

public meta section

namespace CertiLean.Tactic.Certify.Wrapper

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ClaimContext ObjectShape ShapeContext)

/-- The route of a member `h` that the body of `g` reaches on the wrapper route
(`leafCandidates?`): the shaped route with field reads, with its candidate, or the route of a body
whose spine starts with join points and field reads (`ScalarPrefix.prefixRead`), whose member claim
is `Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees` over the members of
that route that it reaches. -/
inductive LeafRoute where
  | shaped (candidate : Shaped.Candidate)
  | scalarPrefix

/-- A candidate of the wrapper route: the callee `g` of the body, the candidate of the shaped
route in the body of `g`, and the parameter of the body passed at the parameter of its `cases`. -/
structure Candidate where
  /-- The name of `g`. -/
  callee : Name
  /-- The candidate of the shaped route in the body of `g`. -/
  shaped : Shaped.Candidate
  /-- The parameter of the body passed at the parameter of the `cases` of `g`. -/
  argument : FVarId
  /-- The other members of the module, which the body of `g` calls (`Module.members?` after `g`):
  each at its position in the evaluation, with its route (`leafCandidates?`); empty when the body
  reaches `g` alone. -/
  leaves : Array (Nat × LeafRoute) := #[]
  /-- Whether the body is the body of `g` itself (`topCandidate?`): `g` is the declaration of the
  body, and the route certifies it with the members it calls, without a wrapper. -/
  top : Bool := false
  /-- The number of `let`s of literals and constructors without fields before the call of `g` in
  the body (`afterLiterals`). -/
  literals : Nat := 0
  /-- Whether `g` is itself a wrapper of the counted route (`wrappedCandidate?`): the body of `g`
  calls the other member `h` of the module, `shaped` is the candidate of the shaped route in the
  body of `h`, and `argument` is the parameter of the body passed at the parameter of `g` that `g`
  passes at the parameter of the `cases` of `h`. -/
  wrapped : Bool := false
  /-- Whether, with `wrapped`, the body of `g` is an object `cases` over its member `h` with self
  tail calls (`memberCandidate?`) instead of a wrapper of `h`: `shaped` is the candidate of the
  shaped route in the body of `h`, and `argument` is the parameter of the body passed at the
  parameter of `g` that the object `cases` of `g` reads. -/
  memberRoute : Bool := false
  /-- The claims of the join route with object `cases` on parameters and call `let`s in the body of
  `g` (`joinCandidate?`, `JoinShaped.candidate?`): each object parameter of `g` that an object
  `cases` of its body is on, through its join points, with its inductive type and all the
  constructors of that type; `shaped` then has the first of them as its discriminant and
  constructors, and `argument` is the parameter of the body passed there. `[]` for a callee of the
  shaped route. -/
  joinClaims : List (FVarId × Name × List CtorInfo) := []
  /-- The field claims of the join route in the body of `g` (`joinCandidate?`,
  `JoinFields.candidate?`), outside the parameters of `joinClaims`: the fields shape of each object
  parameter of `g` whose fields object `cases` of its body are on, and the constructor shape of
  each read of them; with no `joinClaims`, `shaped` has the first such parameter as its
  discriminant and no constructors, and `argument` is the parameter of the body passed there. `[]`
  for a callee of the shaped route. -/
  joinFields : List (FVarId × ObjectShape) := []
  /-- Whether the body of `g` of the join route has a join point and calls functions outside the
  header rows, each a comparison of the contract registry (`ContractShaped.comparisonNames`) or a
  Nat arithmetic operation of `lean.h` (`Calls.natArithNames`) (`joinCandidate?`): the route then
  takes the contract route of the join route for `g` (`JoinShaped.wrapperClaim?`). -/
  contract : Bool := false
  /-- Whether the body of `g` is one of the counted self tail route of the contract scope
  (`tailContractCandidate?`): `shaped` is its candidate of `ContractShaped.candidate?` with
  `Shaped.Candidate.counted` unset, `argument` the parameter of the body passed at the first
  parameter of `g` with a shape there, and the route takes the claim of `g` on that route
  (`JoinShaped.wrapperClaim?` with `JoinShaped.tailClaim`). -/
  tailContract : Bool := false

/-- Whether the callee `g` of the candidate takes the join route: it has claims of that route
(`Candidate.joinClaims`) or field claims (`Candidate.joinFields`). -/
def Candidate.join (candidate : Candidate) : Bool :=
  !candidate.joinClaims.isEmpty || !candidate.joinFields.isEmpty

/-- The closing theorem of the counted route for the candidate `candidate`: with the shape checker
when the body binds literals before the call, and over the module of `g` and `h` when `g` is itself
a wrapper (`Candidate.wrapped`). -/
def Candidate.countedClosing (candidate : Candidate) : String :=
  if candidate.wrapped then
    "CompCert.V318.Concrete.Runtime.CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons"
  else "CompCert.V318.Concrete.Runtime.CountedShapedCallRefines." ++
    if candidate.literals == 0 then "wrapper_of_readyCallee" else "checkedWrapper_of_readyCallee"

/-- The positions `positions` of the evaluation `evaluation` in an order in which each comes after
the positions of `positions` that it reaches (`Module.members?`), or `none` when two of them reach
each other. -/
def calleeFirst? (evaluation : Evaluation) (positions : List Nat) : Option (List Nat) := Id.run do
  let mut pending := positions.map fun k =>
    (k, (((Module.members? evaluation k).map List.tail).getD []).filter positions.contains)
  let mut done : List Nat := []
  for _ in positions do
    let (ready, rest) := pending.partition fun (_, reached) => reached.all done.contains
    done := done ++ ready.map (·.1)
    pending := rest
  return if pending.isEmpty then some done else none

/-- The members at the positions `positions` of the evaluation `evaluation`, each with its route, in
order: each a definition that reaches only definitions at `positions` (`Module.members?`), no two
of which reach each other (`calleeFirst?`), whose body is a candidate of the shaped route with field
reads without a claim context (`Shaped.Candidate.scalarReads`) that reaches no other definition,
whose call targets are the functions of `lean.h` with a header row that it calls
(`Calls.lineHeaders`), or else a body whose spine starts with join points and field reads
(`ScalarPrefix.prefixRead`) that reaches only bodies of that route; `none` when one is neither. -/
def leafCandidates? (evaluation : Evaluation) (positions : List Nat) :
    MetaM (Option (Array (Nat × LeafRoute))) := do
  if (calleeFirst? evaluation positions).isNone then return none
  let mut leaves := #[]
  for k in positions do
    let reached := ((Module.members? evaluation k).map List.tail).getD []
    unless reached.all positions.contains do return none
    let some leaf := evaluation.definitions[k]? | return none
    let .code leafCode := leaf.declaration.value | return none
    let headerNames := ((← Calls.lineHeaders evaluation k (mkConst ``Unit.unit)).map
      fun header => some header.row.function).toArray
    -- A body that calls members takes the prefix route.
    let some leafCandidate ← if reached.isEmpty then
        Shaped.candidate? leaf.declaration.params leafCode #[] headerNames (scalarReads := true)
      else pure none
      | if ScalarPrefix.prefixRead leafCode then
          leaves := leaves.push (k, .scalarPrefix)
          continue
        else return none
    unless leafCandidate.scalarReads && !leafCandidate.field do return none
    -- With calls of `lean.h`, the validator certifies only persistent increments and decrements
    -- (`Module.persistentCounts`).
    if leafCandidate.headerCalls && !Module.persistentCounts leafCode then return none
    leaves := leaves.push (k, .shaped leafCandidate)
  -- The claims of the prefix route are at the empty shape and claim contexts, so a body of that
  -- route calls only bodies of that route.
  let prefixes := leaves.filterMap fun
    | (k, .scalarPrefix) => some k
    | _ => none
  for k in prefixes do
    let reached := ((Module.members? evaluation k).map List.tail).getD []
    unless reached.all prefixes.contains do return none
  return some leaves

/-- The number of `let`s of literals and of constructors without fields at the head of a body,
and the body after them. A constructor without fields (no argument and `CtorInfo.isScalar`), such
as `List.nil` or `Option.none`, evaluates to the boxed tag of the constructor and leaves the state
unchanged (`Runtime.ConstructorAllocation`): like a literal, it allocates nothing. -/
def afterLiterals : Code .impure → Nat × Code .impure
  | .let declaration next =>
    match declaration.value with
    | .lit _ => let (count, rest) := afterLiterals next; (count + 1, rest)
    | .ctor info arguments _ =>
      if arguments.isEmpty && info.isScalar then
        let (count, rest) := afterLiterals next; (count + 1, rest)
      else (0, .let declaration next)
    | _ => (0, .let declaration next)
  | code => (0, code)

/-- The shape signature that claims no shape at any name. -/
def unclaimed : Simulation.Concrete.Heap.ShapeSignature :=
  { locals := fun _ _ => none, result := fun _ => none }

/-- The candidate of the wrapper route in the definition `f` of the evaluation `compiled?` under
`Config.lp64` (see the module documentation) whose callee `g` is not a wrapper, or `none`; `none`
when the body is a candidate of the shaped route (`shaped?`). -/
def directCandidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code code := definition.declaration.value | return none
  -- The literals bound before the call (`afterLiterals`).
  let (literals, afterCode) := afterLiterals code
  let .let declaration (.return result) := afterCode | return none
  let .fap callee arguments := declaration.value | return none
  let some j := evaluation.definitions.findIdx? (·.declaration.name == callee) | return none
  let some (first :: second :: rest) := Module.members? evaluation index | return none
  unless first == index && second == j do return none
  let some member := evaluation.definitions[j]? | return none
  let .code memberCode := member.declaration.value | return none
  -- The other members, which the body of `g` calls (`leafCandidates?`): then the body of `f`
  -- returns the result of its call, and the body of `g` is a candidate with field reads that
  -- calls them (`Shaped.candidate?` with `memberNames`) and may call functions of `lean.h`.
  let some leaves ← leafCandidates? evaluation rest | return none
  if !leaves.isEmpty && result != declaration.fvarId then return none
  let leafNames := rest.toArray.filterMap fun k =>
    evaluation.definitions[k]?.map (·.declaration.name)
  -- The functions of `lean.h` with a header row that the body of `g` calls are the call targets
  -- of the search (`Calls.lineHeaders`, `Shaped.Candidate.headerCalls`), also between its calls
  -- of the members (`Shaped.candidate?` with `memberNames`).
  let headerNames := ((← Calls.lineHeaders evaluation j (mkConst ``Unit.unit)).map
    fun header => some header.row.function).toArray
  -- A body that returns the result of its call may call a body with field reads
  -- (`Shaped.Candidate.scalarReads`): the route of `scalarTail`.
  let plain ← if leaves.isEmpty then
      Shaped.candidate? member.declaration.params memberCode #[] headerNames
    else pure none
  let reads ← if plain.isNone && literals == 0 && result == declaration.fvarId then
      Shaped.candidate? member.declaration.params memberCode #[] headerNames (scalarReads := true)
        (memberNames := leafNames)
    else pure none
  -- A body of `g` that calls `g` in tail position, in a module of `f` and `g` only: the candidate
  -- with self tail calls (`Shaped.tailCandidate?`), counted; else one that calls functions of
  -- `lean.h`, with those functions as call targets (`Shaped.Candidate.headerCalls`), at any
  -- increments and decrements.
  let shaped? := plain <|> reads.filter (·.scalarReads)
  let tail? : MetaM (Option Shaped.Candidate) := do
    if let some tail ← Shaped.tailCandidate? member.declaration then return some tail
    return (← Shaped.tailCandidate? member.declaration (counts := false)
      (headerNames := headerNames)).filter (·.headerCalls)
  let some shaped ← if shaped?.isSome || !leaves.isEmpty then pure shaped? else tail?
    | return none
  -- A callee with the shape `ObjectShape.treeAt` (`Shaped.Candidate.treeEntries`) is not taken.
  if shaped.field || !shaped.treeEntries.isEmpty then return none
  -- Literals before the call, in a module of `f` and `g` only: the counted route of `g`, whose body
  -- has none of the forms that the shape checker rejects at every witness (`codeShapeOk` with no
  -- claims).
  if literals > 0 && !(leaves.isEmpty && shaped.counted &&
      Simulation.Concrete.Heap.codeShapeOk [member.declaration] unclaimed (fun _ => none) none
        memberCode) then
    return none
  -- A callee with calls of `lean.h` and no self tail call takes the shaped validator, which
  -- certifies only persistent increments and decrements (`Module.persistentCounts`); one with self
  -- tail calls takes the counted validator with self tail calls (`Shaped.certify?`).
  if shaped.headerCalls && shaped.tailCode?.isNone && !Module.persistentCounts memberCode then
    return none
  let some position := member.declaration.params.findIdx? (·.fvarId == shaped.discriminant)
    | return none
  let some (.fvar argument) := arguments[position]? | return none
  unless definition.declaration.params.any (·.fvarId == argument) do return none
  return some { callee, shaped, argument, leaves, literals }

/-- The candidate of the wrapper route in the definition `f` of the evaluation `compiled?` under
`Config.lp64` whose callee `g` is itself a wrapper (`Candidate.wrapped`), or `none`; `none` when the
body is a candidate of the shaped route (`shaped?`). The body of `f` is `let y := g arguments;
return x`; the module of `f` is `f`, `g` and one more definition `h` (`Module.members?`), that of
`g` is `g` and `h`; `g` is a candidate of the counted route of the wrapper route without other
members (`directCandidate?`), and `f` passes a parameter of its own at the parameter of `g` that
`g` passes at the parameter of the object `cases` of `h`, or else the body of `g` is an object
`cases` over `h` with self tail calls (`memberCandidate?`, `Candidate.memberRoute`), and `f`
passes a parameter of its own at the parameter of that `cases`; no body of the module but that of `f`
calls `g`, and no parameter of `g` is void. -/
def wrappedCandidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code (.let declaration (.return _)) := definition.declaration.value | return none
  let .fap callee arguments := declaration.value | return none
  let some j := evaluation.definitions.findIdx? (·.declaration.name == callee) | return none
  let some [first, second, k] := Module.members? evaluation index | return none
  unless first == index && second == j && Module.members? evaluation j == some [j, k] do
    return none
  -- `g` is a wrapper of `h` (`directCandidate?`), or else an object `cases` over `h`
  -- (`memberCandidate?`).
  let direct ← directCandidate? callee compiled? none
  let memberCandidate ← if direct.isSome then pure none else memberCandidate? evaluation callee j
  let (shaped, calleeArgument, memberRoute) ← match direct, memberCandidate with
    | some inner, _ => do
      unless inner.leaves.isEmpty && !inner.top && inner.shaped.counted do return none
      pure (inner.shaped, inner.argument, false)
    | none, some member => pure (member.tail, member.argument, true)
    | none, none => return none
  let some member := evaluation.definitions[j]? | return none
  let some other := evaluation.definitions[k]? | return none
  -- No body of the module but that of `f` calls `g` (`bodiesCallBesides`, `letCallsBesides`), and
  -- no parameter of `g` is void.
  let .code memberCode := member.declaration.value | return none
  unless bodiesCallBesides callee [other.declaration] &&
      letsAll (letCallsBesides callee) memberCode do
    return none
  if member.declaration.params.any (·.type.isVoid) then return none
  let some position := member.declaration.params.findIdx? (·.fvarId == calleeArgument)
    | return none
  let some (.fvar argument) := arguments[position]? | return none
  unless definition.declaration.params.any (·.fvarId == argument) do return none
  return some { callee, shaped, argument, wrapped := true, memberRoute }

/-- The candidate of the wrapper route in the definition `f` of the evaluation `compiled?` under
`Config.lp64` whose callee `g` takes the join route with object `cases` on parameters and call
`let`s (`Candidate.joinClaims`) or field claims (`Candidate.joinFields`), or `none`; `none` when
the body is a candidate of the shaped route (`shaped?`). The body of `f` is
`let y := g arguments; return x`, the module of `f` is `f` and `g` (`Module.members?`), the body of
`g` has claims of the join route (`JoinShaped.candidate?`) or fields shapes of its parameters
outside them (`JoinFields.candidate?`), or calls of the contract route (`Candidate.contract`), its
calls are of the functions of `lean.h` with a header row (`Calls.untargetedCallees` at
`Calls.lineHeaders`) or, with `Candidate.contract`, comparisons of the contract registry and Nat
arithmetic operations of `lean.h` without field reads in a body with a join point, its `let`s are scalar or natural literals,
calls of other functions, object fields at object types, unboxes at `UInt8`, `UInt16` or `UInt32`
or scalar or `usize` field reads (`ScalarPrefix.readCheck`), its increments and decrements are
persistent (`Module.persistentCounts`), and `f` passes a parameter of its own at each parameter of
`g` that a claim or a fields shape of the route is on. -/
def joinCandidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code (.let declaration (.return _)) := definition.declaration.value | return none
  let .fap callee arguments := declaration.value | return none
  let some j := evaluation.definitions.findIdx? (·.declaration.name == callee) | return none
  unless Module.members? evaluation index == some [index, j] do return none
  let some member := evaluation.definitions[j]? | return none
  let .code memberCode := member.declaration.value | return none
  unless Module.persistentCounts memberCode do return none
  -- Every `let` of `g` is one that the body check of the route can accept: a scalar or natural
  -- literal, a call of another function, an object field at an object type, an unbox at a type
  -- of `ScalarUnbox.check` (`JoinBodyReady.checkWith` at `joinStepCheck`) or a scalar or `usize`
  -- field read (`ScalarPrefix.readCheck`).
  unless letsAll (fun declaration =>
      JoinBodyReady.scalarLiteralValue declaration.value ||
        JoinBodyReady.naturalValue declaration || ScalarPrefix.readCheck declaration ||
        match declaration.value with
        | .fap name _ => name != callee
        | .oproj .. => Direct.isObjectType declaration.type
        | .unbox _ => ScalarUnbox.check declaration.type
        | _ => false) memberCode do
    return none
  let claims := (← JoinShaped.candidate? compiled? callee).getD []
  let fields := (← JoinFields.candidate? compiled? callee (claims.map (·.1))).getD []
  let headers ← Calls.lineHeaders evaluation j (mkConst ``Unit.unit)
  -- Calls outside the header rows: each a comparison or a Nat arithmetic operation of the
  -- contract route, without scalar or `usize` field reads (`Candidate.contract`), in a body of `g`
  -- with a join point (a body without one is the contract module route's).
  let untargeted := Calls.untargetedCallees headers memberCode
  let contract := !untargeted.isEmpty
  if contract && (CodeJoinFree.check memberCode || JoinShaped.reads memberCode ||
      !untargeted.all fun name =>
        ContractShaped.comparisonNames.contains (some name) ||
          EmitC.NatArithClight.Kind.all.any fun kind => (Calls.natArithNames kind).contains name) then
    return none
  -- The claimed parameters of `g`: those of the claims, then those of the fields shapes.
  let roots := claims.map (·.1) ++ fields.filterMap fun
    | (localId, .fields _) => some localId
    | _ => none
  -- The parameter of `f` passed at each claimed parameter of `g`.
  let passed ← roots.mapM fun localId => do
    let some position := member.declaration.params.findIdx? (·.fvarId == localId) | return none
    let some (.fvar argument) := arguments[position]? | return none
    return if definition.declaration.params.any (·.fvarId == argument) then some argument else none
  let some passedRoots := passed.mapM id | return none
  -- On the contract route the body of `g` may have no claim: then `argument` and the
  -- discriminant are the first parameter of `f`, which the route does not read.
  let first? := if contract then definition.declaration.params[0]?.map (·.fvarId) else none
  let some argument := passedRoots.head? <|> first? | return none
  let some discriminant := roots.head? <|> first? | return none
  let constructors := (claims.head?.map (·.2.2)).getD []
  return some
    { callee, shaped := { discriminant, constructors }, argument, joinClaims := claims,
      joinFields := fields, contract }

/-- The candidate of the wrapper route in the definition `f` of the evaluation `compiled?` under
`Config.lp64` whose callee `g` is a body of the counted self tail route of the contract scope
(`Candidate.tailContract`), or `none`; `none` when the body is a candidate of the shaped route
(`shaped?`). The body of `f` is `let y := g arguments; return x`, the module of `f` is `f` and `g`
(`Module.members?`), the body of `g` has no join point (`CodeJoinFree.check`), calls `g` itself
and has a candidate of `ContractShaped.candidate?`, and `f` passes a parameter of its own at each
parameter of `g` with a shape there (`Shaped.Candidate.trees`, `Shaped.Candidate.objectShapes`).
-/
def tailContractCandidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code (.let declaration (.return _)) := definition.declaration.value | return none
  let .fap callee arguments := declaration.value | return none
  let some j := evaluation.definitions.findIdx? (·.declaration.name == callee) | return none
  unless Module.members? evaluation index == some [index, j] do return none
  let some member := evaluation.definitions[j]? | return none
  let .code memberCode := member.declaration.value | return none
  unless CodeJoinFree.check memberCode && (Module.codeCalls memberCode).contains callee do
    return none
  let some tail ← ContractShaped.candidate? member.declaration | return none
  let claimed := tail.trees.map (·.1) ++ tail.objectShapes.map (·.1)
  -- The parameter of `f` passed at each parameter of `g` with a shape, the first as `argument`.
  let mut argument? : Option FVarId := none
  for (parameter, passed) in member.declaration.params.zip arguments do
    unless claimed.contains parameter.fvarId do continue
    let .fvar localId := passed | return none
    unless definition.declaration.params.any (·.fvarId == localId) do return none
    argument? := argument? <|> some localId
  let some argument := argument? | return none
  return some { callee, shaped := { tail with counted := false }, argument, tailContract := true }

/-- The candidate of the wrapper route in the definition `f` of the evaluation `compiled?` under
`Config.lp64` (see the module documentation): that of `directCandidate?`, else that of
`wrappedCandidate?`, else that of `joinCandidate?`, else that of `tailContractCandidate?`, or
`none`. -/
def candidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  if let some candidate ← directCandidate? f compiled? shaped? then return some candidate
  if let some candidate ← wrappedCandidate? f compiled? shaped? then return some candidate
  if let some candidate ← joinCandidate? f compiled? shaped? then return some candidate
  tailContractCandidate? f compiled? shaped?

/-- The candidate of the route for the definition `f` of the evaluation `compiled?` under
`Config.lp64` whose body takes the place of the body of `g` (`Candidate.top`), or `none`; `none`
when the body is a candidate of the shaped route (`shaped?`). The body reaches other definitions,
each a member that reaches no other one and that `leafCandidates?` takes; its increments and
decrements are persistent (`Module.persistentCounts`), the search of the module route leaves a hole
in a body of a member (`Module.holeFree` at the call targets of `Module.memberBodies?`), so that
route does not take the module, and the body is a candidate of the shaped route
with field reads without a claim context that calls those members (`Shaped.candidate?` with
`memberNames`), whose call targets are the functions of `lean.h` with a header row that it calls
(`Calls.lineHeaders`). -/
def topCandidate? (f : Name) (compiled? : Option (Except Evaluation.Error Evaluation))
    (shaped? : Option Shaped.Candidate) : MetaM (Option Candidate) := do
  let (none, some (.ok evaluation)) := (shaped?, compiled?) | return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let .code code := definition.declaration.value | return none
  unless Module.persistentCounts code do return none
  let some (first :: rest@(_ :: _)) := Module.members? evaluation index | return none
  unless first == index do return none
  let some (targetNames, bodies) := Module.memberBodies? evaluation index | return none
  if ← Module.holeFree (targetNames.extract 1 targetNames.size) bodies then return none
  let some leaves ← leafCandidates? evaluation rest | return none
  let leafNames := rest.toArray.filterMap fun k =>
    evaluation.definitions[k]?.map (·.declaration.name)
  let headerNames := ((← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map
    fun header => some header.row.function).toArray
  let some shaped ← Shaped.candidate? definition.declaration.params code #[] headerNames
      (scalarReads := true) (memberNames := leafNames)
    | return none
  unless shaped.scalarReads && !shaped.field do return none
  return some { callee := f, shaped, argument := shaped.discriminant, leaves, top := true }

/-- The shape signature and the parameter claims of the members `entries` of a module, each a name
with its shape context and claim context: at the name of each member but the last, its contexts
(`cond` on the name); at every other name, those of the last member; no result shape. -/
def memberSignature (entries : Array (Name × Expr × Expr)) : MetaM (Expr × Expr) := do
  let some (_, lastShapes, lastClaims) := entries.back?
    | throwError "wrapper: a signature of no member"
  let noShape := mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)
  withLocalDeclD `name (mkConst ``Name) fun name => do
    let mut shapes := lastShapes
    let mut claims := lastClaims
    for (memberName, memberShapes, memberClaims) in (entries.pop).reverse do
      let test ← mkAppM ``BEq.beq #[name, toExpr memberName]
      shapes ← mkAppM ``cond #[test, memberShapes, shapes]
      claims ← mkAppM ``cond #[test, memberClaims, claims]
    pure (mkApp2 (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeSignature.mk)
        (← mkLambdaFVars #[name] shapes) (← mkLambdaFVars #[name] noShape),
      ← mkLambdaFVars #[name] claims)

/-- The proof of `∃ body, input.declaration.value = .code body ∧ q body`, for the predicate `p`
of a premise `∀ input ∈ inputs, ∃ body, ...` at the input `input`, at the body `input.code`
(`Closing.Input.code`): the value by `rfl`, and the claim `claim`. -/
def codeClaim (p input claim : Expr) : MetaM Expr := do
  let unexpected := m!"wrapper: unexpected premise of the claims of the members"
  let .app (.app (.const ``Exists [level]) bodyType) predicate := (mkApp p input).headBeta
    | throwError unexpected
  let bodyE := mkApp (mkConst ``Closing.Input.code) input
  let .app (.app (.const ``And []) valueType) claimType := (mkApp predicate bodyE).headBeta
    | throwError unexpected
  let some (_, _, valueRight) := valueType.eq? | throwError unexpected
  return mkApp4 (mkConst ``Exists.intro [level]) bodyType predicate bodyE
    (mkApp4 (mkConst ``And.intro) valueType claimType
      (← mkExpectedTypeHint (← mkEqRefl valueRight) valueType)
      (← mkExpectedTypeHint claim claimType))

/-- The claim of a member `f.certified.callee.h.member_refines` of the member `leaf` of the module of
`f` (`MemberCallRefines ScalarHeapReady`, `Closing.Input.scalarMemberCallRefines`), whose body
passes the scalar validator without calls of members in `f.certified.callee.h.shaped_check` at the
module `moduleP` and the call table of that check over the lookup of the links `links` (the list
and its proof of `Header.ExternLink`); the module allocates no object with a scalar area and has no
declaration named by a modeled extern, the nodes of the witness are those of the contract route
and its `let` values allocate no object with a scalar area, each by one kernel evaluation to
`true`. With the kernel's heartbeats. -/
def memberClaim (hooks : Module.Hooks) (f : Name) (leaf : Module.Member) (moduleP : Expr)
    (links : Expr × Expr) : TermElabM (Name × Nat) := do
  let leafNs := certileanNamespace (← getEnv) f ++ `callee ++ leaf.name
  let checkName := leafNs ++ `shaped_check
  let unexpected := m!"wrapper: unexpected statement of {checkName}"
  let checkType ← instantiateMVars (← inferType (mkConst checkName))
  let some (_, lhs, _) := checkType.eq? | throwError unexpected
  let checkArguments := lhs.getAppArgs
  let count := checkArguments.size
  unless lhs.isAppOf ``BodyModule.validateScalarShaped && count ≥ 13 do throwError unexpected
  let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let premise (partialE : Expr) : MetaM Expr := do
    let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
    return premise
  let mut partialE := mkAppN (mkConst ``Closing.Input.scalarMemberCallRefines)
    #[leaf.input, mkConst (leafNs ++ `inline_closure), moduleP, trueE]
  partialE := mkApp partialE (← mkDecideProof (← premise partialE))
  partialE := mkAppN partialE
    #[links.1, links.2, checkArguments[count - 12]!, checkArguments[count - 9]!,
      checkArguments[count - 8]!, checkArguments[count - 3]!]
  for _ in [0:4] do
    let some (_, _, right) := (← premise partialE).eq? | throwError unexpected
    partialE := mkApp partialE (← mkEqRefl right)
  partialE := mkAppN partialE
    #[checkArguments[count - 2]!, mkConst checkName, ← mkListLit (mkConst ``Name) [],
      ← mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) [], trueE, trueE]
  let name := leafNs ++ `member_refines
  let heartbeats ← hooks.addTheorem name (← instantiateMVars (← inferType partialE)) partialE
    s!"The Clight function `{leafNs ++ `function}` refines the impure LCNF body \
      `{leafNs ++ `code}` of `{leaf.name}`, a member of the module of `{f}`, from and to \
      `ScalarHeapReady` (`MemberCallRefines ScalarHeapReady`, \
      `Closing.Input.scalarMemberCallRefines` from `{checkName}` and the links of the functions \
      of `lean.h` it calls): the module allocates no object with a scalar area and has no \
      declaration named by a modeled extern, the witness has the nodes of the contract route and \
      the `let` values of the body allocate no object with a scalar area, by one kernel \
      evaluation each."
  return (name, heartbeats)

/-- The claim of a member `f.certified.callee.h.member_refines` of the member `leaf` of the module of
`f` whose body takes the prefix route (`LeafRoute.scalarPrefix`): `MemberCallRefines
ScalarHeapReady` at the empty shape and claim contexts
(`Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees` with the caller
`leaf`), at the module `moduleP` of the members `membersListE` (the list literal of the inputs
`inputs`), whose names the kernel decides are distinct and no modeled extern, over the members
`callees` that it reaches, each with its position in `inputs` and its claim
`f.certified.callee.c.member_refines`, and the links `links` (the list and its proof of
`Header.ExternLink`) of the functions `headers` of `lean.h` that it calls; the `let` check is
`JoinCallStep.check` at the profile `BodyProfile.header` and the call table of the targets of the
callees and the headers over `Closing.moduleLinkedFunctions` of the callees and the links. The body
facts are one kernel evaluation of `Closing.Input.scalarPrefixBodyWith` and one of
`ScalarPrefix.check`. It adds `f.certified.callee.h.inline_closure` first. With the kernel's
heartbeats of each theorem, and the shape and claim contexts of the claim. -/
def prefixMemberClaim (hooks : Module.Hooks) (f : Name) (leaf : Module.Member)
    (membersListE moduleP : Expr) (inputs : List Expr) (callees : Array (Module.Member × Nat))
    (headers : List Calls.HeaderNode) (links : Expr × Expr) :
    TermElabM (Array (Name × Nat) × Expr × Expr) := do
  let calleeNs := certileanNamespace (← getEnv) f ++ `callee
  let leafNs := calleeNs ++ leaf.name
  let unexpected :=
    m!"wrapper: unexpected statement of \
      Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees"
  let trueE := mkConst ``Bool.true
  let reflE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) trueE
  let premise (partialE : Expr) : MetaM Expr := do
    let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
    return premise
  let inlineName := leafNs ++ `inline_closure
  let inline ← hooks.addTheorem inlineName
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) leaf.input) trueE) reflE
    s!"The input `{leafNs ++ `input}` of `{leaf.name}`, a member of the module of `{f}`, is \
      evaluated with the inline-closure header (`Config.lp64InlineClosure`)."
  let inlineE := mkConst inlineName
  let programE := JoinData.programE leaf.input inlineE
  let inputType := mkConst ``Closing.Input
  let calleesE ← mkListLit inputType (callees.map (·.1.input)).toList
  let functionsE := mkApp2 (mkConst ``Closing.moduleLinkedFunctions) calleesE links.1
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) leaf.input]
  let memberTargets ← Module.memberTargets (callees.map (·.1)) functionsE namesNodupE
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
      (memberTargets programE ++ headers.map (·.target programE functionsE namesNodupE)))
  let profileE ← JoinData.profileE leaf.input inlineE (mkApp (mkConst ``GlobalInfo.ofDecls) moduleP)
  let extraCheckE ← mkAppM ``JoinCallStep.check
    #[profileE, moduleE, moduleP, mkApp (mkConst ``Closing.Input.directContext) leaf.input,
      mkApp (mkConst ``Closing.Input.function) leaf.input]
  let mut partialE :=
    mkAppN (mkConst ``Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees)
    #[leaf.input, leaf.ready, inlineE, leaf.input, inlineE, ← mkEqRefl programE, links.1, links.2,
      membersListE]
  -- The names of the members: distinct and no modeled extern.
  for _ in [0:2] do
    partialE := mkApp partialE (← mkDecideProof (← premise partialE))
  partialE := mkApp partialE calleesE
  -- The callees are members, and their claims.
  let subsetProofs ← callees.toList.mapM fun (callee, k) => do
    pure (callee.input, ← Module.memAt inputType inputs k)
  partialE := mkApp partialE
    (← Module.forallMem inputType (← Module.memPredicate (← premise partialE)) subsetProofs)
  let p ← Module.memPredicate (← premise partialE)
  let claimProofs ← callees.toList.mapM fun (callee, _) => do
    pure (callee.input,
      ← codeClaim p callee.input (mkConst (calleeNs ++ callee.name ++ `member_refines)))
  partialE := mkApp partialE (← Module.forallMem inputType p claimProofs)
  partialE := mkApp partialE extraCheckE
  let extraSoundE ← forallTelescope (← premise partialE) fun binders body => do
    let #[_, checked] := binders | throwError unexpected
    mkLambdaFVars binders
      (← mkExpectedTypeHint (← mkAppM ``JoinCallStep.check_sound #[checked]) body)
  partialE := mkApp partialE extraSoundE
  let isTrue (e : Expr) : Expr :=
    mkApp2 (mkConst ``id [Level.zero]) (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e trueE)
      reflE
  partialE := mkApp partialE (ScalarPrefix.bodyE true leaf.input extraCheckE
    (mkApp (mkConst ``Closing.lineArity) (mkApp (mkConst ``Closing.Input.directContext) leaf.input))
    isTrue)
  let some (_, prefixCheck, _) := (← premise partialE).eq? | throwError unexpected
  partialE := mkApp partialE (isTrue prefixCheck)
  let shapesE ← withLocalDeclD `localId (mkConst ``FVarId) fun localId =>
    mkLambdaFVars #[localId] (mkApp (mkConst ``Option.none [0]) (mkConst ``ObjectShape))
  let claimsE ← JoinShaped.noClaimsE
  partialE := mkAppN partialE #[shapesE, claimsE]
  let name := leafNs ++ `member_refines
  let calleeText := if callees.isEmpty then "" else
    s!", from the claims `member_refines` of the members \
      `{(callees.map (·.1.name)).toList}` that it calls"
  let heartbeats ← hooks.addTheorem name (← instantiateMVars (← inferType partialE)) partialE
    s!"The Clight function `{leafNs ++ `function}` refines the impure LCNF body \
      `{leafNs ++ `code}` of `{leaf.name}`, a member of the module of `{f}` whose spine starts \
      with join points and reads of scalar or usize fields, from and to `ScalarHeapReady` \
      (`MemberCallRefines ScalarHeapReady` at the empty shape and claim contexts, \
      `Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees`{calleeText}): \
      the kernel evaluates the body check `Closing.Input.scalarPrefixBodyWith` and \
      `ScalarPrefix.check` with the `let` check `JoinCallStep.check` at the profile \
      `BodyProfile.header` and the call table of the members it calls and the header targets \
      over `Closing.moduleLinkedFunctions`, and decides that the names of the module are distinct \
      and none is a modeled extern."
  return (#[(inlineName, inline), (name, heartbeats)], shapesE, claimsE)

/-- The variable arguments of `arguments`, each with the parameter of `parameters` at its position,
the parameter of the callee that it is passed at, in order. -/
def passedArguments (parameters : Array (Param .impure)) (arguments : Array (Arg .impure)) :
    List (FVarId × FVarId) :=
  (parameters.toList.zip arguments.toList).filterMap fun (parameter, argument) =>
    match argument with
    | .fvar localId => some (localId, parameter.fvarId)
    | _ => none

/-- The context over the locals that maps each variable argument of `passed` (`passedArguments`)
to `memberContext` at its parameter (the first for an argument passed twice) and every other local
to `empty`. -/
def argumentContext (passed : List (FVarId × FVarId)) (empty memberContext : Expr) :
    MetaM Expr :=
  withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
    let localE (localId : FVarId) := mkApp (mkConst ``FVarId.mk) (toExpr localId.name)
    let mut value := empty
    for (argument, parameter) in passed.reverse do
      value ← mkAppM ``cond #[← mkAppM ``BEq.beq #[localId, localE argument],
        (mkApp memberContext (localE parameter)).headBeta, value]
    mkLambdaFVars #[localId] value

/-- The theorems of the wrapper route for a callee `g` with field reads (see the module
documentation), for the members `members` of the module of `f`, `g` first, each of whose claims
`f.certified.callee.m.refines` is `ScalarShapedCallRefines` at the module of the members, the
parameters `parameters` of `g`, the arguments `arguments` of the call of `g` in the body of `f`,
the input `inputE` of `f` and its inline-closure proof `inlineE`: the names of `f.certified.shapes`
and `f.certified.claims`, and the theorems `f.certified.tail_checked` and `f.certified.refines` with the
kernel's heartbeats of each. -/
def scalarTail (hooks : Module.Hooks) (f : Name) (members : Array Module.Member)
    (inputE inlineE : Expr) (parameters : Array (Param .impure)) (arguments : Array (Arg .impure)) :
    TermElabM (Name × Name × Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) f
  let some member := members[0]? | throwError "wrapper: {f} has no member"
  let calleeNs := ns ++ `callee ++ member.name
  let memberRefinesName := calleeNs ++ `refines
  -- The claims of the members as member claims to `True`, with their shape and claim contexts:
  -- `f.certified.callee.m.refines` by `ScalarShapedCallRefinesWith.memberCallRefines`, or, for a
  -- member of the prefix route, which has no such claim, `f.certified.callee.m.member_refines` by
  -- `MemberCallRefines.weaken`.
  let claimsOfMembers ← members.mapM fun other => do
    let otherNs := ns ++ `callee ++ other.name
    if (← getEnv).contains (otherNs ++ `refines) then
      let otherRefines := mkConst (otherNs ++ `refines)
      let otherType ← instantiateMVars (← inferType otherRefines)
      unless otherType.isAppOfArity ``ScalarShapedCallRefines 10 do
        throwError "wrapper: the claim of {other.name} is not ScalarShapedCallRefines"
      return (other, ← mkAppM ``ScalarShapedCallRefinesWith.memberCallRefines #[otherRefines],
        otherType.getAppArgs[4]!, otherType.getAppArgs[5]!)
    let otherRefines := mkConst (otherNs ++ `member_refines)
    let otherType ← instantiateMVars (← inferType otherRefines)
    unless otherType.isAppOfArity ``MemberCallRefines 11 do
      throwError "wrapper: the claim of {other.name} is not MemberCallRefines"
    let keep ← forallTelescope (← inferType otherType.getAppArgs[0]!) fun binders _ =>
      withLocalDeclD `post (mkAppN otherType.getAppArgs[0]! binders) fun post =>
        mkLambdaFVars (binders.push post) (mkConst ``True.intro)
    return (other, ← mkAppM ``MemberCallRefines.weaken #[otherRefines, keep],
      otherType.getAppArgs[5]!, otherType.getAppArgs[6]!)
  let some (_, _, memberShapes, memberClaims) := claimsOfMembers[0]?
    | throwError "wrapper: {f} has no member"
  let inputNames := (members.map fun other => ns ++ `callee ++ other.name ++ `input).toList
  let declarationNames :=
    (members.map fun other => ns ++ `callee ++ other.name ++ `declaration).toList
  let passed := passedArguments parameters arguments
  let atArguments := argumentContext passed
  let argumentNames := passed.map (·.1.name)
  let shapesName := ns ++ `shapes
  hooks.addDefinition shapesName (mkConst ``ShapeContext)
    (← atArguments (mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)) memberShapes)
    s!"The shape context of the wrapper route for `{f}`, which returns the result of its call of \
      `{member.name}`: each argument {argumentNames} of the call has the shape that the shape \
      context of `{memberRefinesName}` claims for the parameter of `{member.name}` it is passed \
      at; no other local has a shape."
  let claimType ← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Nat], mkConst ``ObjectShape]
  let claimsName := ns ++ `claims
  hooks.addDefinition claimsName (mkConst ``ClaimContext)
    (← atArguments (← mkListLit claimType []) memberClaims)
    s!"The claim context of the wrapper route for `{f}`: each argument {argumentNames} of its \
      call of `{member.name}` has the claims that the claim context of `{memberRefinesName}` has \
      for the parameter it is passed at; no other local has a claim."
  let unexpected :=
    m!"wrapper: unexpected statement of Closing.Input.scalarMemberTailCallRefines_of_memberClaims"
  let premise (partialE : Expr) : MetaM Expr := do
    let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
    return premise
  -- The module of the members, with `nodup` and `notExtern` decided by the kernel.
  let membersE ← mkListLit (mkConst ``Closing.Input) (members.map (·.input)).toList
  let mut partialE := mkAppN (mkConst ``Closing.Input.scalarMemberTailCallRefines_of_memberClaims)
    #[inputE, inlineE, membersE]
  for _ in [0:2] do
    partialE := mkApp partialE (← mkDecideProof (← premise partialE))
  -- The parameter shapes and claims of the members (`memberSignature`).
  let (signatureE, claimsOfE) ← memberSignature
    (claimsOfMembers.map fun (other, _, shapes, claims) => (other.name, shapes, claims))
  partialE := mkAppN partialE #[signatureE, claimsOfE]
  -- `memberRefines`: the body of each member, its value by `rfl`, and its member claim to `True`.
  let p ← Module.memPredicate (← premise partialE)
  let memberProofs ← claimsOfMembers.mapM fun (other, otherClaim, _, _) => do
    pure (other.input, ← codeClaim p other.input otherClaim)
  partialE := mkApp partialE
    (← Module.forallMem (mkConst ``Closing.Input) p memberProofs.toList)
  partialE := mkAppN partialE #[mkConst shapesName, mkConst claimsName]
  -- The call table of `g` over the function map of the module, at the position `0` of `g`.
  let #[programE, functionsE] := (← premise partialE).getAppArgs | throwError unexpected
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) inputE]
  let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit targetType ((← Module.memberTargets #[member] functionsE namesNodupE) programE))
  partialE := mkAppN partialE #[moduleE, mkNatLit 0]
  -- The generated callee of `f`, and its base context, declaration, body and lowering by `rfl`.
  let #[calleeProgramE, runtimeE] := (← premise partialE).getAppArgs | throwError unexpected
  partialE := mkApp partialE
    (← Module.generatedCalleeE true inputE (mkConst (ns ++ `ready)) calleeProgramE runtimeE)
  for _ in [0:4] do
    let some (_, _, right) := (← premise partialE).eq? | throwError unexpected
    partialE := mkApp partialE (← mkEqRefl right)
  let checkedName := ns ++ `tail_checked
  let checked ← hooks.addTheorem checkedName (← premise partialE)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    s!"The body of `{f}` is a tail call of `{member.name}` that `BodyModule.checkMemberTail` \
      takes for the call table of `{member.name}` over `Closing.moduleFunctions` of \
      `{inputNames}`, at the shape context `{shapesName}`, the claim context \
      `{claimsName}` and the parameter shapes and claims of `{memberRefinesName}`: one kernel \
      evaluation to `true`."
  partialE := mkApp partialE (mkConst checkedName)
  let type ← instantiateMVars (← inferType partialE)
  unless type.isAppOfArity ``ScalarShapedCallRefines 10 do throwError unexpected
  let memberDeclaration := mkApp (mkConst ``Closing.Input.declaration) member.input
  let refinesType := mkAppN type.getAppFn
    ((((type.getAppArgs.set! 6 (← mkListLit (← inferType memberDeclaration)
      (declarationNames.map mkConst))).set! 7 (mkConst (ns ++ `function))).set! 8
      (mkConst (ns ++ `declaration))).set! 9 (mkConst (ns ++ `code)))
  let refinesName := ns ++ `refines
  let refines ← hooks.addTheorem refinesName refinesType partialE
    s!"The Clight function `{ns ++ `function}` refines the impure LCNF body `{ns ++ `code}` of \
      the declaration `{ns ++ `declaration}` of `{f}`, which returns the result of its call of \
      `{member.name}`, in the model of the closed calls of `{declarationNames}` over \
      the top-half primitives, over the program of its C file checked against the \
      inline-closure header and the data runtime layers over `EndToEnd.dispatcherBase` \
      (`ScalarShapedCallRefines`, compiler IR → C refinement with the premises \
      {Shaped.scalarPremises shapesName (some claimsName)}): every terminating run of the body \
      from arguments of the parameter types with those shapes and claims is a `ReadyCallRun` at \
      `ScalarHeapReady` of the function whose result has the \
      generated type of the declaration's result type \
      (`Closing.Input.scalarMemberTailCallRefines_of_memberClaims` from `{memberRefinesName}` and \
      `{checkedName}`)."
  return (shapesName, claimsName, #[(checkedName, checked), (refinesName, refines)])

/-- The claim of the callee `member` of the wrapper route for `f` whose body takes the join route
with object `cases` on parameters and call `let`s at the claims `claims` (`Candidate.joinClaims`)
and the field claims `fields` (`Candidate.joinFields`), under `calleeNs` (`f.certified.callee.g`),
where the readiness of `member` is its entry facts (`Closing.Input.CalleeEntryReady`) and `links?`
are the links of the functions `headers` of `lean.h` that its body calls, with their proof: it adds
`calleeNs.inline_closure`, the shape context `calleeNs.shapes` of the claims
(`JoinFields.shapesE`) and `calleeNs.refines`, `ShapedCallRefines` of the Clight function of
`member` (`JoinShaped.callsClaim`) at the call table of the header targets over the lookup of the
links, with the body facts of `JoinShaped.callsBody` at the evaluation of the recording of `f`, or,
when the body of `member` reads scalar or `usize` fields (`JoinShaped.reads`),
`ScalarShapedCallRefines` at the claim context with no claims; the outcome with `calleeNs.shapes`,
those theorems and whether the body reads fields (`Shaped.Outcome.scalarReads`). -/
def joinClaim (hooks : Module.Hooks) (module : Module.Context) (f : Name) (member : Module.Member)
    (calleeNs : Name) (claims : List (FVarId × Name × List CtorInfo))
    (headers : List Calls.HeaderNode) (links? : Option (Expr × Expr))
    (fields : List (FVarId × ObjectShape) := []) :
    TermElabM Shaped.Outcome := do
  let inputE := member.input
  let inlineName := calleeNs ++ `inline_closure
  let inline ← hooks.addTheorem inlineName
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    s!"The input `{calleeNs ++ `input}` of `{member.name}`, the callee of `{f}` on the wrapper \
      route, is evaluated with the inline-closure header (`Config.lp64InlineClosure`)."
  let inlineE := mkConst inlineName
  let shapesName := calleeNs ++ `shapes
  hooks.addDefinition shapesName (mkConst ``ShapeContext) (← JoinFields.shapesE claims fields)
    (JoinFields.shapesDoc member.name (calleeNs ++ `code) claims fields)
  let reads := match module.evaluation.definitions.find? (·.declaration.name == member.name) with
    | some definition => match definition.declaration.value with
      | .code code => JoinShaped.reads code
      | _ => false
    | none => false
  let (linksE, linkedE) :=
    links?.getD (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let programE := JoinData.programE inputE inlineE
  let functionsE ← Statics.linkedFunctionsExpr linksE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) inputE]
  let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
    (headers.map (·.target programE functionsE namesNodupE))
  let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE
  let (_, bodyE) ← JoinShaped.callsBody inputE inlineE (mkConst shapesName) module.evaluationBits
    module.evaluationBitsEq moduleE (reads := reads)
  let (type, value) ← JoinShaped.callsClaim inputE inlineE (mkConst shapesName) member.ready
    linksE linkedE moduleE bodyE
    (← if reads then some <$> JoinShaped.noClaimsE else pure none)
  let refinesName := calleeNs ++ `refines
  let refines ← hooks.addTheorem refinesName type value <| if reads then
    s!"The Clight function of `{member.name}`, the callee of `{f}` on the wrapper route, in the \
      program of its input at the inline-closure header refines its impure LCNF body \
      `{calleeNs ++ `code}`, which declares join points, reads scalar or `usize` fields and calls \
      functions of `lean.h` with a header row, in the model of the closed calls of its \
      declaration over the top-half primitives (`ScalarShapedCallRefines`, at the claim context \
      with no claims), from arguments of the parameter types with the parameter shapes of \
      `{shapesName}` and every caller memory with `ScalarHeapReady`. The kernel evaluates the \
      body check `Closing.Input.joinShapedCallsBodyWith` with the `let` check `joinStepCheck` at \
      the call table of the header targets or `ScalarPrefix.readCheck` \
      (`Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header`)."
  else
    s!"The Clight function of `{member.name}`, the callee of `{f}` on the wrapper route, in the \
      program of its input at the inline-closure header refines its impure LCNF body \
      `{calleeNs ++ `code}`, which declares join points and calls functions of `lean.h` with a \
      header row, in the model of the closed calls of its declaration over the top-half \
      primitives (`ShapedCallRefines`), from arguments of the parameter types with the parameter \
      shapes of `{shapesName}`: every terminating run of \
      the body is a `ClightCallRun` of the function whose result has the generated type of the \
      declaration's result type. The kernel evaluates the body check \
      `Closing.Input.joinShapedCallsBodyWith` with the `let` check `joinStepCheck` at the call \
      table of the header targets \
      (`Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked`)."
  let theorems := #[(inlineName, inline), (refinesName, refines)]
  return { shapesName, witness := "join", theorems, scalarReads := reads }

/-- The claim of the body of `f` of the join route with object `cases` on parameters and call
`let`s (`Verdict.joinCallsRefines`) when its calls outside the header rows are calls of members of
its module (`topJoinCallsCandidate?`, `Candidate.top`, `member` is `f`), under `ns` (`f.certified`),
whose shape context `ns.shapes` and entry facts `member.ready` (`Closing.Input.CalleeEntryReady`)
the join route states: it adds `ns.inline_closure` and `ns.refines`, the
`ScalarShapedCallRefines` at the claim context with no claims of
`Closing.Input.CalleeEntryReady.joinMembersRefines_header` at the module `moduleP` of the members,
the links `links?` of the functions `headers` of `lean.h` that the body calls, the call table of
the header targets over the lookup of the links, the calls of members `memberCalls` at the claim
context with no claims (`Closing.Input.memberCallsOf`), the body facts of `JoinShaped.callsBodyE`
at the `let` check `joinStepCheck`, `ScalarPrefix.readCheck` or `JoinMemberCall.check` at the
evaluation of the recording of `f`, and the shape check of the body decided by the kernel; the
outcome with `ns.shapes` and those theorems. -/
def joinMembersClaim (hooks : Module.Hooks) (module : Module.Context) (member : Module.Member)
    (ns : Name) (headers : List Calls.HeaderNode) (links? : Option (Expr × Expr)) (moduleP : Expr)
    (memberCalls : Expr → Expr → Expr → MetaM Expr) : TermElabM Shaped.Outcome := do
  let unexpected := m!"wrapper: unexpected statement of \
    Closing.Input.CalleeEntryReady.joinMembersRefines_header"
  let premise (partialE : Expr) : MetaM Expr := do
    let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
    return premise
  let f := member.name
  let inputE := member.input
  let inlineName := ns ++ `inline_closure
  let inline ← hooks.addTheorem inlineName
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    s!"The input `{ns ++ `input}` of `{f}` is evaluated with the inline-closure header \
      (`Config.lp64InlineClosure`)."
  let inlineE := mkConst inlineName
  let shapesName := ns ++ `shapes
  let shapesE := mkConst shapesName
  let (linksE, linkedE) :=
    links?.getD (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let programE := JoinData.programE inputE inlineE
  let functionsE ← Statics.linkedFunctionsExpr linksE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) inputE]
  let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
    (headers.map (·.target programE functionsE namesNodupE))
  let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE
  let noClaimsE ← JoinShaped.noClaimsE
  let mut partialE := mkAppN
    (mkConst ``Closing.Input.CalleeEntryReady.joinMembersRefines_header)
    #[inputE, shapesE, member.ready, inlineE, linksE, linkedE, moduleP]
  partialE := mkApp partialE (← mkDecideProof (← premise partialE))
  -- The calls of members at the claim context with no claims.
  let membersE := (← memberCalls inlineE noClaimsE
    (← mkAppM ``Option #[← premise partialE])).appArg!
  partialE := mkAppN partialE #[membersE, tableE]
  -- The `let` check: `joinStepCheck` at the call table of the header targets, a field read of
  -- `ScalarPrefix.readCheck`, or a call of a member (`JoinMemberCall.check`).
  let profileE ← JoinData.profileE inputE inlineE (mkApp (mkConst ``GlobalInfo.ofDecls) moduleP)
  let stepE ← JoinData.checkE inputE profileE tableE moduleP
  let memberModuleE ← mkAppM ``MemberCalls.module #[membersE]
  let signatureE ← mkAppM ``ShapedCalls.signature
    #[← mkAppM ``MemberCalls.toShapedCalls #[membersE]]
  let memberClaimsE ← mkAppM ``MemberCalls.memberClaims #[membersE]
  let checkE ← withLocalDeclD `declaration (← whnf (← inferType stepE)).bindingDomain!
    fun declaration => do
      let memberE ← mkAppM ``JoinMemberCall.check
        #[profileE, memberModuleE, moduleP, mkApp (mkConst ``Closing.Input.directContext) inputE,
          mkApp (mkConst ``Closing.Input.function) inputE, signatureE, shapesE, memberClaimsE,
          declaration]
      mkLambdaFVars #[declaration] (mkApp2 (mkConst ``or)
        (mkApp2 (mkConst ``or) (mkApp stepE declaration)
          (mkApp (mkConst ``ScalarPrefix.readCheck) declaration)) memberE)
  let (_, bodyE) := JoinShaped.callsBodyE inputE shapesE checkE module.evaluationBits
    module.evaluationBitsEq
  partialE := mkApp partialE bodyE
  -- The shape check of the body, decided by the kernel.
  let _ ← premise partialE
  partialE := mkAppN partialE
    #[mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true), noClaimsE]
  let refinesName := ns ++ `refines
  let refines ← hooks.addTheorem refinesName (← inferType partialE) partialE
    s!"The Clight function of `{f}` in the program of its input at the inline-closure header \
      refines its impure LCNF body `{ns ++ `code}`, which declares join points, calls members of \
      its module and functions of `lean.h` with a header row, in the model of the closed calls \
      of the declarations of the module over the top-half primitives \
      (`ScalarShapedCallRefines`, at the claim context with no claims), from arguments of the \
      parameter types with the parameter shapes of `{shapesName}` and every caller memory with \
      `ScalarHeapReady`. The kernel evaluates the body check \
      `Closing.Input.joinShapedCallsBodyWith` with the `let` check `joinStepCheck` at the call \
      table of the header targets, `ScalarPrefix.readCheck` or `JoinMemberCall.check` at the \
      call table of the members (`Closing.Input.CalleeEntryReady.joinMembersRefines_header`)."
  let theorems := #[(inlineName, inline), (refinesName, refines)]
  return { shapesName, witness := "join", theorems, scalarReads := true }

/-- The typed claim of the wrapper route for `f` at its claim `f.certified.refines : refinesType`
(`Shaped.typedClaim?`, counted when the claim is). For a callee `g` of the shaped route, its type
context gives the parameter `candidate.argument` of `f`, the only local with a shape, the inductive
type and the layouts that `Shaped.typedParameters?` takes for the discriminant of
`candidate.shaped`. For a callee of the join route with no field claims, it gives each variable
argument of the call of `g` (`passed`, `passedArguments`), once, the layouts of all the
constructors of the inductive type of the claim of the parameter of `g` it is passed at
(`Candidate.joinClaims`, `Shaped.typeConstructors?`), when the runtime does not represent that type
in its own way. `none`, with the environment restored, when there is no such parameter, for a
callee with field claims, or when `Shaped.typedClaim?` fails. When the type context does not cover
the shape of a callee of the shaped route (the tree shape of a parameter that `g` walks down), the
typed claim is the one over a type table (`ShapedTable.tableTyped?` at the type of
`ShapedTable.tableParameters?`). -/
def candidateTyped? (hooks : Module.Hooks) (f : Name) (candidate : Candidate)
    (passed : List (FVarId × FVarId)) (refinesType : Expr) :
    TermElabM (Option (Name × Name × Array (Name × Nat))) := do
  let ns := certileanNamespace (← getEnv) f
  let declarationE := mkConst (ns ++ `declaration)
  if candidate.join then
    unless candidate.joinFields.isEmpty do return none
    let mut typed : Array (FVarId × Name × Expr) := #[]
    for (argument, parameter) in passed do
      if typed.any (·.1 == argument) then continue
      let some (_, typeName, _) := candidate.joinClaims.find? (·.1 == parameter) | continue
      if isRuntimeBuiltinType typeName then continue
      let some constructors ← Shaped.typeConstructors? typeName | return none
      typed := typed.push (argument, typeName, ← Module.layoutsE constructors)
    if typed.isEmpty then return none
    Shaped.typedClaim? hooks f ns (ns ++ `refines) refinesType declarationE typed.toList
  else
    let shaped := { candidate.shaped with others := [] }
    if let some [(_, typeName, layouts)] ← Shaped.typedParameters? shaped then
      if let some typed ← Shaped.typedClaim? hooks f ns (ns ++ `refines) refinesType declarationE
          [(candidate.argument, typeName, layouts)] then
        return some typed
    let some ((_, typeName) :: _) ← ShapedTable.tableParameters? shaped | return none
    ShapedTable.tableTyped? hooks f (ns ++ `refines) declarationE [(candidate.argument, typeName)]

/-- The wrapper route for the candidate `candidate?` whose callee is not a wrapper (see the module
documentation), with the module data `module` of `f` whose members are `[index]` for the position
`index` of `f` in the evaluation: `some` with the theorems it adds, or `none`, with the environment
restored, when it does not take the body. The constants `input`, `ready`, `function`,
`declaration` and `code` under `f.certified` exist, `input` is evaluated with the inline-closure
header, and `ready` is the `LineCalleeReady` of `input`. With `typed := false` (the callee `g` of a
wrapper `f` whose callee is itself a wrapper) it states no typed claim. -/
def certifyOne? (hooks : Module.Hooks) (candidate? : Option Candidate) (module : Module.Context)
    (typed : Bool := true) : TermElabM (Option Shaped.Outcome) := do
  let some candidate := candidate? | return none
  let [index] := module.members | return none
  let f := module.f
  let ns := certileanNamespace (← getEnv) f
  let g := candidate.callee
  let some j := module.evaluation.definitions.findIdx? (·.declaration.name == g) | return none
  let leafPositions := candidate.leaves.toList.map (·.1)
  let positions := if candidate.top then index :: leafPositions else index :: j :: leafPositions
  unless Module.members? module.evaluation index == some positions do return none
  let module := { module with members := positions }
  let inputE := mkConst (ns ++ `input)
  let readyName := ns ++ `ready
  let refinesName := ns ++ `refines
  attemptOr (limits := false) (do
    -- With `Candidate.top`, `g` is `f`, whose constants are those under `f.certified`.
    let calleeNs := if candidate.top then ns else ns ++ `callee ++ g
    -- `g`: its input, its readiness and the shaped route under `calleeNs`.
    -- The inputs of the members and their readiness: the entry facts of the join route
    -- (`JoinedModule.addEntryReady`) for a member of the prefix route, else that of the line route.
    let prefixLeaves := candidate.leaves.toList.filterMap fun
      | (k, .scalarPrefix) => some k
      | _ => none
    let mut members : Array Module.Member := if candidate.top then
        #[{ name := f, input := inputE, ready := mkConst readyName
            bodyReady := ns ++ `body_ready }]
      else #[]
    let mut memberCosts : Array (Name × Nat) := #[]
    for k in module.members.tail do
      let (name, otherNs, otherInput) ← Module.addMemberInput hooks module true k
      let otherReady := otherNs ++ `ready
      -- A callee of the join route (`Candidate.joinClaims`) has those entry facts too.
      let heartbeats ← if prefixLeaves.contains k || (k == j && candidate.join) then
          JoinedModule.addEntryReady hooks module name otherReady otherInput
        else try Module.addLineReady hooks module name otherReady otherInput
          catch error =>
            stepFails otherReady error
            throwError "the member {name} is not of the line route"
      memberCosts := memberCosts.push (otherReady, heartbeats)
      members := members.push
        { name := name, input := otherInput, ready := mkConst otherReady
          bodyReady := otherNs ++ `body_ready }
    let some member := members[0]? | throwError "wrapper: {f} reaches no member"
    unless members.size == candidate.leaves.size + 1 do
      throwError "wrapper: {f} reaches more than {g} and the members it calls"
    for other in if candidate.top then members.extract 1 members.size else members do
      for (suffix, projection, text) in [(`function, ``Closing.Input.function, "Clight function"),
          (`declaration, ``Closing.Input.declaration, "impure LCNF declaration"),
          (`code, ``Closing.Input.code, "impure LCNF body")] do
        let value := mkApp (mkConst projection) other.input
        hooks.addDefinition (ns ++ `callee ++ other.name ++ suffix) (← inferType value) value
          (if other.name == g then
            s!"The {text} of the C definition of `{g}`, the callee of `{f}` on the wrapper route."
          else
            s!"The {text} of the C definition of `{other.name}`, which `{g}`, the callee of \
              `{f}` on the wrapper route, calls.")
    -- The members that `g` calls: each takes the shaped route with field reads at the module of
    -- the members without calls of members (`Shaped.MemberRoute`), and its claim of a member is
    -- `f.certified.callee.h.member_refines` (`memberClaim`).
    -- With `Candidate.top` on the join route, the module is that of the members that `f` calls:
    -- the declaration of `f`, whose body declares join points, need not be one of it
    -- (`Closing.Input.CalleeEntryReady.joinMembersRefines_header`).
    let callerOut := candidate.top && candidate.join
    let moduleMembers := if callerOut then members.extract 1 members.size else members
    let offset := if callerOut then 0 else 1
    let membersListE ← mkListLit (mkConst ``Closing.Input) (moduleMembers.map (·.input)).toList
    let moduleP ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersListE]
    let moduleText := s!"the declarations of \
      `{(moduleMembers.map fun other => ns ++ `callee ++ other.name ++ `input).toList}`"
    let leafMembers := members.extract 1 members.size
    let mut leafTheorems : Array (Name × Nat) := #[]
    let inputs := (moduleMembers.map (·.input)).toList
    let leafEntries := leafMembers.zip candidate.leaves
    let mut leafContextsAt : Array (Option (Name × Expr × Expr)) := leafMembers.map fun _ => none
    -- In callee-first order (`calleeFirst?`): the claim of a member of the prefix route comes from
    -- the claims of the members it reaches.
    let some order := calleeFirst? module.evaluation leafPositions
      | throwError "wrapper: the members of the module of {f} reach each other"
    for k in order do
      let some t := leafEntries.findIdx? (·.2.1 == k)
        | throwError "wrapper: no member of the module of {f} at {k}"
      let some (leaf, _, route) := leafEntries[t]?
        | throwError "wrapper: no member of the module of {f} at {k}"
      let leafNs := ns ++ `callee ++ leaf.name
      -- The functions of `lean.h` with a header row that the body of the member calls, linked
      -- under `f.certified.callee.h.links`, as for `g` below.
      let headerCalls := match route with
        | .shaped leafCandidate => leafCandidate.headerCalls
        | .scalarPrefix => true
      let headers ← if headerCalls then
          Calls.lineHeaders module.evaluation k leaf.input
        else pure []
      let leafLinksName := leafNs ++ `links
      let (leafLinksE, leafLinkedE) ← Calls.headerLinks headers
      unless headers.isEmpty do
        hooks.addDefinition leafLinksName (mkApp (mkConst ``List [0]) Calls.linkType) leafLinksE
          s!"The functions of `lean.h` that the body of `{leaf.name}`, a member of the module of \
            `{f}` on the wrapper route, calls, with their Clight functions in the lowered file, \
            whose bodies are those of their rows of the header table or of the narrow \
            conversions (`Header.ExternLink`)."
      let leafLinks? := if headers.isEmpty then none else
        some (mkConst leafLinksName,
          Calls.externLinked headers (mkConst leafLinksName) leafLinkedE)
      let .shaped leafCandidate := route | do
        -- The prefix route: its member claim at the empty shape and claim contexts.
        let reached := ((Module.members? module.evaluation k).map List.tail).getD []
        let mut callees : Array (Module.Member × Nat) := #[]
        for i in [0:leafEntries.size] do
          let some (other, position, _) := leafEntries[i]? | continue
          if reached.contains position then callees := callees.push (other, i + offset)
        let (theorems, shapesE, claimsE) ← prefixMemberClaim hooks f leaf membersListE moduleP
          inputs callees headers
          (leafLinks?.getD (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil))
        leafContextsAt := leafContextsAt.set! t (some (leaf.name, shapesE, claimsE))
        leafTheorems := leafTheorems ++ theorems
        continue
      let some leafOutcome ← Shaped.certify? hooks
          { f := leaf.name, line := true, candidate := leafCandidate, inputE := leaf.input,
            functionE := mkConst (leafNs ++ `function),
            declarationE := mkConst (leafNs ++ `declaration),
            codeE := mkConst (leafNs ++ `code), readyName := leafNs ++ `ready,
            refinesName := leafNs ++ `refines, ns? := some leafNs,
            headerNames := (headers.map fun header => some header.row.function).toArray,
            headerTargets := fun program functions namesNodup =>
              headers.map (·.target program functions namesNodup),
            links? := leafLinks?,
            memberRoute? := some
              { P := moduleP, names := #[], text := moduleText,
                memberCalls := fun _ _ type => mkAppOptM ``Option.none #[type.appArg!] } }
        | throwError "wrapper: the shaped route does not take the body of {leaf.name}"
      unless leafOutcome.scalarReads do
        throwError "wrapper: the claim of {leaf.name} has no field reads"
      let leafType ← instantiateMVars (← inferType (mkConst (leafNs ++ `refines)))
      unless leafType.isAppOfArity ``ScalarShapedCallRefines 10 do
        throwError "wrapper: the claim of {leaf.name} is not ScalarShapedCallRefines"
      leafContextsAt := leafContextsAt.set! t
        (some (leaf.name, leafType.getAppArgs[4]!, leafType.getAppArgs[5]!))
      leafTheorems := leafTheorems ++ leafOutcome.theorems |>.push
        (← memberClaim hooks f leaf moduleP
          (leafLinks?.getD (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)))
    -- The calls of members of `g` (`Closing.Input.memberCallsOf`): the members, decided by the
    -- kernel to have distinct names that no modeled extern has; the callees, which are members;
    -- the signature of the members (`memberSignature`) and no result shape; `counted = false`;
    -- `checkModuleKeeping` (the callees need no shape check) and `storeFreeBodies` by one kernel
    -- evaluation each; the claims of the callees; the call table of the callees over their
    -- function map.
    let leafContexts := leafContextsAt.filterMap id
    let calleesE ← mkListLit (mkConst ``Closing.Input) (leafMembers.map (·.input)).toList
    let memberCallsE (memberInline claimsE type : Expr) : MetaM Expr := do
      let unexpected := m!"wrapper: unexpected statement of Closing.Input.memberCallsOf"
      let premise (partialE : Expr) : MetaM Expr := do
        let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
        return premise
      let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let mut partialE := mkAppN (mkConst ``Closing.Input.memberCallsOf)
        #[member.input, memberInline, membersListE]
      for _ in [0:2] do
        partialE := mkApp partialE (← mkDecideProof (← premise partialE))
      partialE := mkApp partialE calleesE
      let mut subsetProofs := #[]
      for k in [offset:moduleMembers.size] do
        subsetProofs := subsetProofs.push
          (moduleMembers[k]!.input, ← Module.memAt (mkConst ``Closing.Input) inputs k)
      partialE := mkApp partialE (← Module.forallMem (mkConst ``Closing.Input)
        (← Module.memPredicate (← premise partialE)) subsetProofs.toList)
      let (signatureE, claimsOfE) ← memberSignature
        (#[(g, mkConst (calleeNs ++ `shapes), claimsE)] ++ leafContexts)
      partialE := mkAppN partialE #[signatureE, claimsOfE]
      let results ← forallTelescope (← premise partialE) fun binders body => do
        let some (_, _, right) := body.eq? | throwError unexpected
        mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl right) body)
      partialE := mkAppN partialE #[results, mkConst ``Bool.false, trueE, trueE]
      let p ← Module.memPredicate (← premise partialE)
      let claimProofs ← leafMembers.mapM fun leaf => do
        pure (leaf.input,
          ← codeClaim p leaf.input (mkConst (ns ++ `callee ++ leaf.name ++ `member_refines)))
      partialE := mkApp partialE (← Module.forallMem (mkConst ``Closing.Input) p claimProofs.toList)
      let #[programE, functionsE] := (← premise partialE).getAppArgs | throwError unexpected
      let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
        #[none, none, none, none, none, none, none, none,
          mkApp (mkConst ``Closing.Input.programCertificate) member.input]
      let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
      let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
        (← mkListLit targetType
          ((← Module.memberTargets leafMembers functionsE namesNodupE) programE))
      mkAppOptM ``Option.some #[type.appArg!, mkAppN partialE #[tableE, claimsE]]
    -- The functions of `lean.h` with a header row that the body of `g` calls
    -- (`Calls.lineHeaders`), linked under `f.certified.callee.g.links`: the call targets of the
    -- shaped route of `g`, when its search takes them (`Shaped.Candidate.headerCalls`), or of the
    -- join route of `g` (`Candidate.joinClaims`).
    let headers ← if candidate.shaped.headerCalls || candidate.join then
        Calls.lineHeaders module.evaluation j member.input
      else pure []
    let linksName := calleeNs ++ `links
    let (linksE, linkedE) ← Calls.headerLinks headers
    -- With `Candidate.top`, `f.certified.links` exists: the functions of `lean.h` of the C file.
    unless headers.isEmpty || candidate.top do
      hooks.addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksE
        s!"The functions of `lean.h` that the body of `{g}`, the callee of `{f}` on the wrapper \
          route, calls, with their Clight functions in the lowered file, whose bodies are those \
          of their rows of the header table or of the narrow conversions (`Header.ExternLink`)."
    let links? := if headers.isEmpty then none else
      some (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedE)
    -- The claim of `g`: that of its join route (`joinClaim`), with calls of members in the place
    -- of `g` (`joinMembersClaim`), else of its shaped route.
    let some memberOutcome ← (if candidate.top && candidate.join then
        some <$> joinMembersClaim hooks module member ns headers links? moduleP memberCallsE
      else if candidate.join then
        some <$> joinClaim hooks module f member calleeNs candidate.joinClaims headers links?
          candidate.joinFields
      else Shaped.certify? hooks
        { f := g, line := true, candidate := candidate.shaped, inputE := member.input,
          functionE := mkConst (calleeNs ++ `function),
          declarationE := mkConst (calleeNs ++ `declaration),
          codeE := mkConst (calleeNs ++ `code), readyName := calleeNs ++ `ready,
          refinesName := calleeNs ++ `refines, ns? := some calleeNs,
          headerNames := (headers.map fun header => some header.row.function).toArray,
          headerTargets := fun program functions namesNodup =>
            headers.map (·.target program functions namesNodup),
          links?,
          memberRoute? := if candidate.leaves.isEmpty then none else some
            { P := moduleP, names := leafMembers.map (·.name), memberCalls := memberCallsE,
              text := moduleText } })
      | throwError "wrapper: the shaped route does not take the body of {g}"
    if !candidate.leaves.isEmpty && !memberOutcome.scalarReads then
      throwError "wrapper: the claim of {g} has no field reads"
    -- With `Candidate.top`, the claim of `g` is that of `f`.
    if candidate.top then
      return some { memberOutcome with
        theorems := memberCosts ++ leafTheorems ++ memberOutcome.theorems }
    -- `f`: its inline-closure proof, its `ReadyCallee` over `[g]` and its shapes.
    let inlineName := ns ++ `inline_closure
    let inline ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let inlineE := mkConst inlineName
    -- A callee with field reads: the route of `scalarTail`.
    if memberOutcome.scalarReads then
      let some definition := module.evaluation.definitions[index]?
        | throwError "wrapper: no definition {index} in the evaluation"
      let .code code := definition.declaration.value | throwError "wrapper: {f} has no body"
      let .let declaration _ := code | throwError "wrapper: the body of {f} is not a let"
      let .fap _ arguments := declaration.value
        | throwError "wrapper: the let of {f} is not a full application"
      let some memberDefinition := module.evaluation.definitions[j]?
        | throwError "wrapper: no definition {j} in the evaluation"
      let (shapesName, claimsName, theorems) ← scalarTail hooks f members inputE inlineE
        memberDefinition.declaration.params arguments
      return some
        { shapesName, claimsName? := some claimsName, scalarReads := true,
          witness := memberOutcome.witness,
          theorems := memberCosts ++ leafTheorems ++ memberOutcome.theorems ++
            #[(inlineName, inline)] ++ theorems }
    -- The closing theorem and its claim: when the claim of `g` is counted, the counted wrapper
    -- lemma over the premises of `Closing.Input.wrapperCallRefines`.
    let counted := memberOutcome.counted
    let claimConst := if counted then ``CountedShapedModuleCallRefines
      else ``ShapedModuleCallRefines
    let closingText := if counted then "CountedShapedCallRefines.wrapper_of_readyCallee"
      else "Closing.Input.wrapperCallRefines"
    let partialE := mkAppN (mkConst ``Closing.Input.wrapperCallRefines)
      #[inputE, inlineE, member.input]
    -- The arguments of `ReadyCallee` in `ready` and the statement of `notExtern`; neither depends
    -- on the other premises.
    let (readyArguments, notExternType) ←
      forallBoundedTelescope (← inferType partialE) (some 9) fun binders _ => do
        let #[_, _, _, _, notExtern, _, ready, _, _] := binders
          | throwError "wrapper: unexpected statement of Closing.Input.wrapperCallRefines"
        pure ((← inferType ready).getAppArgs, ← inferType notExtern)
    let count := readyArguments.size
    unless count ≥ 8 do throwError "wrapper: unexpected premise of Closing.Input.wrapperCallRefines"
    let certificateE := readyArguments[count - 8]!
    let programE := readyArguments[count - 7]!
    let runtimeE := readyArguments[count - 6]!
    let idsE := readyArguments[count - 5]!
    let declarationsE := readyArguments[count - 4]!
    let primitivesE := readyArguments[count - 3]!
    let functionsE := readyArguments[count - 2]!
    if (readyArguments.push notExternType).any (·.hasFVar) then
      throwError "wrapper: the premises of Closing.Input.wrapperCallRefines depend on each other"
    let profileE ← mkAppM ``BodyProfile.header
      #[certificateE, ← mkListLit (mkConst ``String) [], ← mkAppM ``inlineHeader_eq #[inlineE],
        mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE]
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none, certificateE]
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit targetType ((← Module.memberTargets #[member] functionsE namesNodupE) programE))
    let bodyReadyName := ns ++ `body_ready
    let (readyE, bodyReady) ← Module.memberBodyReady hooks
      { name := f, input := inputE, ready := mkConst readyName,
        bodyReady := bodyReadyName }
      certificateE programE runtimeE idsE profileE moduleE declarationsE primitivesE functionsE
      #[some g] fun witness =>
        s!"The body of `{f}`, which calls `{g}` and then returns a local value, is certified \
          over its generated callee at the program and the runtime interface of the \
          inline-closure header (`CalleeBodyReady`) in the module of the declaration \
          `{calleeNs ++ `declaration}` and the function map `Closing.moduleFunctions` of `{f}` \
          and `{g}`: one kernel evaluation of `BodyModule.validate` under the profile \
          `BodyProfile.header` on the witness `{witness}` (`BodyModule.validate_sound`)."
    let shapesName := ns ++ `shapes
    let discriminant := candidate.shaped.discriminant
    let noShape := mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)
    -- With a callee of the join route, every variable argument of the call has the shape that the
    -- shape context of `g` claims for the parameter it is passed at (`argumentContext`).
    let passed ← if !candidate.join then pure [] else do
      let some definition := module.evaluation.definitions[index]?
        | throwError "wrapper: no definition {index} in the evaluation"
      let .code (.let declaration _) := definition.declaration.value
        | throwError "wrapper: the body of {f} is not a let"
      let .fap _ arguments := declaration.value
        | throwError "wrapper: the let of {f} is not a full application"
      let some memberDefinition := module.evaluation.definitions[j]?
        | throwError "wrapper: no definition {j} in the evaluation"
      pure (passedArguments memberDefinition.declaration.params arguments)
    let shapesValue ← if candidate.join then
        argumentContext passed noShape (mkConst memberOutcome.shapesName)
      else withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
        let test ← mkAppM ``BEq.beq
          #[localId, mkApp (mkConst ``FVarId.mk) (toExpr candidate.argument.name)]
        mkLambdaFVars #[localId] (← mkAppM ``cond
          #[test, mkApp (mkConst memberOutcome.shapesName)
              (mkApp (mkConst ``FVarId.mk) (toExpr discriminant.name)), noShape])
    hooks.addDefinition shapesName (← inferType (mkConst memberOutcome.shapesName)) shapesValue
      (if candidate.join then
        s!"The shape context of the wrapper route for `{f}`, whose callee `{g}` takes the join \
          route: each argument {passed.map (·.1.name)} of the call of `{g}` has the shape that \
          `{memberOutcome.shapesName}` claims for the parameter of `{g}` it is passed at; no \
          other local has a shape."
      else
        s!"The shape context of the wrapper route for `{f}`: the parameter \
          `{candidate.argument.name}`, which `{f}` passes at the parameter \
          `{discriminant.name}` of the object `cases` of `{g}`, has the shape that \
          `{memberOutcome.shapesName}` claims for that parameter; no other local has a shape.")
    -- The body `let y := g arguments; return x` of `f`, by the kernel's reduction, or `none`
    -- when literals are bound before the call (`afterLiterals`).
    let (``Code.let, #[_, declE, nextE]) := (← Body.kernelWhnf (mkConst (ns ++ `code))).getAppFnArgs
      | throwError "wrapper: the body of {f} is not a let"
    let direct? : Option (Expr × Expr × Expr) ← do
      let (``Code.return, #[_, xE]) := (← Body.kernelWhnf nextE).getAppFnArgs | pure none
      let valueE := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declE
      let (``LetValue.fap, #[_, _, argumentsE, _]) := (← Body.kernelWhnf valueE).getAppFnArgs
        | throwError "wrapper: the let of {f} is not a full application"
      pure (some (valueE, argumentsE, xE))
    let closingText := if direct?.isSome then closingText
      else "CountedShapedCallRefines.checkedWrapper_of_readyCallee"
    let memberDeclaration := mkApp (mkConst ``Closing.Input.declaration) member.input
    let memberValueE := mkApp2 (mkConst ``Decl.value) (mkConst ``Purity.impure) memberDeclaration
    let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let notExternE ← mkDecideProof notExternType
    let codeRefl ← mkEqRefl (mkApp (mkConst ``Closing.Input.code) inputE)
    -- The implicit arguments of the counted lemmas: those of the type of the certificate (but its
    -- Clight context), the data of `ReadyCallee`, the shapes, and the parts of `g` and `f`, then
    -- the claim of `g` and the function map.
    let countedLeading : TermElabM (Array Expr) := do
      let certificateArguments := (← inferType certificateE).getAppArgs
      unless certificateArguments.size == 8 do
        throwError "wrapper: unexpected certificate type in {closingText}"
      let leading := (certificateArguments.extract 0 5).push certificateArguments[6]!
        |>.push certificateArguments[7]!
      pure (leading ++ #[certificateE, programE, runtimeE, idsE, mkConst ``Source.Model.prims,
        mkConst memberOutcome.shapesName, mkConst shapesName,
        mkApp (mkConst ``Closing.Input.function) member.input, memberDeclaration,
        readyArguments[count - 1]!, mkApp (mkConst ``Closing.Input.code) member.input,
        mkConst (calleeNs ++ `refines), ← mkEqRefl memberValueE, functionsE,
        Module.lookupOf member,
        mkApp2 (mkConst ``Closing.moduleFunctions_eq_none_of_prims_call)
          functionsE.appArg! notExternE])
    -- Literals before the call: `CountedShapedCallRefines.checkedWrapper_of_readyCallee` at the
    -- signature that claims the shape context of `g` at every name and no result shape, with the
    -- shape checker on `[g]` (`f.certified.callee_checked`) and on the body of `f` at
    -- `f.certified.shapes` with no result shape (`f.certified.shapes_checked`), each by one kernel
    -- evaluation to `true`.
    let checkedRoute : TermElabM (Expr × Array (Name × Nat)) := do
      unless counted do throwError "wrapper: literals before the call of {g} off the counted route"
      let shapeType := mkConst ``ObjectShape
      let noShape := mkApp (mkConst ``Option.none [.zero]) shapeType
      let signatureE ← withLocalDeclD `name (mkConst ``Name) fun name => do
        pure (mkApp2 (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeSignature.mk)
          (← mkLambdaFVars #[name] (mkConst memberOutcome.shapesName))
          (← mkLambdaFVars #[name] noShape))
      let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
      let mut partialE := mkAppN (mkConst ``CountedShapedCallRefines.checkedWrapper_of_readyCallee)
        ((← countedLeading) ++
          #[mkApp (mkConst
              ``CertiLean.CompCert.V318.Concrete.Runtime.prims_withPartialApply_literalRefinement)
              globalsE,
            mkApp (mkConst
              ``CertiLean.CompCert.V318.Concrete.Runtime.prims_withPartialApply_boxingRefinement)
              globalsE, signatureE])
      -- `primitivesShaped`: the modeled externs claim no result shape.
      let .forallE _ primitivesType _ _ ← whnfR (← inferType partialE)
        | throwError "wrapper: {closingText} has no premise on the modeled externs"
      let primitivesE ← do
        let (_, #[P, signature, _]) := primitivesType.getAppFnArgs
          | throwError "wrapper: unexpected premise {primitivesType}"
        let shapedE := mkApp2 (mkConst ``CertiLean.Simulation.Concrete.Heap.CallsShaped.prim)
          P signature
        let .forallE _ resultsType _ _ ← whnfR (← inferType shapedE)
          | throwError "wrapper: unexpected statement of CallsShaped.prim"
        let resultsE ← forallTelescope resultsType fun binders body => do
          let some (_, lhs, _) := body.eq? | throwError "wrapper: unexpected premise {body}"
          mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl lhs) body)
        pure (mkApp shapedE resultsE)
      partialE := mkApp partialE primitivesE
      let .forallE _ moduleCheckedType _ _ ← whnfR (← inferType partialE)
        | throwError "wrapper: {closingText} has no shape check of {g}"
      let moduleCheckedName := ns ++ `callee_checked
      let moduleChecked ← hooks.addTheorem moduleCheckedName moduleCheckedType trueRefl
        s!"The declaration `{calleeNs ++ `declaration}` of `{g}`, the callee of `{f}` on the \
          wrapper route, passes the shape checker (`checkModule`) at the signature that claims \
          the shape context `{memberOutcome.shapesName}` at every name and no result shape: one \
          kernel evaluation to `true`."
      partialE := mkAppN partialE #[mkConst moduleCheckedName,
        ← mkEqRefl (mkConst memberOutcome.shapesName),
        ← mkEqRefl (← mkAppM ``Concrete.CheckedProgram.input #[programE]), readyE, noShape]
      let .forallE _ codeCheckedType _ _ ← whnfR (← inferType partialE)
        | throwError "wrapper: {closingText} has no shape check of {f}"
      let codeCheckedName := ns ++ `shapes_checked
      let codeChecked ← hooks.addTheorem codeCheckedName codeCheckedType trueRefl
        s!"The body of `{f}`, which binds literals or constructors without fields and then \
          calls `{g}`, passes the shape checker (`codeShapeOk`) at the shape context \
          `{shapesName}`, with no result shape, at the signature of `{moduleCheckedName}`: one \
          kernel evaluation to `true`."
      pure (mkApp partialE (mkConst codeCheckedName),
        #[(moduleCheckedName, moduleChecked), (codeCheckedName, codeChecked)])
    let (proof, checkedTheorems) ← match direct?, counted with
      | some (valueE, argumentsE, xE), true => do
        pure (mkAppN (mkConst ``CountedShapedCallRefines.wrapper_of_readyCallee)
          ((← countedLeading) ++
            #[← mkEqRefl (← mkAppM ``Concrete.CheckedProgram.input #[programE]), readyE, declE,
              argumentsE, xE, codeRefl, ← mkEqRefl valueE, trueRefl]), #[])
      | some (valueE, argumentsE, xE), false => do
        pure (mkAppN (mkConst ``Closing.Input.wrapperCallRefines)
          #[inputE, inlineE, member.input, mkConst memberOutcome.shapesName, mkConst shapesName,
            mkConst (calleeNs ++ `refines), ← mkEqRefl memberValueE, notExternE,
            Module.lookupOf member, readyE,
            ← mkEqRefl (mkApp (mkConst ``Closing.Input.function) inputE), codeRefl, declE,
            argumentsE, xE, codeRefl, ← mkEqRefl valueE, trueRefl], #[])
      | none, _ => checkedRoute
    let checksText := if direct?.isSome then "with the form of the body and `argumentsFit` \
        checked by `rfl`" else s!"with the shape checker on `{g}` and on the body"
    let type ← instantiateMVars (← inferType proof)
    let fn := type.getAppFn
    let arguments := type.getAppArgs
    let size := arguments.size
    unless fn.isConstOf claimConst && size == 9 do
      throwError "wrapper: {closingText} does not conclude {claimConst.getString!}"
    let refinesType := mkAppN fn
      ((((arguments.set! (size - 4)
        (← mkListLit (← inferType memberDeclaration) [mkConst (calleeNs ++ `declaration)])).set!
        (size - 3) (mkConst (ns ++ `function))).set! (size - 2)
        (mkConst (ns ++ `declaration))).set! (size - 1) (mkConst (ns ++ `code)))
    let refines ← hooks.addTheorem refinesName refinesType proof
      s!"The Clight function `{ns ++ `function}` refines the impure LCNF body `{ns ++ `code}` of \
        the declaration `{ns ++ `declaration}` of `{f}`, which calls `{g}` and then returns a \
        local value, in the model of the closed calls of `[{calleeNs ++ `declaration}]` over \
        the top-half primitives, over the program of its C file checked against the \
        inline-closure header and the data runtime layers over `EndToEnd.dispatcherBase` \
        (`{claimConst.getString!}`, compiler IR → C refinement with the premises \
        {if counted then Shaped.countedPremises shapesName else Shaped.premises shapesName}): \
        every terminating run of the body from arguments of the parameter types with those \
        shapes is a \
        `{if counted then "CountedClightCallRun` at headroom `0" else "ClightCallRun"}` of the \
        function whose result has the generated type of the declaration's result type \
        (`{closingText}` from `{calleeNs ++ `refines}` and `{bodyReadyName}`, {checksText})."
    let typed? ← if typed then candidateTyped? hooks f candidate passed refinesType else pure none
    return some
      { shapesName, witness := memberOutcome.witness, counted
        typed? := typed?.map fun (typedName, typesName, _) => (typedName, typesName)
        theorems := memberCosts ++ memberOutcome.theorems ++
          #[(inlineName, inline), (bodyReadyName, bodyReady)] ++ checkedTheorems ++
          #[(refinesName, refines)] ++ ((typed?.map (·.2.2)).getD #[]) })
    fun error => do
      stepFails (ns.str "wrapper route") error
      return none

/-- The wrapper route for a candidate `candidate` whose callee `g` is itself a wrapper of the
counted route (`Candidate.wrapped`), with the module data `module` of `f` whose members are
`[index]`: `some` with the theorems it adds, or `none`, with the environment restored, when it does
not take the body. It adds, for `g`, under `f.certified.callee.g.certified`, the constants of a body of
the wrapper route: the input of `g`, evaluated with the inline-closure header, its readiness for
the line route, and its function, declaration and body; then the theorems of the wrapper route for
`g` (`certifyOne?` at the candidate of `directCandidate?` for `g`, with the module data of `g`
under the name `f.certified.callee.g`), the last `f.certified.callee.g.certified.refines`:
`CountedShapedModuleCallRefines` over the declaration of the other member `h`. For `f`:

* `f.certified.inline_closure`, and `f.certified.body_ready`: the body of `f` is certified over its
  generated callee in the module of `g` and `h` (`Module.memberBodyReady`);
* `f.certified.shapes`: the parameter of `f` passed at the parameter of `g` that the shape context
  of `g` claims a shape for has that shape; no other local has a shape;
* `f.certified.refines`: `CountedShapedModuleCallRefines` of the Clight function of `f` over the
  declarations of `g` and `h` (`CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons` on the
  claim of `g` at that module, `CountedShapedModuleCallRefines.cons_of_letsAll`: the kernel
  evaluates `bodiesCallBesides` and `letsAll` of `letCallsBesides` to `true`, so no body of the
  module but that of `f` calls `g`). The kernel decides that the names of the module are distinct
  and none is a modeled extern or the name of `f`, and that no parameter of `g` is void; the form
  of the body and `argumentsFit` are checked by `rfl`;
* `f.certified.typed`, `CountedTypedModuleCallRefines` (`candidateTyped?`), with its type context:
  the parameter of `f` has the layouts of all the constructors of the inductive type of the
  discriminant of the object `cases` of `h`. -/
def certifyWrapped? (hooks : Module.Hooks) (candidate : Candidate) (module : Module.Context) :
    TermElabM (Option Shaped.Outcome) := do
  let [index] := module.members | return none
  let f := module.f
  let ns := certileanNamespace (← getEnv) f
  let g := candidate.callee
  let evaluation := module.evaluation
  let some j := evaluation.definitions.findIdx? (·.declaration.name == g) | return none
  -- `g` is a wrapper of `h` (`directCandidate?`), or else an object `cases` over `h`
  -- (`Candidate.memberRoute`, `memberCandidate?`).
  let direct ← if candidate.memberRoute then pure none
    else directCandidate? g (some (.ok evaluation)) none
  let member? ← if candidate.memberRoute then memberCandidate? evaluation g j else pure none
  let target? : Option (Name × FVarId) := match direct, member? with
    | some inner, _ => some (inner.callee, inner.argument)
    | none, some member => some (member.inner, member.argument)
    | none, none => none
  let some (hName, gArgument) := target? | return none
  let some k := evaluation.definitions.findIdx? (·.declaration.name == hName)
    | return none
  unless Module.members? evaluation index == some [index, j, k] do return none
  let inputE := mkConst (ns ++ `input)
  let readyName := ns ++ `ready
  let refinesName := ns ++ `refines
  let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  attemptOr (limits := false) (do
    -- `g`: the constants of a body of the wrapper route under `f.certified.callee.g.certified`.
    let innerF := ns ++ `callee ++ g
    let innerNs := innerF ++ `certified
    let gInputE := mkConst (innerNs ++ `input)
    let definitions := mkApp (mkConst ``Evaluation.definitions) module.evaluationE
    let indexLt ← mkDecideProof (← mkLt (mkRawNatLit j) (← mkAppM ``List.length #[definitions]))
    hooks.addDefinition (innerNs ++ `input) (mkConst ``Closing.Input)
      (mkAppN (mkConst ``Closing.Input.ofChecks)
        #[module.recordE, module.evaluationE, mkConst ``Bool.true, module.validE, module.checksE,
          mkRawNatLit j, indexLt])
      s!"The C definition of `{g}`, the callee of `{f}` on the wrapper route, in the evaluation \
        of the recording of `{f}`, evaluated with the inline-closure header."
    let gReadyName := innerNs ++ `ready
    let gReady ← Module.addLineReady hooks module g gReadyName gInputE
    for (suffix, projection, text) in [(`function, ``Closing.Input.function, "Clight function"),
        (`declaration, ``Closing.Input.declaration, "impure LCNF declaration"),
        (`code, ``Closing.Input.code, "impure LCNF body")] do
      let value := mkApp (mkConst projection) gInputE
      hooks.addDefinition (innerNs ++ suffix) (← inferType value) value
        s!"The {text} of the C definition of `{g}`, the callee of `{f}` on the wrapper route."
    let some innerOutcome ← match direct, member? with
        | some inner, _ =>
          certifyOne? hooks (some inner) { module with f := innerF, members := [j] } false
        | none, some member => certifyCountedMember? hooks module innerF j member
        | none, none => pure none
      | throwError "wrapper: the wrapper route does not take the body of {g}"
    let innerRefinesName := innerNs ++ `refines
    let innerType ← instantiateMVars (← inferType (mkConst innerRefinesName))
    unless innerType.isAppOfArity ``CountedShapedModuleCallRefines 9 do
      throwError "wrapper: the claim of {g} is not CountedShapedModuleCallRefines"
    let hNs := innerNs ++ `callee ++ hName
    -- `f`: its inline-closure proof.
    let inlineName := ns ++ `inline_closure
    let inline ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
      trueRefl
      s!"The input `{ns ++ `input}` of `{f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let inlineE := mkConst inlineName
    -- The certificate, program, runtime interface, identifiers and declaration of `ReadyCallee` in
    -- `Closing.Input.wrapperCallRefines`, which depend on no premise.
    let readyArguments ← forallBoundedTelescope
        (← inferType (mkAppN (mkConst ``Closing.Input.wrapperCallRefines)
          #[inputE, inlineE, gInputE])) (some 9) fun binders _ => do
      let #[_, _, _, _, _, _, ready, _, _] := binders
        | throwError "wrapper: unexpected statement of Closing.Input.wrapperCallRefines"
      pure (← inferType ready).getAppArgs
    let count := readyArguments.size
    unless count ≥ 8 do throwError "wrapper: unexpected premise of Closing.Input.wrapperCallRefines"
    let certificateE := readyArguments[count - 8]!
    let programE := readyArguments[count - 7]!
    let runtimeE := readyArguments[count - 6]!
    let idsE := readyArguments[count - 5]!
    let declarationE := readyArguments[count - 1]!
    if #[certificateE, programE, runtimeE, idsE, declarationE].any (·.hasFVar) then
      throwError "wrapper: the premises of Closing.Input.wrapperCallRefines depend on each other"
    -- The module of `g` and `h`, the top-half primitives with its partial applications, and the
    -- function map of `f`, `g` and `h`.
    let declType := mkApp (mkConst ``Decl) (mkConst ``Purity.impure)
    let gDeclE := mkConst (innerNs ++ `declaration)
    let tailE ← mkListLit declType [mkConst (hNs ++ `declaration)]
    let declarationsE ← mkListLit declType [gDeclE, mkConst (hNs ++ `declaration)]
    let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
    let primsE := mkConst ``CertiLean.Source.Model.prims
    let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply) primsE
      globalsE
    let inputsE ← mkListLit (mkConst ``Closing.Input) [inputE, gInputE, mkConst (hNs ++ `input)]
    let functionsE := mkApp (mkConst ``Closing.moduleFunctions) inputsE
    let profileE ← mkAppM ``BodyProfile.header
      #[certificateE, ← mkListLit (mkConst ``String) [], ← mkAppM ``inlineHeader_eq #[inlineE],
        globalsE]
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none, certificateE]
    let gMember : Module.Member :=
      { name := g, input := gInputE, ready := mkConst gReadyName
        bodyReady := innerNs ++ `body_ready }
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit targetType ((← Module.memberTargets #[gMember] functionsE namesNodupE) programE))
    let bodyReadyName := ns ++ `body_ready
    let (readyE, bodyReady) ← Module.memberBodyReady hooks
      { name := f, input := inputE, ready := mkConst readyName, bodyReady := bodyReadyName }
      certificateE programE runtimeE idsE profileE moduleE declarationsE primitivesE functionsE
      #[some g] fun witness =>
        s!"The body of `{f}`, which calls `{g}` and then returns a local value, is certified \
          over its generated callee at the program and the runtime interface of the \
          inline-closure header (`CalleeBodyReady`) in the module of the declarations of `{g}` \
          and `{hName}` and the function map `Closing.moduleFunctions` of `{f}`, `{g}` and \
          `{hName}`: one kernel evaluation of `BodyModule.validate` under the profile \
          `BodyProfile.header` on the witness `{witness}` (`BodyModule.validate_sound`)."
    -- `f.certified.shapes`: the shape that the shape context of `g` claims for its parameter
    -- `gArgument`, at the parameter of `f` passed there.
    let shapesName := ns ++ `shapes
    let innerShapesE := mkConst innerOutcome.shapesName
    let shapesValue ← withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
      let test ← mkAppM ``BEq.beq
        #[localId, mkApp (mkConst ``FVarId.mk) (toExpr candidate.argument.name)]
      mkLambdaFVars #[localId] (← mkAppM ``cond
        #[test, mkApp innerShapesE (mkApp (mkConst ``FVarId.mk) (toExpr gArgument.name)),
          mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)])
    hooks.addDefinition shapesName (← inferType innerShapesE) shapesValue
      s!"The shape context of the wrapper route for `{f}`: the parameter \
        `{candidate.argument.name}`, which `{f}` passes at the parameter \
        `{gArgument.name}` of `{g}`, has the shape that `{innerOutcome.shapesName}` claims \
        for that parameter; no other local has a shape."
    -- The body `let y := g arguments; return x` of `f`, by the kernel's reduction.
    let (``Code.let, #[_, declE, nextE]) := (← Body.kernelWhnf (mkConst (ns ++ `code))).getAppFnArgs
      | throwError "wrapper: the body of {f} is not a let"
    let (``Code.return, #[_, xE]) := (← Body.kernelWhnf nextE).getAppFnArgs
      | throwError "wrapper: the body of {f} does not return after the call of {g}"
    let valueE := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declE
    let (``LetValue.fap, #[_, _, argumentsE, _]) := (← Body.kernelWhnf valueE).getAppFnArgs
      | throwError "wrapper: the let of {f} is not a full application"
    -- The claim of `g` at the module of `g` and `h`, then the closing theorem; the implicit
    -- arguments are those of the type of the certificate (but its Clight context), the data of
    -- `ReadyCallee`, the shapes and the parts of `g` and `f`.
    let certificateArguments := (← inferType certificateE).getAppArgs
    unless certificateArguments.size == 8 do
      throwError "wrapper: unexpected certificate type of {f}"
    let leading := (certificateArguments.extract 0 5).push certificateArguments[6]!
      |>.push certificateArguments[7]!
    let gFunctionE := mkConst (innerNs ++ `function)
    let gCodeE := mkConst (innerNs ++ `code)
    let claimE := mkAppN (mkConst ``CountedShapedModuleCallRefines.cons_of_letsAll)
      #[programE, runtimeE, idsE, primsE, innerShapesE, tailE, gFunctionE, gDeclE, gCodeE, gDeclE,
        mkConst innerRefinesName, trueRefl, trueRefl]
    let closingText := "CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons"
    let unexpected := m!"wrapper: unexpected statement of {closingText}"
    let premise (partialE : Expr) : MetaM Expr := do
      let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
      return premise
    let gValueE := mkApp2 (mkConst ``Decl.value) (mkConst ``Purity.impure) gDeclE
    let mut partialE :=
      mkAppN (mkConst ``CountedShapedModuleCallRefines.wrapper_of_readyCallee_cons)
        (leading ++ #[certificateE, programE, runtimeE, idsE, primsE, innerShapesE,
          mkConst shapesName, gFunctionE, gDeclE, declarationE, tailE, gCodeE, claimE,
          ← mkEqRefl gValueE])
    -- `distinct` and `nonvoid`, decided by the kernel.
    for _ in [0:2] do
      partialE := mkApp partialE (← mkDecideProof (← premise partialE))
    let .forallE _ notExternType _ _ ← whnfR (← inferType
        (mkApp (mkConst ``Closing.moduleFunctions_eq_none_of_prims_call) inputsE))
      | throwError "wrapper: unexpected statement of Closing.moduleFunctions_eq_none_of_prims_call"
    partialE := mkAppN partialE #[functionsE, Module.lookupOf gMember,
      mkApp2 (mkConst ``Closing.moduleFunctions_eq_none_of_prims_call) inputsE
        (← mkDecideProof notExternType),
      ← mkEqRefl (← mkAppM ``Concrete.CheckedProgram.input #[programE]), readyE]
    -- `outside`, decided by the kernel.
    partialE := mkApp partialE (← mkDecideProof (← premise partialE))
    partialE := mkAppN partialE #[declE, argumentsE, xE,
      ← mkEqRefl (mkApp (mkConst ``Closing.Input.code) inputE), ← mkEqRefl valueE, trueRefl]
    let type ← instantiateMVars (← inferType partialE)
    let fn := type.getAppFn
    let arguments := type.getAppArgs
    let size := arguments.size
    unless fn.isConstOf ``CountedShapedModuleCallRefines && size == 9 do
      throwError "wrapper: {closingText} does not conclude CountedShapedModuleCallRefines"
    let refinesType := mkAppN fn
      ((((arguments.set! (size - 4) declarationsE).set! (size - 3) (mkConst (ns ++ `function))).set!
        (size - 2) (mkConst (ns ++ `declaration))).set! (size - 1) (mkConst (ns ++ `code)))
    let refines ← hooks.addTheorem refinesName refinesType partialE
      s!"The Clight function `{ns ++ `function}` refines the impure LCNF body `{ns ++ `code}` of \
        the declaration `{ns ++ `declaration}` of `{f}`, which calls `{g}` and then returns a \
        local value, in the model of the closed calls of the declarations of `{g}` and \
        `{hName}` over the top-half primitives, over the program of its C file checked \
        against the inline-closure header and the data runtime layers over \
        `EndToEnd.dispatcherBase` (`CountedShapedModuleCallRefines`, compiler IR → C refinement with the \
        premises {Shaped.countedPremises shapesName}): every terminating run of the body from \
        arguments of the parameter types with those shapes is a \
        `CountedClightCallRun` at headroom `0` of the function whose result has the generated \
        type of the declaration's result type (`{closingText}` from `{innerRefinesName}` at the \
        module of `{g}` and `{hName}` (`CountedShapedModuleCallRefines.cons_of_letsAll`) \
        and `{bodyReadyName}`, with the form of the body and `argumentsFit` checked by `rfl`)."
    let typed? ← candidateTyped? hooks f candidate [] refinesType
    return some
      { shapesName, witness := innerOutcome.witness, counted := true
        typed? := typed?.map fun (typedName, typesName, _) => (typedName, typesName)
        theorems := #[(gReadyName, gReady)] ++ innerOutcome.theorems ++
          #[(inlineName, inline), (bodyReadyName, bodyReady), (refinesName, refines)] ++
          ((typed?.map (·.2.2)).getD #[]) })
    fun error => do
      stepFails (ns.str "route of a wrapper of a wrapper") error
      return none

/-- The wrapper route for the candidate `candidate?` (see the module documentation), with the
module data `module` of `f` whose members are `[index]` for the position `index` of `f` in the
evaluation: `certifyWrapped?` when the callee of the body is itself a wrapper
(`Candidate.wrapped`), `JoinShaped.wrapperClaim?` when it takes the contract route of the join
route (`Candidate.contract`) or the counted self tail route of the contract scope
(`Candidate.tailContract`), else `certifyOne?`. `some` with the theorems it adds, or `none`,
with the environment restored, when it does not take the body. The constants `input`, `ready`,
`function`, `declaration` and `code` under `f.certified` exist, `input` is evaluated with the
inline-closure header, and `ready` is the `LineCalleeReady` of `input`. -/
def certify? (hooks : Module.Hooks) (candidate? : Option Candidate) (module : Module.Context) :
    TermElabM (Option Shaped.Outcome) := do
  let some candidate := candidate? | return none
  if candidate.wrapped then return ← certifyWrapped? hooks candidate module
  unless candidate.contract || candidate.tailContract do
    return ← certifyOne? hooks candidate? module
  -- The contract route of the join route or the counted self tail route of the contract scope
  -- for `g`: the module of `f` is `f` and `g`.
  let [index] := module.members | return none
  let some j := module.evaluation.definitions.findIdx? (·.declaration.name == candidate.callee)
    | return none
  unless Module.members? module.evaluation index == some [index, j] do return none
  let some definition := module.evaluation.definitions[index]? | return none
  let some memberDefinition := module.evaluation.definitions[j]? | return none
  let .code (.let declaration _) := definition.declaration.value | return none
  let .fap _ arguments := declaration.value | return none
  let passed := passedArguments memberDefinition.declaration.params arguments
  JoinShaped.wrapperClaim? hooks { module with members := [index, j] } index j
    candidate.joinClaims candidate.joinFields
    (argumentContext passed (mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)))
    (if candidate.tailContract then some candidate.shaped else none)

end CertiLean.Tactic.Certify.Wrapper
