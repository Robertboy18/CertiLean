/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CountedShaped
import CertiLean.EndToEnd.Closing.CountedShapedLinked
import CertiLean.EndToEnd.Closing.CountedShapedNonTail
import CertiLean.EndToEnd.Closing.ClaimedTyped
import CertiLean.EndToEnd.Closing.CountedTyped
import CertiLean.EndToEnd.Closing.FieldShaped
import CertiLean.EndToEnd.Closing.ScalarShaped
import CertiLean.EndToEnd.Closing.ShapedLinked
import CertiLean.EndToEnd.Closing.Typed
import CertiLean.Tactic.Certify.Calls
import CertiLean.Tactic.Certify.Counted
import CertiLean.Tactic.Certify.Module
import CertiLean.Tactic.Certify.SelfTail

/-!
# The shaped route of `certilean`

A body of the validator route (`Closing.Input.CalleeReady`) or of its line route
(`Closing.Input.LineCalleeReady`) is a candidate of the shaped route (`candidate?`) when it is
leading `let`s and reference-count steps followed by one object `cases` on a parameter whose
alternatives are constructor alternatives, at least one, and at most one default alternative, the
last. The emitter lowers it to an `if` on `lean_obj_tag` for two alternatives and to a `switch` on
`lean_obj_tag` otherwise (`caseAlternativesUseSwitch`); `BodyModule.validateShaped_sound` takes
both (`ShapedBodyReady.objectTagIf`, `ShapedBodyReady.objectTagSwitch`). Its arms have no `cases`
on an object, and the search without node checks and without call targets, or with the functions of
`lean.h` with a header row as call targets, leaves no hole in it.
`certilean` evaluates a candidate with the inline-closure header
(`Config.lp64InlineClosure`), whose `lean_obj_tag` the C code of the `cases` calls, and `certify?`
adds

* `f.certified.inline_closure`: the input is evaluated with that header;
* `f.certified.shapes`: the shape context that claims, for the parameter, the constructor shape with
  the layouts of the constructors of the alternatives, and nothing for the other locals; for a
  `cases` with a default alternative, the layouts of all the constructors of its inductive type,
  in the order of their tags, as the compiler computed them (`Lean.Compiler.LCNF.getCtorLayout`);
* `f.certified.shapes_constructors`, for a `cases` with a default alternative: the shape context
  claims those layouts for the parameter, and the tag (`ctorIdx`) of every value of the inductive
  type, at universe 0, is the tag of one of them, proved by `cases` on the value; so the default
  arm is taken exactly for the constructors of the type other than those of the constructor
  alternatives; `f.certified.shapes_constructors_1`, … state the same for the other parameters of a
  candidate with field reads (`Candidate.others`);
* `f.certified.shaped_check`: `BodyModule.validateShaped` is `true`, by one kernel evaluation, on
  the witness of the body (`value` for a `let`, `rc` for a reference-count step, then `objectTag`
  with the witnesses of `Body.search` of the arms), for the profile `BodyProfile.header`, the
  empty call table, the object-tag layer `ObjectTagLayer.header`, the shape context, the module
  `[declaration]`, no shaped calls and the generated callee of the input;
* `f.certified.refines`: `ShapedCallRefines` of the input's Clight function over the program and
  runtime of that header (`Closing.Input.shapedCallRefines_of_validateShaped` at the generated
  callee of the input);
* at `ShapedCallRefines`, `ShapedModuleCallRefines`, `CountedShapedCallRefines`,
  `CountedShapedModuleCallRefines`, `FieldShapedCallRefines`, `ScalarShapedCallRefines` and
  `ScalarShapedCallRefinesWith`, when each parameter with a shape has the constructor shape
  with the layouts of all the constructors of its inductive type (`typedClaim?`):
  `f.certified.types`, the type context with those layouts, `f.certified.types_constructors_1`, …
  (they are the layouts of all the constructors), `f.certified.types_covers` (`TypeContext.Covers`,
  one kernel evaluation) and `f.certified.typed`, the typed claim `TypedModuleCallRefines`
  (`CountedTypedCallRefines`, `CountedTypedModuleCallRefines` of the counted claims,
  `FieldTypedCallRefines` and `ScalarTypedCallRefinesWith` of the claims with parameter claims),
  whose premise `ParametersRepresent` is the typing of the arguments; the verdict names it as the
  principal claim.

On the module route, the arms may call the other definitions that the body reaches
(`Module.members?`): the search of `candidate?` and of the arms has one call target per callee,
`Module.shapedMembers` adds the callees' inputs, readiness and `CalleeBodyReady` theorems over the
program of the inline-closure header, `f.certified.shaped_check` is for the module of the callees
and their call table, and `f.certified.refines` is `ShapedModuleCallRefines` over the declarations
of the callees (`Closing.Input.shapedModuleCallRefines_of_validateShaped`). `f` is not a member of
that module, so no callee may call `f`.

Without other callees, the arms may call the functions of `lean.h` with a header row that the C
file defines (`Candidate.headerCalls`): the search has one call target per such function,
`f.certified.shaped_check` is for the call table of their targets over the lookup of the links
`f.certified.links`, and `f.certified.refines` comes from
`Closing.Input.shapedCallRefines_of_validateShaped_linked` at the generated callee of `ready`
(`Closing.Input.scalarShapedCallRefines_of_validateScalarShaped_linked` for a candidate with field
reads, `Candidate.scalarReads`).

A call-free body may also `cases` on a field of a parameter: when the discriminant is no parameter,
the leading `let`s of object projections of the body project it out of a parameter through a path
of object fields (`fieldPath?`, `Candidate.claimed`). `certify?` then also adds
`f.certified.claims`, the claim context that claims the constructor shape at the rest of the path
for the parameter and each local of the path before the discriminant, and nothing for the other
locals; `f.certified.shaped_check` is for `BodyModule.validateFieldShaped` at that claim context,
and `f.certified.refines` is `FieldShapedCallRefines`
(`Closing.Input.fieldShapedCallRefines_of_validateFieldShaped`), with the premises
`fieldPremises`.

A call-free body may also be a `cases` with two alternatives on a parameter whose type is not an
object type, which the emitter lowers to an `if` on a byte, with the body of the object `cases`
(on a parameter or on a field) in exactly one of its arms (`objectBody?`,
`Candidate.scalarCases`). The witness has `objectTag` on the `cases` on the byte with the witness
of each arm (`shapedWitness`), and `certify?` takes the route of `BodyModule.validateFieldShaped`,
with the empty claim context when the object `cases` is on a parameter.

A call-free body whose object `cases` is on a parameter, not in an arm of a `cases` on a byte,
and that has a nonpersistent increment or decrement (`Candidate.counted`), which
`BodyModule.validateShaped` rejects, takes the counted validator: the witness is `objectTag` on
the `cases` with the witnesses of the search of the arms at `counted = true`, and
`BodyModule.validateAt … true` takes the arms with their nonpersistent increments `inc x n`,
`n ≤ 0x10000`, and rejects a nonpersistent decrement; `f.certified.shaped_check` is for
`BodyModule.validateCountedShaped`, and
`f.certified.refines` is `CountedShapedCallRefines`
(`Closing.Input.countedShapedCallRefines_of_validateCountedShaped`), a `CountedClightCallRun` at
headroom `0`, with the premises `countedPremises`: those of `premises` and the counts of the
memory at the entry (`Counted.premise`). On the module route, such a body that calls the other
definitions of its module (`Candidate.countedModule`) takes the counted validator too, and so does
the body of every member (`Module.MemberShapes.counted`): `f.certified.refines` is then
`CountedShapedModuleCallRefines` (`Closing.Input.countedShapedModuleCallRefines_of_members_linked`),
with the premises `countedPremises`.

A body that is an object `cases` on a parameter with `let`s of scalar or `size_t`
field reads (`let y := sproj[n, k] x`, `let y := uproj[i] x`) in its arms, which the search
leaves as holes, is a candidate when `candidate?` is called with `scalarReads` and every arm is,
bottom-up, a body the search leaves without holes, such a `let` followed by one, or a `cases` of
them, with object projections (`oproj`) above the reads (`fieldReadTree`,
`Candidate.scalarReads`). So is a body without an object `cases` that starts with
such reads of a parameter, with the shape context that claims nothing, whose `cases` are on the
destinations of the scalar reads above them, and so is such a body under a `cases` on a parameter
that is not of object type (`Candidate.byteParameters`). So is, without members and call targets, a
body that starts with a `let` and whose object `cases` are on parameters of object type in the arms
of `cases` on the destinations of calls of the functions of `lean.h` with a header row above them,
with the shape context that claims the layouts of all the constructors of the inductive type of
each such parameter (`Candidate.others`). An object `cases` in the
arms may be on another parameter of object type, for which the shape context claims the layouts of
all the constructors of its inductive type (`otherClaims?`, `Candidate.others`); the check of an
object `cases` needs only some constructor shape of its discriminant. The search has the call
targets of the module route or, without them, the functions of `lean.h` with a header row
(`Candidate.headerCalls`). The witness is `shaped (body w)` where the search leaves no hole,
`projection` at each such `let`, `objectProjection` at each object projection, `scalarCases` at
each `cases` on the destination of a scalar field read or of a call (a byte, lowered to a C `if` or
`switch`), `externCall` at each call of a call target that is not a member and
`objectTag` at each other `cases` above them (`scalarWitness`); `f.certified.shaped_check` is for
`BodyModule.validateScalarShaped` with the scalar getters of the header (`GetterMembers.ofProgram`),
and `f.certified.refines` is `ScalarShapedCallRefines`
(`Closing.Input.scalarShapedCallRefines_of_validateScalarShaped`), a
`ReadyCallRun` from every caller memory with `ScalarHeapReady`, with the premises
`scalarPremises`. On the module route, `f.certified.shaped_check` is for the module of the callees
and their call table, and `f.certified.refines` is `ScalarShapedCallRefines` over the declarations
of the callees (`Closing.Input.scalarShapedModuleCallRefines_of_validateScalarShaped`).

A member of the module route may itself be a body whose object `cases` is on a parameter
(`memberShape?`, `Module.ShapedMember`), which `BodyModule.validate` rejects: `moduleTargets` gives
such members, and `candidate?` with them adds to `Candidate.fields` each local that the calls of
the body pass at the parameter of a shaped member and that object projections project out of a
parameter, with all the constructors of the member's inductive type, and with the tree shape of
the member when it has one (`Candidate.trees`), whose claims the claim context then has, and to
`Candidate.others` each parameter that they pass there (`memberClaims`), with the same
constructors; a body without the object `cases` of a candidate whose calls pass
parameters to shaped members, and that the search leaves without holes, is a candidate whose shape
context claims only those parameters. `Module.shapedMembers` then adds the signature
`f.certified.signature` with the shape context of each shaped member and certifies its body with
`BodyModule.validateShaped`, and
`certify?` adds `f.certified.shapes_checked`, one kernel evaluation of the shape checker of the body
of `f` (`codeShapeOk`, or `codeClaimShapeOk` at the claim context for a candidate with field
reads) to `true`; `f.certified.refines` then comes from
`Closing.Input.shapedModuleCallRefines_of_members` or
`Closing.Input.scalarShapedModuleCallRefines_of_members`. With shaped members, the body may also
call the functions of `lean.h` with a header row that the C file defines (`Candidate.headerCalls`),
and so may the bodies of the members (`moduleTargets`): the call table has their targets after the members', the function map is
`Closing.moduleLinkedFunctions` over the links `f.certified.links`, and `f.certified.refines` comes from
`Closing.Input.shapedModuleCallRefines_of_members_linked` or
`Closing.Input.scalarShapedModuleCallRefines_of_members_linked`. A shaped member may call itself in
tail position, a call that the emitter lowers to a jump to the start of its function
(`Module.ShapedMember.tail`): its witness has a `hole` at each such call (`tailWitness`), its body
is certified by `BodyModule.validateShapedWith true`, and `f.certified.refines` comes from
`Closing.Input.shapedModuleCallRefines_of_tails_linked` or, for a body of `f` with field reads,
`Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked` over the bodies of
`Closing.Input.bodiesRefineShaped_of_tails_linked` at the same module premises, at the links of the
C file or none.

A body that is an object `cases` on a parameter, with a nonpersistent increment or decrement, whose
search leaves holes only at its self calls in tail position, is a candidate with self tail calls
(`tailCandidate?`, `Candidate.tailCode?`), which the wrapper route takes for its callee. The shaped
route takes such a body for its own declaration, with any increments and decrements, when the
declaration reaches no other definition (`tailCandidate?` at `counts = false`,
`Verdict.routeFlags`). The shape context claims, for the parameter and for the locals of its
object fields at the recursive positions of its inductive type (`recursiveFields`,
`Module.treeLocals`), the tree shape with the layouts of the constructors of the alternatives, all
those of the type; the witness is that of
`tailWitness`; `certify?` adds `f.certified.module_checked`, one kernel evaluation of the shape
checker (`checkModule`) on `[declaration]` at the signature that claims that shape context at every
name and no result shape, `f.certified.shaped_check` for `BodyModule.validateCountedShapedWith true`,
and `f.certified.refines`, `CountedShapedCallRefines` at that shape context
(`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails` at the `SelfTailCallee` of
the generated callee of the line route, `Module.selfTailCalleeE`), with the premises
`countedPremises`. When the search without call targets leaves other holes, the search with the
functions of `lean.h` with a header row as its call targets (`Candidate.headerCalls`), such as a
comparison `x == y` of two `UInt32`s (`UInt32.decEq`) whose result a `cases` reads, must leave
holes only at the self calls in tail position: `f.certified.refines` then comes from
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_linked` at the call table of
the header targets over the links `f.certified.links`.

A body with a nonpersistent increment or decrement and a self call in tail position that does not
start with an object `cases`, of a declaration with a parameter of object type that reaches no
other definition and that no contract route may take (`Verdict.routeFlags`), is a candidate with
self tail calls and no shape (`bodyTailCandidate?`, `Candidate.tailBody`): the self tail module
route rejects the increments and decrements at `counted = false`, the shape context claims no
shape at any local, the shape checker accepts the declaration at the signature that claims none,
the witness of the whole body is `body` with a `hole` at each self call in tail position
(`tailBodyWitness`), and `f.certified.refines` comes from the same two theorems, with or without
header calls.

A body of either kind with a nonpersistent increment or decrement, which the shaped module route of
a declaration that calls itself (`selfCandidate?`) does not take, that also calls its declaration
outside tail position, such as `toSeq' a (toSeq' b s)`, whose search leaves a hole at that call, is
a candidate with self calls (`Candidate.selfCalls`, at `selfCalls` of `tailCandidate?` and
`bodyTailCandidate?`, which `Verdict.routeFlags` sets) when the search with the declaration's own
name as the first call target, then the header targets when needed, leaves holes only at its self
calls in tail position (`SelfTail.tailHoles`): the call outside tail position is a `call` of the
declaration's own function, the call table has the target of the declaration first, over the
function map `Closing.moduleLinkedFunctions` of the input alone and the links of the C file, or
none, and `f.certified.refines` comes from
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member`. The contract route at
the inline-closure header sets `selfCalls` of `tailCandidate?` for a body whose increments and
decrements are all persistent or that has no self call in tail position
(`ContractShaped.candidate?`), whose call outside tail position is a `call` of the declaration's
own function in the same way.

The claim is at level 1, with the premises `premises` at the entry. The route states no total.
`certify?` returns `none`, with the environment restored, when the kernel rejects the check on
the witness without node checks and on the witness with node checks.
-/

namespace CertiLean.Tactic.Certify.Shaped

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext ObjectShape ConstructorLayout
  TypeContext)

/-- The premises of the claim of the shaped route at the entry (`ShapedCallRefines`), as the
report states them, for the shape context `shapes`. -/
def premises (shapes : Name) : String :=
  s!"ParametersShaped {shapes} at the entry: each argument has the shape that {shapes} claims \
    for its parameter (a tagged payload below UInt32.size, or the address of a heap object whose \
    constructor payload has one of the claimed layouts)"

/-- The premises of the typed claim of the shaped route at the entry (`TypedModuleCallRefines`), as
the report states them, for the type context `types`: the typing of the arguments. -/
def typedPremises (types : Name) : String :=
  s!"ParametersTyped and ParametersRepresent {types} at the entry: each argument has the \
    generated type of its parameter, and each argument at a parameter to which {types} gives the \
    layouts of all the constructors of its inductive type is a value of one of them (lean_box of \
    the tag of a constructor without fields, or the address of a heap object whose constructor \
    payload has its layout), which every value of that type is"

/-- The parameter claims of the claim context `claims` at the entry (`ParametersClaimed`), as the
report states them. -/
def claimedPremise (claims : Name) : String :=
  s!"ParametersClaimed {claims} at the entry: whenever the object fields of a path that {claims} \
    claims for a parameter can be followed from its argument through constructor objects of the \
    source heap, the value they reach has the claimed shape"

/-- The parameter claims of the claim context `claims?` at the entry, as the report states them:
`claimedPremise`, or, for the empty claim context (`none`), the words that every argument list
meets them (`ParametersClaimed.empty`). -/
def claimedPremise? : Option Name → String
  | some claims => claimedPremise claims
  | none => "ParametersClaimed at the empty claim context, which every argument list meets"

/-- The scalar heap relation of the caller memory (`ScalarHeapReady`), as the report states it. -/
def scalarHeapPremise : String :=
  "ScalarHeapReady at the entry: the caller memory holds the scalar and size_t areas of every \
    constructor object of the source heap at its address"

/-- The premises of the claim of the shaped route on a field of a parameter at the entry
(`FieldShapedCallRefines`), as the report states them, for the shape context `shapes` and the claim
context `claims`. -/
def fieldPremises (shapes claims : Name) : String :=
  s!"{premises shapes}; {claimedPremise claims}"

/-- The premises of the claim of the shaped route on a body with nonpersistent increments at the
entry (`CountedShapedCallRefines`), as the report states them, for the shape context `shapes`:
those of `premises` and the counts of the memory at the entry (`Counted.premise`). -/
def countedPremises (shapes : Name) : String :=
  s!"{premises shapes}; {Counted.premise}"

/-- The premises of the claim of the shaped route on a body with scalar and `size_t` field reads
(`ScalarShapedCallRefines`), as the report states them, for the shape context `shapes` and the
claim context `claims?` (`none` for the empty one): those of `fieldPremises`, or of `premises`
with the empty claim context, which every argument list meets (`ParametersClaimed.empty`), and the
scalar heap relation of the caller memory (`ScalarHeapReady`). -/
def scalarPremises (shapes : Name) (claims? : Option Name) : String :=
  s!"{premises shapes}; {claimedPremise? claims?}; {scalarHeapPremise}"

/-- The object `cases` of a candidate of the shaped route: its discriminant, a parameter or a
local of `claimed`, the constructors whose layouts the shape context claims for it, in order,
and, for a `cases` with a default alternative, its inductive type. -/
structure Candidate where
  /-- The parameter or the local the `cases` is on; for a body with field reads and no object
  `cases`, the parameter of the first read; for a body whose object `cases` are in the arms of
  `cases` on the results of calls (`candidate?`), the parameter of the first of them. -/
  discriminant : FVarId
  /-- The constructors of the alternatives, or, for a `cases` with a default alternative, all the
  constructors of its inductive type, in the order of their tags; `[]` for a body with field
  reads and no object `cases`. -/
  constructors : List CtorInfo
  /-- The inductive type of a `cases` with a default alternative; `none` for a `cases` of
  constructor alternatives only. -/
  defaultType? : Option Name := none
  /-- Whether the search of the arms has the functions of `lean.h` with a header row as its call
  targets (`candidate?` with `headerNames`). -/
  headerCalls : Bool := false
  /-- For a `cases` on a field of a parameter (`fieldPath?`), the parameter and each local of the
  path of projections before the discriminant, with the rest of the path from it, in order; `[]`
  for a `cases` on a parameter. -/
  claimed : List (FVarId × List Nat) := []
  /-- Whether the object `cases` is in an arm of a `cases` on a byte (`objectBody?`). -/
  scalarCases : Bool := false
  /-- Whether the route certifies the candidate with the counted validator
  (`BodyModule.validateCountedShaped`): the body is call-free, its object `cases` is on a
  parameter and not in an arm of a `cases` on a byte, and it has a nonpersistent increment or
  decrement (`Module.persistentCounts`), which `BodyModule.validateShaped` rejects. -/
  counted : Bool := false
  /-- Whether the route certifies the candidate with `BodyModule.validateScalarShaped`: the body is
  the object `cases` on a parameter whose arms are in the grammar of `fieldReadTree` with a scalar
  or `size_t` field read (`armsAfterFieldReads`), or it starts with such a read of a parameter and
  has no object `cases`, or it is a `cases` on a parameter that is not of object type whose arms
  are in that grammar with such a read of a parameter (`byteParameters`), or it starts with a
  `let` and its object `cases` are on parameters in the arms of `cases` on the results of calls of
  the functions of `lean.h` with a header row above them; its calls are to the call targets of the
  search. -/
  scalarReads : Bool := false
  /-- For a candidate with field reads (`scalarReads`), the other parameters of object type that
  an object `cases` in its arms is on, and on the module route, the parameters other than the
  discriminant of its object `cases` that a call passes at the parameter of a shaped member
  (`memberClaims`), each with
  its inductive type and all the constructors of that type in the order of their tags
  (`typeConstructors?`), which the shape context claims for it; `[]` otherwise. -/
  others : List (FVarId × Name × List CtorInfo) := []
  /-- For a candidate with field reads that starts with them (`scalarReads`), the locals of the
  object `cases` of its body that object projections above them project out of a parameter
  (`fieldClaims`), each with its inductive type, all the constructors of that type in the order of
  their tags, which the shape context claims for it, and the parameter and each local of its path
  before it with the rest of the path from it, which the claim context claims; `[]` otherwise. -/
  fields : List (FVarId × Name × List CtorInfo × List (FVarId × List Nat)) := []
  /-- On the module route, the members whose bodies the shaped validator certifies
  (`Module.ShapedMember`, `moduleTargets`); `[]` otherwise. -/
  members : List Module.ShapedMember := []
  /-- On the module route, the locals that the calls of the body pass at the parameter of a member
  of `members` with the tree shape (`Module.ShapedMember.recursive`), each with the recursive
  positions of the member (`treeArguments`); the shape context claims the tree shape for those of
  them that it claims a shape for, `fields` among them, and the claim context claims it for the
  paths to those of `fields`. -/
  trees : List (FVarId × List Nat) := []
  /-- For a candidate whose body calls its declaration in tail position (`tailCandidate?`), the
  body, whose witness is that of `tailWitness`; `none` otherwise. -/
  tailCode? : Option (Code .impure) := none
  /-- For a candidate of `bodyTailCandidate?`, whose body does not start with an object `cases`:
  whether the witness of the whole body `tailCode?` is `body` (`tailBodyWitness`). -/
  tailBody : Bool := false
  /-- Whether `members` are counted members (`countedCandidate?`): each body is a candidate of
  `tailCandidate?`, whose claim of a member is `CountedShapedCallRefines.memberCallRefines`, and
  the body is certified at `counted = true`
  (`Closing.Input.scalarShapedCallRefinesWith_of_memberCalls`). -/
  countedMembers : Bool := false
  /-- For a candidate of the contract route whose object `cases` are on object fields of a
  parameter (`ContractShaped.fieldsCandidate?`), the shapes that its shape context claims: the
  fields shape (`ObjectShape.fields`) for the parameter and the constructor shape for each of
  those reads; `[]` otherwise. -/
  objectShapes : List (FVarId × ObjectShape) := []
  /-- For a candidate with self tail calls (`tailCandidate?`) whose inductive type has a
  constructor with a field of the type at a position where another constructor has an object field
  of another type: each constructor with its positions (`recursiveFieldsAt`); the shape context
  claims the shape `ObjectShape.treeAt` with their layouts and positions and no tag
  (`Module.treeAtShapeE`), instead of the tree shape, for the locals of `trees`; `[]` otherwise. -/
  treeEntries : List (CtorInfo × List Nat) := []
  /-- Whether the body calls its declaration and its first member (`members`) is the declaration
  itself (`selfCandidate?`): the module route takes the module of the declaration, the declaration
  first, alone when it reaches no other definition (`Module.members?` with `alone`), and the claim
  of the body is that of the member (`Module.ShapedMembers.self`). -/
  selfModule : Bool := false
  /-- For a candidate of `tailCandidate?` or `bodyTailCandidate?`: whether the body calls its
  declaration outside tail position, besides any self tail calls, so that the call targets of its
  search start with the declaration's own name, whose call is one of the declaration's own function
  (`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member`, or
  `Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member` on the contract route). -/
  selfCalls : Bool := false
  /-- For a candidate with field reads that is a `cases` on a parameter that is not of object
  type (`scalarReads`), that parameter, on which a `cases` of the witness is a `scalarCases` node
  (`scalarWitness`); `#[]` otherwise. -/
  byteParameters : Array FVarId := #[]

/-- Whether the route certifies the candidate `candidate` with a claim context
(`BodyModule.validateFieldShaped`): its object `cases` is on a field of a parameter or in an arm
of a `cases` on a byte. -/
def Candidate.field (candidate : Candidate) : Bool :=
  !candidate.claimed.isEmpty || candidate.scalarCases

/-- For a local `discriminant` that the object projections `projected` (`(y, i, x)` for
`let y := proj[i] x`) project out of a parameter of object type of `parameters` through the
object fields `path`: the parameter and each local of the path before `discriminant`, with the
rest of the path from it; `none` otherwise. -/
def projectionPath? (parameters : Array (Param .impure)) (projected : List (FVarId × Nat × FVarId))
    (discriminant : FVarId) : Option (List (FVarId × List Nat)) :=
  -- From the discriminant back to a parameter, at most one step per projection.
  let rec back : Nat → FVarId → List Nat → List (FVarId × List Nat) →
      Option (List (FVarId × List Nat))
    | fuel + 1, current, path, claimed =>
        match projected.find? (·.1 == current) with
        | some (_, index, objectId) =>
            let path := index :: path
            let claimed := (objectId, path) :: claimed
            if parameters.any fun parameter =>
                parameter.fvarId == objectId && Direct.isObjectType parameter.type then
              some claimed
            else back fuel objectId path claimed
        | none => none
    | 0, _, _, _ => none
  back projected.length discriminant [] []

/-- For a discriminant `discriminant` of `code` that its leading `let`s of object projections
project out of a parameter of object type of `parameters` through the object fields `path`
(`let x₁ := proj[i₁] p; …; let d := proj[iₖ] xₖ₋₁`): the parameter and the locals `x₁ … xₖ₋₁`,
each with the rest of the path from it (`[i₁, …, iₖ]` for `p`, `[iₖ]` for `xₖ₋₁`); `none`
otherwise (`projectionPath?`). -/
def fieldPath? (parameters : Array (Param .impure)) (code : Code .impure)
    (discriminant : FVarId) : Option (List (FVarId × List Nat)) :=
  let rec projections : Code .impure → List (FVarId × Nat × FVarId)
    | .let declaration next =>
        match declaration.value with
        | .oproj index objectId =>
            if Direct.isObjectType declaration.type then
              (declaration.fvarId, index, objectId) :: projections next
            else []
        | _ => []
    | _ => []
  projectionPath? parameters (projections code) discriminant

/-- The `cases` of `code` after its leading `let`s and reference-count steps. -/
def leadingCases? : Code .impure → Option (Cases .impure)
  | .let _ next | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => leadingCases? next
  | .cases cases => some cases
  | _ => none

/-- The body of `code` that starts with the object `cases` of a candidate: `code`, with `false`,
when its leading `cases` (`leadingCases?`) is on a parameter of object type of `parameters` or on
a local that `fieldPath?` reaches; when `code` is a `cases` with two alternatives on a parameter
whose type is not an object type (`Direct.isObjectType`), the body under the only alternative
with such a body, with `true`; `none` otherwise. -/
partial def objectBody? (parameters : Array (Param .impure)) (code : Code .impure) :
    Option (Code .impure × Bool) := do
  let cases ← leadingCases? code
  if (parameters.any fun parameter =>
      parameter.fvarId == cases.discr && Direct.isObjectType parameter.type) ||
      (fieldPath? parameters code cases.discr).isSome then
    return (code, false)
  let .cases _ := code | none
  guard (cases.alts.size == 2 && parameters.any fun parameter =>
    parameter.fvarId == cases.discr && !Direct.isObjectType parameter.type)
  let [body] := cases.alts.toList.filterMap fun alternative =>
      (objectBody? parameters alternative.getCode).map (·.1)
    | none
  return (body, true)

/-- Whether every `cases` of `code` is on a local that a `let` above it in `code`, or in
`scalars`, binds at a type that is not an object type (`Direct.isObjectType`). -/
partial def scalarCasesOnly (scalars : Array FVarId) : Code .impure → Bool
  | .let declaration next =>
      scalarCasesOnly
        (if Direct.isObjectType declaration.type then scalars else scalars.push declaration.fvarId)
        next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => scalarCasesOnly scalars next
  | .cases cases =>
      scalars.contains cases.discr && cases.alts.all (scalarCasesOnly scalars ·.getCode)
  | _ => true

/-- The layouts of the constructors of the inductive type `typeInfo`, in the order of its
constructors, as the compiler computed them, from its cache (`getCtorLayout`); `none` when the
cache lacks one of them. Lean's compiler fills the cache when it compiles the type
(`compileInductives`); certify's environment has, for a type of the module it certifies, the
layouts of certify's compilation of the module (`CertiLeanCertify.addDependencies`). -/
def ctorLayouts? (typeInfo : InductiveVal) : CoreM (Option (List CtorLayout)) :=
  try some <$> typeInfo.ctors.mapM getCtorLayout catch _ => pure none

/-- The type whose tag function `ctorIdx` gives the tags of the values of the inductive type
`typeInfo`: the type itself when it has one; for the type `T._impl` that Lean's
`computed_field` adds to a type `T` with computed fields, whose constructors are those of `T`
with the suffix `_impl`, in the same order, and by which the compiled code represents the values
of `T`, the type `T` when it has one; `none` otherwise. -/
def tagType? (typeInfo : InductiveVal) : CoreM (Option Name) := do
  let env ← getEnv
  if env.contains (typeInfo.name ++ `ctorIdx) then return some typeInfo.name
  let .str source "_impl" := typeInfo.name | return none
  let some (.inductInfo sourceInfo) := env.find? source | return none
  unless sourceInfo.ctors.map (· ++ `_impl) == typeInfo.ctors do return none
  unless env.contains (source ++ `ctorIdx) do return none
  return some source

/-- All the constructors of the inductive type `typeName`, in the order of their tags, when the
type has a tag function (`tagType?`) and the compiler's cache has the layouts of all of them
(`ctorLayouts?`); `none` otherwise. -/
def typeConstructors? (typeName : Name) : CoreM (Option (List CtorInfo)) := do
  let some (.inductInfo typeInfo) := (← getEnv).find? typeName | return none
  let some _ ← tagType? typeInfo | return none
  let some layouts ← ctorLayouts? typeInfo | return none
  let constructors := layouts.map (·.ctorInfo)
  unless constructors.map (·.cidx) == List.range constructors.length do return none
  return some constructors

/-- The discriminants of the object `cases` of `code` that are parameters of object type of
`parameters` other than `discriminant`, each with the constructor of the first constructor
alternative of such a `cases`, in the order of the body; with `joins`, also those of the body and
the continuation of each join point. -/
partial def parameterCases (parameters : Array (Param .impure)) (discriminant : FVarId)
    (joins : Bool := false) : Code .impure → List (FVarId × Name)
  | .let _ next | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ =>
      parameterCases parameters discriminant joins next
  | .jp declaration next =>
      if joins then
        parameterCases parameters discriminant joins declaration.value ++
          parameterCases parameters discriminant joins next
      else []
  | .cases cases =>
      let here := if cases.discr != discriminant && parameters.any fun parameter =>
            parameter.fvarId == cases.discr && Direct.isObjectType parameter.type then
          match cases.alts.toList.findSome? fun
              | .ctorAlt info _ _ => some info.name
              | _ => none with
          | some constructor => [(cases.discr, constructor)]
          | none => []
        else []
      here ++ cases.alts.toList.flatMap (parameterCases parameters discriminant joins ·.getCode)
  | _ => []

/-- The claims of `Candidate.others` for the arms `alternatives` of the object `cases` on the
parameter `discriminant`: each other parameter of object type of `parameters` that an object
`cases` of the arms is on, once, with the inductive type of its constructors and all the
constructors of that type (`typeConstructors?`); `none` when the type of one of them has no
such constructors or two of its `cases` have constructors of different types; with `joins`, also
the `cases` of the join points of the arms (`parameterCases`). -/
def otherClaims? (parameters : Array (Param .impure)) (discriminant : FVarId)
    (alternatives : Array (Alt .impure)) (joins : Bool := false) :
    MetaM (Option (List (FVarId × Name × List CtorInfo))) := do
  let mut claims : Array (FVarId × Name × List CtorInfo) := #[]
  for (localId, constructor) in
      alternatives.toList.flatMap (parameterCases parameters discriminant joins ·.getCode) do
    let some (.ctorInfo info) := (← getEnv).find? constructor | return none
    match claims.find? (·.1 == localId) with
    | some (_, typeName, _) => unless typeName == info.induct do return none
    | none =>
        let some constructors ← typeConstructors? info.induct | return none
        claims := claims.push (localId, info.induct, constructors)
  return some claims.toList

/-- For a `let` value `value` that calls a shaped member of `members` (`Module.ShapedMember`), the
local that it passes at the parameter of the member's object `cases`, with the first constructor
of the member; `none` otherwise. -/
def memberArgument? (members : List Module.ShapedMember) :
    LetValue .impure → Option (FVarId × Name)
  | .fap name arguments => do
      let member ← members.find? (·.declaration.name == name)
      let position ← member.declaration.params.findIdx? (·.fvarId == member.parameter)
      let first ← member.constructors.head?
      let .fvar argument ← arguments[position]? | none
      return (argument, first.name)
  | _ => none

/-- The object `cases` of `code` on locals that its object projections above them, with those of
`projected` (`(y, i, x)` for `let y := proj[i] x`), project out of a parameter of object type of
`parameters` (`projectionPath?`): each discriminant with the constructor of the first constructor
alternative of its `cases` and its path, in the order of the body; and each such local that a
call of `code` passes at the parameter of a shaped member of `members` (`memberArgument?`), with
the first constructor of the member and its path. -/
partial def fieldCases (parameters : Array (Param .impure))
    (projected : List (FVarId × Nat × FVarId)) (members : List Module.ShapedMember) :
    Code .impure → List (FVarId × Name × List (FVarId × List Nat))
  | .let declaration next =>
      let calls := match memberArgument? members declaration.value with
        | some (argument, constructor) =>
            match projectionPath? parameters projected argument with
            | some path => [(argument, constructor, path)]
            | none => []
        | none => []
      calls ++ fieldCases parameters
        (match declaration.value with
          | .oproj index objectId =>
              if Direct.isObjectType declaration.type then
                (declaration.fvarId, index, objectId) :: projected
              else projected
          | _ => projected)
        members next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => fieldCases parameters projected members next
  | .cases cases =>
      let here := match projectionPath? parameters projected cases.discr,
          cases.alts.toList.findSome? fun
            | .ctorAlt info _ _ => some info.name
            | _ => none with
        | some path, some constructor => [(cases.discr, constructor, path)]
        | _, _ => []
      here ++ cases.alts.toList.flatMap (fieldCases parameters projected members ·.getCode)
  | _ => []

/-- The fields of a candidate with field reads (`Candidate.fields`) in the body `code`, with the
shaped members `members`: each local of `fieldCases` once, with the inductive type of its
constructor and all the constructors of that type (`typeConstructors?`); a local whose type has
no such constructors is left out. -/
def fieldClaims (parameters : Array (Param .impure)) (code : Code .impure)
    (members : List Module.ShapedMember := []) :
    MetaM (List (FVarId × Name × List CtorInfo × List (FVarId × List Nat))) := do
  let mut fields := #[]
  for (localId, constructor, path) in fieldCases parameters [] members code do
    if fields.any (·.1 == localId) then continue
    let some (.ctorInfo info) := (← getEnv).find? constructor | continue
    let some constructors ← typeConstructors? info.induct | continue
    fields := fields.push (localId, info.induct, constructors, path)
  return fields.toList

/-- The parameters of object type of `parameters` that the calls of `code` pass at the parameter
of a shaped member of `members` (`memberArgument?`), each with the first constructor of the
member, in the order of the body, through its `let`, `inc`, `dec` and `cases` nodes. -/
partial def memberParameters (parameters : Array (Param .impure))
    (members : List Module.ShapedMember) : Code .impure → List (FVarId × Name)
  | .let declaration next =>
      let here := match memberArgument? members declaration.value with
        | some (argument, constructor) =>
            if parameters.any fun parameter =>
                parameter.fvarId == argument && Direct.isObjectType parameter.type then
              [(argument, constructor)]
            else []
        | none => []
      here ++ memberParameters parameters members next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => memberParameters parameters members next
  | .cases cases => cases.alts.toList.flatMap (memberParameters parameters members ·.getCode)
  | _ => []

/-- The claims of `Candidate.others` for the parameters of `memberParameters` that are not in
`claimed`: each once, with the inductive type of the member's constructor and all the
constructors of that type in the order of their tags (`typeConstructors?`); a parameter whose
type has no such constructors is left out. -/
def memberClaims (parameters : Array (Param .impure)) (members : List Module.ShapedMember)
    (code : Code .impure) (claimed : List FVarId) :
    MetaM (List (FVarId × Name × List CtorInfo)) := do
  let mut claims := #[]
  for (localId, constructor) in memberParameters parameters members code do
    if claimed.contains localId || claims.any (·.1 == localId) then continue
    let some (.ctorInfo info) := (← getEnv).find? constructor | continue
    let some constructors ← typeConstructors? info.induct | continue
    claims := claims.push (localId, info.induct, constructors)
  return claims.toList

/-- The locals that the calls of `code` pass at the parameter of a shaped member of `members` with
the tree shape (`Module.ShapedMember.recursive`), each with the recursive positions of the
member, in the order of the body, through its `let`, `inc`, `dec` and `cases` nodes. -/
partial def treeArguments (members : List Module.ShapedMember) :
    Code .impure → List (FVarId × List Nat)
  | .let declaration next =>
      let here := match declaration.value with
        | .fap name arguments => Option.toList do
            let member ← members.find? (·.declaration.name == name)
            let recursive ← member.recursive
            let position ← member.declaration.params.findIdx? (·.fvarId == member.parameter)
            let .fvar argument ← arguments[position]? | none
            return (argument, recursive)
        | _ => []
      here ++ treeArguments members next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => treeArguments members next
  | .cases cases => cases.alts.toList.flatMap (treeArguments members ·.getCode)
  | _ => []

/-- `fieldReadTree context code`: `some reads` when `code` is in the grammar of
`ScalarShapedWitness`, built bottom-up: a body the search under `context` leaves without holes
(`shaped`), a `let` of a scalar or `size_t` field read (`sproj`, `uproj`) followed by such a body
(`projection`), a `let` of an object projection (`oproj`) followed by such a body with a field read
(`objectProjection`), or a `cases` whose arms are such bodies, when `objectCases` holds or its
discriminant is in `objects` (`objectTag`), or when its discriminant is the destination of a scalar
field read above it, in `bytes` (`scalarCases`); `reads` says whether a field read occurs. A
`let` of a full application of a name of `memberNames` followed by such a body is a call of a
member (`memberLet`, or `memberTail` before the `return` of its destination), whose destination
a `cases` below may be on (`scalarCases`); it counts as a field read. A `let` of a scalar literal
(`scalarLiteral`), of a natural literal below `UInt32.size` (`naturalLiteral`) or, with
`externCalls`, of a full application of a call target of `context` that is not a member
(`externCall`, whose destination a `cases` below may be on) followed by such a body is one too;
it is no field read.
`none` otherwise. -/
partial def fieldReadTree (context : Body.SearchContext) (code : Code .impure)
    (objectCases : Bool := true) (bytes : Array FVarId := #[]) (objects : Array FVarId := #[])
    (memberNames : Array Name := #[]) (externCalls : Bool := false) :
    MetaM (Option Bool) := do
  let .ok codeE := Quote.quoteCode code | return none
  let (_, holes) ← (Body.search context codeE).run #[]
  if holes.isEmpty then return some false
  match code with
  | .let declaration next =>
      match declaration.value with
      | .sproj .. =>
          return (← fieldReadTree context next objectCases (bytes.push declaration.fvarId)
            objects memberNames externCalls).map fun _ => true
      | .uproj .. =>
          return (← fieldReadTree context next objectCases bytes objects memberNames
            externCalls).map fun _ => true
      | .oproj .. =>
          return (← fieldReadTree context next objectCases bytes objects memberNames
            externCalls).filter id
      | .fap name _ =>
          if memberNames.contains name then
            return (← fieldReadTree context next objectCases (bytes.push declaration.fvarId)
              objects memberNames externCalls).map fun _ => true
          -- With `externCalls`, a call of a call target that is not a member (`externCall`),
          -- whose destination a `cases` below may be on (`scalarCases`).
          unless externCalls && context.targetNames.contains (some name) do return none
          fieldReadTree context next objectCases (bytes.push declaration.fvarId) objects
            memberNames externCalls
      | .lit literal =>
          unless isScalarLiteral literal ||
              (match literal with | .nat n => n < UInt32.size | _ => false) do return none
          fieldReadTree context next objectCases bytes objects memberNames externCalls
      | _ => return none
  | .cases cases =>
      unless objectCases || bytes.contains cases.discr || objects.contains cases.discr do
        return none
      let mut reads := false
      for alternative in cases.alts do
        let some read ← fieldReadTree context alternative.getCode objectCases bytes objects
            memberNames externCalls
          | return none
        reads := reads || read
      return some reads
  | _ => return none

/-- Whether every arm of `cases` is in the grammar of `fieldReadTree` and one of them has a
scalar or `size_t` field read. -/
def armsAfterFieldReads (context : Body.SearchContext) (cases : Cases .impure) : MetaM Bool := do
  let mut reads := false
  for alternative in cases.alts do
    let some read ← fieldReadTree context alternative.getCode | return false
    reads := reads || read
  return reads

/-- The parameter of `parameters` that the first field read (`sproj`, `uproj`, `oproj`) of a
parameter in `code` reads, in the order of its `let`s and of the arms of its `cases`; `none` when
`code` reads no field of a parameter. -/
partial def readParameter? (parameters : Array (Param .impure)) : Code .impure → Option FVarId
  | .let declaration next =>
      let objectId? := match declaration.value with
        | .sproj _ _ objectId | .uproj _ objectId | .oproj _ objectId => some objectId
        | _ => none
      match objectId? with
      | some objectId =>
          if parameters.any (·.fvarId == objectId) then some objectId
          else readParameter? parameters next
      | none => readParameter? parameters next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => readParameter? parameters next
  | .cases cases => cases.alts.findSome? (readParameter? parameters ·.getCode)
  | _ => none

/-- The candidate of the shaped route in the body `code` of a declaration with the parameters
`parameters` (see the module documentation), with the call targets `targetNames` of the search,
or, when there are none or there are shaped members `members` of the module route
(`Candidate.members`), and that search leaves a hole, those call targets followed by the functions
`headerNames` of `lean.h` with a header row (`Candidate.headerCalls`), or `none`; with the
arguments of the calls at the parameters of the members with the tree shape (`Candidate.trees`).
A body that starts with field reads may call the names `memberNames`, the members of a module that
the scalar validator checks the calls of (`fieldReadTree`). Without members and call targets, a
body that starts with a `let` and whose object `cases` are on parameters in the arms of `cases` on
the results of calls of the functions `headerNames` above them is a candidate with field reads
whose shape context claims those parameters (`Candidate.others`). -/
def candidate? (parameters : Array (Param .impure)) (code : Code .impure)
    (targetNames : Array (Option Name) := #[]) (headerNames : Array (Option Name) := #[])
    (scalarReads : Bool := false) (members : List Module.ShapedMember := [])
    (memberNames : Array Name := #[]) :
    MetaM (Option Candidate) := do
  let trees := treeArguments members code
  -- A body that starts with field reads of a parameter, whose object `cases` are on fields of
  -- parameters (`fieldClaims`): the shape context claims nothing else (`Candidate.constructors`
  -- is empty).
  if scalarReads then
    if let .let declaration _ := code then
      let objectId? := match declaration.value with
        | .sproj _ _ objectId | .uproj _ objectId | .oproj _ objectId => some objectId
        | _ => none
      if let some objectId := objectId? then
        if parameters.any (·.fvarId == objectId) then
          let unused := mkConst ``Unit.unit
          let context : Body.SearchContext :=
            { profile := unused, module := unused, P := unused, callee := unused, targetNames,
              checkNodes := false }
          let fields ← fieldClaims parameters code members
          let objects := (fields.map (·.1)).toArray
          let others ← memberClaims parameters members code []
          if (← fieldReadTree context code (objectCases := false) (objects := objects)
              (memberNames := memberNames)) == some true then
            return some
              { discriminant := objectId, constructors := [], scalarReads := true, others, fields,
                members, trees }
          -- Without call targets or with shaped members, the functions of `lean.h` with a header
          -- row after the call targets. Without shaped members, they may be called between the
          -- field reads (`externCall`): the closing of that route has the refinement of the calls
          -- of its call table, and those of the module route do not.
          if (targetNames.isEmpty || !members.isEmpty) && !headerNames.isEmpty &&
              (← fieldReadTree { context with targetNames := targetNames ++ headerNames } code
                (objectCases := false) (objects := objects) (memberNames := memberNames)
                (externCalls := members.isEmpty)) == some true then
            return some
              { discriminant := objectId, constructors := [], scalarReads := true,
                headerCalls := true, others, fields, members, trees }
    -- A body that is a `cases` on a parameter that is not of object type (a byte, lowered to a C
    -- `if` or `switch`) whose arms read fields of a parameter: the reads as above, with that
    -- parameter among the locals that a `cases` may be on (`Candidate.byteParameters`).
    if let .cases cases := code then
      if parameters.any (fun parameter =>
          parameter.fvarId == cases.discr && !Direct.isObjectType parameter.type) then
        if let some objectId := readParameter? parameters code then
          let unused := mkConst ``Unit.unit
          let context : Body.SearchContext :=
            { profile := unused, module := unused, P := unused, callee := unused, targetNames,
              checkNodes := false }
          let fields ← fieldClaims parameters code members
          let others ← memberClaims parameters members code []
          if (← fieldReadTree context code (objectCases := false) (bytes := #[cases.discr])
              (objects := (fields.map (·.1)).toArray) (memberNames := memberNames)) ==
              some true then
            return some
              { discriminant := objectId, constructors := [], scalarReads := true, others, fields,
                members, trees, byteParameters := #[cases.discr] }
  -- With shaped members, a body without the object `cases` of a candidate whose calls pass
  -- parameters to them and that the search leaves without holes: the shape context claims those
  -- parameters (`memberClaims`) and no other local.
  -- A body that returns the result of its one call is the wrapper route's, unless the call passes
  -- a local at the parameter of a member with the tree shape (`trees`), whose body calls itself,
  -- which the wrapper route does not take. When the search leaves a hole, it may call the
  -- functions `headerNames` of `lean.h` as well.
  let membersOnly : MetaM (Option Candidate) := do
    if code matches .let _ (.return _) && trees.isEmpty then return none
    -- Without members and call targets, a body with only persistent increments and decrements
    -- that starts with a `let` and whose object `cases` are on parameters of object type in the
    -- arms of `cases` on the destinations of calls of the functions `headerNames` of `lean.h`
    -- above them (`fieldReadTree` with those parameters as `objects` and `externCalls`): the
    -- shape context claims the layouts of all the constructors of the inductive type of each such
    -- parameter (`otherClaims?`) and nothing else.
    if scalarReads && members.isEmpty && targetNames.isEmpty && !headerNames.isEmpty &&
        Module.persistentCounts code then
      if let .let declaration _ := code then
        if let some others ← otherClaims? parameters declaration.fvarId #[.default code] then
          if let some (discriminant, _) := others.head? then
            let unused := mkConst ``Unit.unit
            let context : Body.SearchContext :=
              { profile := unused, module := unused, P := unused, callee := unused,
                targetNames := headerNames, checkNodes := false }
            if (← fieldReadTree context code (objectCases := false)
                (objects := (others.map (·.1)).toArray) (externCalls := true)).isSome then
              return some
                { discriminant, constructors := [], scalarReads := true, headerCalls := true,
                  others }
    let others ← memberClaims parameters members code []
    let some (discriminant, _) := others.head? | return none
    let .ok codeE := Quote.quoteCode code | return none
    let unused := mkConst ``Unit.unit
    let context : Body.SearchContext :=
      { profile := unused, module := unused, P := unused, callee := unused, targetNames,
        checkNodes := false }
    let (_, holes) ← (Body.search context codeE).run #[]
    if holes.isEmpty then
      return some { discriminant, constructors := [], others, members, trees }
    if headerNames.isEmpty then return none
    let (_, holes) ← (Body.search { context with targetNames := targetNames ++ headerNames }
      codeE).run #[]
    unless holes.isEmpty do return none
    return some
      { discriminant, constructors := [], headerCalls := true, others, members, trees }
  let some (body, scalarCases) := objectBody? parameters code | membersOnly
  let some cases := leadingCases? body | membersOnly
  let claimed ← match parameters.find? (·.fvarId == cases.discr) with
    | some parameter =>
        unless Direct.isObjectType parameter.type do return none
        pure []
    | none =>
        let some claimed := fieldPath? parameters body cases.discr | return none
        unless targetNames.isEmpty do return none
        pure claimed
  if scalarCases && !targetNames.isEmpty then return none
  let mut constructors := #[]
  let mut defaultType? := none
  let alternatives := cases.alts.toList
  if alternatives.isEmpty then return none
  match alternatives.getLast? with
  | some (.default _) =>
      -- The default arm is taken for every constructor of the inductive type without a
      -- constructor alternative, so the shape context claims the layouts of all of them, as the
      -- compiler computes them (`ctorLayouts?`).
      let named := alternatives.dropLast
      let some (.ctorAlt first _ _) := named.head? | return none
      let some (.ctorInfo constructor) := (← getEnv).find? first.name | return none
      let some all ← typeConstructors? constructor.induct | return none
      constructors := all.toArray
      for alternative in named do
        let .ctorAlt info _ _ := alternative | return none
        unless constructors.contains info do return none
      defaultType? := some constructor.induct
  | _ =>
      for alternative in alternatives do
        let .ctorAlt info _ _ := alternative | return none
        constructors := constructors.push info
  -- With field reads, an object `cases` in the arms may be on another parameter of object type,
  -- for which the shape context claims all the constructors of its type (`otherClaims?`).
  let others ← if scalarReads && claimed.isEmpty && !scalarCases &&
      (match code with | .cases _ => true | _ => false) then
      pure ((← otherClaims? parameters cases.discr cases.alts).getD [])
    else pure []
  let othersIds := (others.map (·.1)).toArray
  unless cases.alts.all (scalarCasesOnly othersIds ·.getCode) do return none
  let .ok codeE := Quote.quoteCode code | return none
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused, targetNames,
      checkNodes := false }
  let (_, holes) ← (Body.search context codeE).run #[]
  -- A body that is the object `cases` on a parameter whose arms start with field reads.
  let readsCandidate := scalarReads && !holes.isEmpty &&
    claimed.isEmpty && !scalarCases && (match code with | .cases _ => true | _ => false)
  let scalarReads ← if readsCandidate then armsAfterFieldReads context cases else pure false
  -- Without call targets, the arms may call the functions of `lean.h` with a header row.
  let scalarHeaders ← if readsCandidate && !scalarReads && targetNames.isEmpty &&
      !headerNames.isEmpty then
      armsAfterFieldReads { context with targetNames := headerNames } cases
    else pure false
  let scalarReads := scalarReads || scalarHeaders
  unless scalarReads || others.isEmpty || cases.alts.all (scalarCasesOnly #[] ·.getCode) do
    return none
  let others := if scalarReads then others else []
  let mut headerCalls := scalarHeaders
  unless holes.isEmpty || scalarReads do
    unless (targetNames.isEmpty || !members.isEmpty) && !headerNames.isEmpty && claimed.isEmpty &&
        !scalarCases do
      return none
    let (_, holes) ← (Body.search { context with targetNames := targetNames ++ headerNames }
      codeE).run #[]
    unless holes.isEmpty do return none
    headerCalls := true
  -- With shaped members, the parameters that the calls pass to them as well (`memberClaims`).
  let others := others ++
    (← memberClaims parameters members code (cases.discr :: others.map (·.1)))
  return some
    { discriminant := cases.discr, constructors := constructors.toList, defaultType?, headerCalls,
      claimed, scalarCases,
      counted := targetNames.isEmpty && !headerCalls && claimed.isEmpty && !scalarCases &&
        !Module.persistentCounts code && !scalarReads, scalarReads, others, members, trees }

/-- The object fields of each constructor of `constructors` of the inductive type `typeName`, by
their positions among the object fields of the compiler's layout of the constructor
(`getCtorLayout`, as `CtorInfo.size`), in the order of the layout, each with whether its type is an
application of `typeName`, or of the type of its tags (`tagType?`); `none` when a constructor or
its layout is missing. -/
def objectFieldsOwn (typeName : Name) (constructors : List CtorInfo) :
    MetaM (Option (List (CtorInfo × List (Nat × Bool)))) := do
  let tagged ← match (← getEnv).find? typeName with
    | some (.inductInfo typeInfo) => pure ((← tagType? typeInfo).getD typeName)
    | _ => pure typeName
  let mut entries : Array (CtorInfo × List (Nat × Bool)) := #[]
  for info in constructors do
    let some (.ctorInfo constructor) := (← getEnv).find? info.name | return none
    let some layout ← (try some <$> getCtorLayout info.name catch _ => pure none) | return none
    let ownTypes ← forallTelescopeReducing constructor.type fun binders _ =>
      (binders.extract constructor.numParams binders.size).mapM fun field => do
        let head := (← whnf (← inferType field)).getAppFn
        return head.isConstOf typeName || head.isConstOf tagged
    let mut fields : Array (Nat × Bool) := #[]
    for (field, isOwn) in layout.fieldInfo.toList.zip ownTypes.toList do
      if let .object index _ := field then fields := fields.push (index, isOwn)
    entries := entries.push (info, fields.toList)
  return some entries.toList

/-- The object-field positions of the constructors `constructors` of the inductive type
`typeName`, counted among the object fields of the compiler's layout of each constructor
(`getCtorLayout`, as `CtorInfo.size`), at which a constructor has a field whose type is an
application of `typeName`, or of the type of its tags (`tagType?`), and no constructor has an
object field of another type, in increasing order; `[]` when a constructor or its layout is
missing (`objectFieldsOwn`). -/
def recursiveFields (typeName : Name) (constructors : List CtorInfo) : MetaM (List Nat) := do
  let some entries ← objectFieldsOwn typeName constructors | return []
  let fields := entries.flatMap (·.2)
  let own := fields.filterMap fun (index, isOwn) => if isOwn then some index else none
  let other := fields.filterMap fun (index, isOwn) => if isOwn then none else some index
  return (List.range (own.foldl max 0 + 1)).filter fun index =>
    own.contains index && !other.contains index

/-- The object-field positions of each constructor of `constructors` of the inductive type
`typeName` at which it has a field whose type is an application of `typeName`, or of the type of
its tags, in increasing order, each with the constructor (`objectFieldsOwn`); `none` when a
constructor or its layout is missing. Unlike `recursiveFields`, a position counts for a
constructor whatever the other constructors have there. -/
def recursiveFieldsAt (typeName : Name) (constructors : List CtorInfo) :
    MetaM (Option (List (CtorInfo × List Nat))) := do
  let some entries ← objectFieldsOwn typeName constructors | return none
  return some (entries.map fun (info, fields) =>
    (info, ((fields.filterMap fun (index, isOwn) => if isOwn then some index else none).mergeSort
      (· ≤ ·))))

/-- The object projections (`oproj`) at the start of a body, in order, and the `cases` after
them: `some (reads, cases)` for `let y₁ := x₁.i₁; …; let yₙ := xₙ.iₙ; cases …`, `none` when the
body has another node before its first `cases`. -/
partial def leadingReads? : Code .impure → Option (List (LetDecl .impure) × Cases .impure)
  | .let declaration next =>
      match declaration.value with
      | .oproj _ _ => (leadingReads? next).map fun (reads, cases) => (declaration :: reads, cases)
      | _ => none
  | .cases cases => some ([], cases)
  | _ => none

/-- The candidate of the shaped route with self tail calls in the declaration `declaration`
(`Candidate.tailCode?`): its body is an object `cases`, after object projections
(`leadingReads?`), whose alternatives are constructor alternatives of all the constructors of its
inductive type (`typeConstructors?`), in some order, or constructor alternatives of some of them
and a default alternative at the end (`Candidate.defaultType?`), with a nonpersistent increment or
decrement (`Module.persistentCounts`) when `counts` holds and with any increments and decrements
otherwise, a self call in tail position (`SelfTail.tailCall`) and recursive positions
(`recursiveFields`); the `cases` is on a parameter of object type, or, after projections, the
first projection is of a parameter of object type and the `cases` is on one of the locals of
`Module.treeLocals` of that parameter; the search without call targets, or else with the call
targets `headerNames` (`Candidate.headerCalls`), leaves holes only at its self calls in tail
position (`Closing.selfTailCall`), in the body or, after projections, in each alternative, or
else, at `selfCalls`, the search with the call target of the declaration's own name first, then
those targets when needed, does, with the self calls in tail position as holes
(`SelfTail.tailHoles`, `Candidate.selfCalls`), at `selfTails = false` with no hole; and
the shape checker accepts the declaration (`checkModule`)
under the signature that claims, at every name, the tree shape with the layouts of the
constructors of the alternatives, of all those of the type with a default alternative, and those
positions for the parameter and for the locals of `Module.treeLocals`, and no result shape, or
else, with self tail calls and a `cases` on the parameter itself, the shape `ObjectShape.treeAt`
with the layouts of all the constructors of the type, each with its own positions
(`recursiveFieldsAt`, `Candidate.treeEntries`), for the parameter and for the locals of
`Module.treeAtLocals`. The candidate is counted (`Candidate.counted`), with
that parameter as `Candidate.discriminant` and those locals and positions as `Candidate.trees`;
`none` otherwise. At `selfTails = false` the body need not call its declaration, the type need
not have recursive positions and the search may leave no hole. -/
def tailCandidate? (declaration : Decl .impure) (counts : Bool := true)
    (headerNames : Array (Option Name) := #[]) (selfTails : Bool := true)
    (selfCalls : Bool := false) : MetaM (Option Candidate) := do
  let .code code := declaration.value | return none
  let some (reads, cases) := leadingReads? code | return none
  if counts && Module.persistentCounts code ||
      selfTails && !SelfTail.tailCall declaration.name code then
    return none
  -- The parameter of the tree shape: the discriminant, or the object of the first projection.
  let rootId := match reads.head?.map (·.value) with
    | some (.oproj _ objectId) => objectId
    | _ => cases.discr
  let some parameter := declaration.params.find? (·.fvarId == rootId) | return none
  unless Direct.isObjectType parameter.type do return none
  -- A default alternative at the end is taken for the constructors without a constructor
  -- alternative: the tree shape then has the layouts of all the constructors of the type.
  let alternatives := cases.alts.toList
  let named := match alternatives.getLast? with
    | some (.default _) => alternatives.dropLast
    | _ => alternatives
  let mut constructors := #[]
  for alternative in named do
    let .ctorAlt info _ _ := alternative | return none
    constructors := constructors.push info
  let some first := constructors[0]? | return none
  let some (.ctorInfo constructor) := (← getEnv).find? first.name | return none
  let some all ← typeConstructors? constructor.induct | return none
  let defaultType? := if named.length < alternatives.length then some constructor.induct else none
  if defaultType?.isSome then
    unless constructors.all (all.contains ·) do return none
    constructors := all.toArray
  unless all.all (constructors.contains ·) do return none
  let recursive ← recursiveFields constructor.induct all
  -- Whether the shape checker accepts the declaration when `tree` is the shape of `locals`.
  let accepted (tree : ObjectShape) (locals : List FVarId) : Bool :=
    locals.contains cases.discr && CertiLean.Simulation.Concrete.Heap.checkModule [declaration]
      ⟨fun _ localId => if locals.contains localId then some tree else none, fun _ => none⟩
  let treeLocals := rootId :: Module.treeLocals recursive [rootId] code
  -- Else, with self tail calls and a `cases` on the parameter itself, the positions of each
  -- constructor (`recursiveFieldsAt`): the shape `ObjectShape.treeAt`, under which a read inside
  -- an alternative takes the positions of its constructor (`Module.treeAtLocals`).
  let (treeEntries, locals) ← if !(selfTails && recursive.isEmpty) &&
      accepted (.tree (constructors.toList.map ConstructorLayout.ofInfo) recursive) treeLocals then
      pure ([], treeLocals)
    else
      unless selfTails && reads.isEmpty do return none
      let some entries ← recursiveFieldsAt constructor.induct all | return none
      let locals := rootId :: Module.treeAtLocals
        (entries.map fun (info, positions) => (info.cidx, positions)) [(rootId, none)] code
      unless accepted (.treeAt (entries.map fun (info, positions) => (.ofInfo info, positions)) none)
          locals do
        return none
      pure (entries, locals)
  let unused := mkConst ``Unit.unit
  let selfTail (hole : Code .impure) : Bool := match hole with
    | .let letDecl next => Closing.selfTailCall declaration.name letDecl next
    | _ => false
  -- The holes of the search at the call targets `targetNames`: in the body, or, after
  -- projections, in each alternative, which `tailWitness` searches on its own.
  let holes (targetNames : Array (Option Name)) : MetaM (Option (Array (Code .impure))) := do
    let context : Body.SearchContext :=
      { profile := unused, module := unused, P := unused, callee := unused, targetNames,
        checkNodes := false }
    let mut holes := #[]
    for searchedCode in (if reads.isEmpty then [code] else cases.alts.toList.map (·.getCode)) do
      let .ok searchedE := Quote.quoteCode searchedCode | return none
      let (searched, _) ← (Body.search context searchedE).run #[]
      holes := holes ++
        ((SelfTail.tailHoles declaration.name searched searchedCode).holes searchedCode).toArray
    return some holes
  let some plain ← holes #[] | return none
  -- Holes other than the self tail calls: the search again with the header targets.
  let mut headerCalls := !plain.all selfTail && !headerNames.isEmpty
  let some found ← if headerCalls then holes headerNames else pure (some plain) | return none
  let mut found := found
  -- Else, at `selfCalls`, the search with the declaration's own name first, then the header
  -- targets when needed.
  let outside := selfCalls && !found.all selfTail
  if outside then
    let some own ← holes #[some declaration.name] | return none
    headerCalls := !own.all selfTail && !headerNames.isEmpty
    let some withHeaders ← if headerCalls then holes (#[some declaration.name] ++ headerNames)
      else pure (some own) | return none
    found := withHeaders
  unless (!selfTails || !found.isEmpty) && found.all selfTail do return none
  return some
    { discriminant := rootId, constructors := constructors.toList, defaultType?, counted := true,
      trees := locals.map (·, recursive), tailCode? := some code, headerCalls, treeEntries,
      selfCalls := outside }

/-- The candidate of the shaped route with self tail calls in the declaration `declaration`, for
a body that need not start with an object `cases` (`tailCandidate?` takes those): the body has a
nonpersistent increment or decrement (`Module.persistentCounts`), which the self tail module
route rejects at `counted = false`, and a self call in tail position (`SelfTail.tailCall`); the
declaration has a parameter of object type; the shape checker accepts the declaration
(`checkModule`) under the signature that claims no shape at any name and no result shape; and the
search without call targets, or else with the call targets `headerNames`
(`Candidate.headerCalls`), leaves holes in the body only at its self calls in tail position
(`Closing.selfTailCall`), at least one, or else, at `selfCalls`, the search with the call target
of the declaration's own name first, then those targets when needed, does, with the self calls in
tail position as holes (`SelfTail.tailHoles`, `Candidate.selfCalls`). The candidate is counted
(`Candidate.counted`), with the first parameter of object type as `Candidate.discriminant`, no
constructors and no trees, and the witness of the whole body is `body` (`Candidate.tailBody`);
`none` otherwise. -/
def bodyTailCandidate? (declaration : Decl .impure) (headerNames : Array (Option Name) := #[])
    (selfCalls : Bool := false) : MetaM (Option Candidate) := do
  let .code code := declaration.value | return none
  if Module.persistentCounts code || !SelfTail.tailCall declaration.name code then return none
  let some parameter := declaration.params.find? (Direct.isObjectType ·.type) | return none
  unless CertiLean.Simulation.Concrete.Heap.checkModule [declaration]
      ⟨fun _ _ => none, fun _ => none⟩ do
    return none
  let unused := mkConst ``Unit.unit
  let selfTail (hole : Code .impure) : Bool := match hole with
    | .let letDecl next => Closing.selfTailCall declaration.name letDecl next
    | _ => false
  -- The holes of the search of the whole body at the call targets `targetNames`.
  let holes (targetNames : Array (Option Name)) : MetaM (Option (List (Code .impure))) := do
    let context : Body.SearchContext :=
      { profile := unused, module := unused, P := unused, callee := unused, targetNames,
        checkNodes := false }
    let .ok codeE := Quote.quoteCode code | return none
    let (searched, _) ← (Body.search context codeE).run #[]
    return some ((SelfTail.tailHoles declaration.name searched code).holes code)
  let some plain ← holes #[] | return none
  -- Holes other than the self tail calls: the search again with the header targets.
  let mut headerCalls := !plain.all selfTail && !headerNames.isEmpty
  let some found ← if headerCalls then holes headerNames else pure (some plain) | return none
  let mut found := found
  -- Else, at `selfCalls`, the search with the declaration's own name first, then the header
  -- targets when needed.
  let outside := selfCalls && !found.all selfTail
  if outside then
    let some own ← holes #[some declaration.name] | return none
    headerCalls := !own.all selfTail && !headerNames.isEmpty
    let some withHeaders ← if headerCalls then holes (#[some declaration.name] ++ headerNames)
      else pure (some own) | return none
    found := withHeaders
  unless !found.isEmpty && found.all selfTail do return none
  return some
    { discriminant := parameter.fvarId, constructors := [], counted := true,
      tailCode? := some code, tailBody := true, headerCalls, selfCalls := outside }

/-- The counted member for the declaration `declaration`: when its body is a candidate of
`tailCandidate?`, the member with the tree shape with the layouts of the constructors of that
candidate, in its order, and its recursive positions, with `tail`; `none` otherwise, also when the
candidate has the shape `ObjectShape.treeAt` (`Candidate.treeEntries`), which a member does not
claim. -/
def countedMember? (declaration : Decl .impure) : MetaM (Option Module.ShapedMember) := do
  let some candidate ← tailCandidate? declaration | return none
  unless candidate.treeEntries.isEmpty do return none
  let some first := candidate.constructors.head? | return none
  let some (.ctorInfo info) := (← getEnv).find? first.name | return none
  let some all ← typeConstructors? info.induct | return none
  let recursive ← recursiveFields info.induct all
  return some
    { declaration, parameter := candidate.discriminant, typeName := info.induct,
      constructors := candidate.constructors, recursive := some recursive, tail := true }

/-- The shaped member of the module route (`Module.ShapedMember`) for the declaration
`declaration` with the body `code`, at the call targets `targetNames`: when every increment and
decrement of the body is persistent (`Module.persistentCounts`) and the body is a candidate of
`candidate?` whose object `cases` is on a parameter, with constructors, not in an arm of a `cases`
on a byte, without field reads, calls of `lean.h` other than those among `targetNames`
(`Candidate.headerCalls`) or claims of other parameters; `none` otherwise. When the body calls the
declaration itself on a local of an object field of the parameter at a position of
`recursiveFields` (`Module.treeLocals`), the member has the tree shape with the layouts of all the
constructors of the type (`typeConstructors?`) and those positions. When the body calls the
declaration itself in tail position (`SelfTail.tailCall`), the member has `tail`. -/
def memberShape? (declaration : Decl .impure) (code : Code .impure)
    (targetNames : Array (Option Name)) : MetaM (Option Module.ShapedMember) := do
  unless Module.persistentCounts code do return none
  let some candidate ← candidate? declaration.params code targetNames | return none
  if candidate.field || candidate.headerCalls || candidate.counted || candidate.scalarReads ||
      !candidate.others.isEmpty then
    return none
  let some first := candidate.constructors.head? | return none
  let some (.ctorInfo info) := (← getEnv).find? first.name | return none
  let member : Module.ShapedMember :=
    { declaration, parameter := candidate.discriminant, typeName := info.induct,
      constructors := candidate.constructors, tail := SelfTail.tailCall declaration.name code }
  let some all ← typeConstructors? info.induct | return some member
  let recursive ← recursiveFields info.induct all
  if recursive.isEmpty then return some member
  let tree := { member with constructors := all, recursive := some recursive }
  let fields := Module.treeLocals recursive [candidate.discriminant] code
  if (treeArguments [tree] code).any (fields.contains ·.1) then return some tree
  return some member

/-- The candidate of the shaped route for the declaration `declaration` whose body calls the
declaration itself (`Module.codeCalls`) (`Candidate.selfModule`), in the module of the
declaration with the other definitions `callees` that it reaches, in their order, and the shaped
members `members` among them (`moduleTargets`; both empty when it reaches no other definition):
the body is a shaped member at the call targets of its own name, then `callees`, then the
functions `headerNames` of `lean.h` with a header row (`memberShape?`), the call table of the
module linked with the header targets of the C file (`Module.shapedMembers`), certified with
`Module.ShapedMember.tail`, so the shaped validator at `tails = true` takes its self calls in tail
position as holes and its other self calls as calls of the member. The candidate has the object
`cases` of the member, and that member before `members`; `none` otherwise. -/
def selfCandidate? (declaration : Decl .impure) (headerNames : Array (Option Name) := #[])
    (callees : Array (Option Name) := #[]) (members : List Module.ShapedMember := []) :
    MetaM (Option Candidate) := do
  let .code code := declaration.value | return none
  unless (Module.codeCalls code).contains declaration.name do return none
  let some member ← memberShape? declaration code
      (#[some declaration.name] ++ callees ++ headerNames)
    | return none
  return some
    { discriminant := member.parameter, constructors := member.constructors,
      members := { member with tail := true } :: members, selfModule := true }

/-- On the module route of `f` in `evaluation`, the call targets of the search of a candidate:
the other definitions that `f` reaches (`Module.memberBodies?`), whose increments and decrements
are persistent (`f` is not one of them), when the search with them as call targets leaves no hole
in their bodies, else none; with the members among them whose bodies `memberShape?` takes at
those call targets. When that search leaves a hole, the members' call targets are those
definitions followed by the functions of `lean.h` with a header row (`Calls.lineHeaders`), as in
the module linked with the header targets of the C file (`Module.shapedMembers`): the search with
them must leave no hole and some member must be shaped. -/
def moduleTargets (evaluation : Evaluation) (f : Name) :
    MetaM (Array (Option Name) × List Module.ShapedMember) := do
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return (#[], [])
  let some (targetNames, bodies) := Module.memberBodies? evaluation index | return (#[], [])
  let callees := targetNames.extract 1 targetNames.size
  unless bodies.all Module.persistentCounts do return (#[], [])
  let plain ← Module.holeFree callees bodies
  let memberTargets ← if plain then pure callees else do
    let headerNames := ((← Calls.lineHeaders evaluation index (mkConst ``Unit.unit)).map
      fun header => some header.row.function).toArray
    pure (callees ++ headerNames)
  unless plain || (memberTargets.size > callees.size &&
      (← Module.holeFree memberTargets bodies)) do
    return (#[], [])
  let mut members := #[]
  for definition in evaluation.definitions do
    unless callees.contains (some definition.declaration.name) do continue
    let .code code := definition.declaration.value | continue
    if let some member ← memberShape? definition.declaration code memberTargets then
      members := members.push member
  if !plain && members.isEmpty then return (#[], [])
  return (callees, members.toList)

/-- The candidate `candidate` of the body `code` on the module route at the call targets
`targetNames` (`moduleTargets`), made counted (`Candidate.counted`) when there is a call target, an
increment or a decrement of the body is not persistent (`Module.persistentCounts`), which
`BodyModule.validateShaped` rejects, and the candidate has its object `cases` on a parameter, not in
an arm of a `cases` on a byte, and no header calls, field reads, claims of other parameters or
locals, self call or shaped member with the tree shape or a self tail call: the route then
certifies the body and the bodies of all the members with the counted validator
(`Module.MemberShapes.counted`); else `candidate`. The route flags ask it only for a body that the
covered route for a body that begins with object `cases` does not take. -/
def Candidate.countedModule (candidate : Candidate) (code : Code .impure)
    (targetNames : Array (Option Name)) : Candidate :=
  if !targetNames.isEmpty && !Module.persistentCounts code && !candidate.constructors.isEmpty &&
      !candidate.headerCalls && candidate.claimed.isEmpty && !candidate.scalarCases &&
      !candidate.scalarReads && candidate.others.isEmpty && candidate.fields.isEmpty &&
      candidate.trees.isEmpty && !candidate.selfModule && candidate.tailCode?.isNone &&
      !candidate.countedMembers && candidate.objectShapes.isEmpty &&
      candidate.treeEntries.isEmpty &&
      candidate.members.all (fun member => member.recursive.isNone && !member.tail) then
    { candidate with counted := true }
  else candidate

/-- The candidate with field reads of the body `code` of `f` with the parameters `parameters`,
whose members are counted (`Candidate.countedMembers`): each definition that `f` reaches
(`Module.memberBodies?`) is a counted member (`countedMember?`), and the body is a candidate of
`candidate?` with field reads at those members, whose calls of them are member nodes
(`memberNames`), without calls of `lean.h`; `none` otherwise. -/
def countedCandidate? (evaluation : Evaluation) (f : Name) (parameters : Array (Param .impure))
    (code : Code .impure) : MetaM (Option Candidate) := do
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some (targetNames, _) := Module.memberBodies? evaluation index
    | return none
  let callees := targetNames.extract 1 targetNames.size
  if callees.isEmpty then return none
  let mut members := #[]
  for callee in callees do
    let some name := callee | return none
    let some definition := evaluation.definitions.find? (·.declaration.name == name)
      | return none
    let some member ← countedMember? definition.declaration
      | return none
    members := members.push member
  let some candidate ← candidate? parameters code callees #[] (scalarReads := true) members.toList
      (memberNames := members.map (·.declaration.name))
    | return none
  unless candidate.scalarReads && !candidate.headerCalls && !candidate.field do return none
  return some { candidate with countedMembers := true }

/-- The calls of members of a body with field reads: the module `P` that the closing theorem
`Closing.Input.scalarShapedCallRefines_of_memberCalls` is at, the names of the members that the
body calls, at their positions in the call table of the calls of members, and the calls of members
(`MemberCalls`, or none) from the inline-closure proof of the input, the claim context and the type
of the premise. -/
structure MemberRoute where
  /-- The module of the closing theorem. -/
  P : Expr
  /-- The names of the callees, in the order of the call table. -/
  names : Array Name
  /-- The calls of members, from the inline-closure proof, the claim context and the premise type. -/
  memberCalls : Expr → Expr → Expr → MetaM Expr
  /-- The module, in the docstrings. -/
  text : String
  /-- Whether the members are counted (`Candidate.countedMembers`): the closing theorem is
  `Closing.Input.scalarShapedCallRefinesWith_of_memberCalls` at `counted = true`. -/
  counted : Bool := false
  /-- The theorems that certify the members and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat) := #[]

/-- The data of the route for `f`. The constants `input`, `ready`, `program`, `function`,
`declaration` and `code` under `f.certified` exist, `input` is evaluated with the inline-closure
header, and `ready` is the `LineCalleeReady` of `input` when `line` holds and its `CalleeReady`
otherwise. -/
structure Context where
  /-- The declaration. -/
  f : Name
  /-- Whether the body is on the line route. -/
  line : Bool
  /-- The object `cases` of the body. -/
  candidate : Candidate
  /-- `f.certified.input`. -/
  inputE : Expr
  /-- `f.certified.function`. -/
  functionE : Expr
  /-- `f.certified.declaration`. -/
  declarationE : Expr
  /-- `f.certified.code`. -/
  codeE : Expr
  /-- `f.certified.ready`. -/
  readyName : Name
  /-- `f.certified.refines`. -/
  refinesName : Name
  /-- On the module route, the callees of `f` (`Module.shapedMembers`) from the input of `f`, its
  inline-closure proof and the shaped members (`Candidate.members`); `none` for a call-free
  body. -/
  module? : Option (Expr → Expr → Module.MemberShapes → TermElabM Module.ShapedMembers) := none
  /-- The namespace of the constants of the route; `none` for `f.certified`. The wrapper route
  (`Wrapper.certify?`) certifies its callee `g` under `f.certified.callee.g`. -/
  ns? : Option Name := none
  /-- For a candidate with header calls (`Candidate.headerCalls`), the names of the functions of
  `lean.h` with a header row, their call targets over a program, a function map and the distinct
  definition names of the program, and the links `f.certified.links` with the proof that each is
  linked to its row or its narrow conversion (`Header.ExternLink`). -/
  headerNames : Array (Option Name) := #[]
  headerTargets : Expr → Expr → Expr → List Expr := fun _ _ _ => []
  links? : Option (Expr × Expr) := none
  /-- For a candidate with field reads at a module of members (`MemberRoute`), the closing theorem
  `Closing.Input.scalarShapedCallRefines_of_memberCalls` and the member nodes of the witness;
  `none` otherwise. -/
  memberRoute? : Option MemberRoute := none

/-- The theorems of the route and the kernel's heartbeats of each. -/
structure Outcome where
  /-- `f.certified.shapes`. -/
  shapesName : Name
  /-- The short form of the witness. -/
  witness : String
  /-- The theorems the route adds and the kernel's heartbeats of each. -/
  theorems : Array (Name × Nat)
  /-- `f.certified.claims` for a `cases` on a field of a parameter (`Candidate.claimed`). -/
  claimsName? : Option Name := none
  /-- Whether `f.certified.refines` is `CountedShapedCallRefines` (`Candidate.counted`). -/
  counted : Bool := false
  /-- Whether `f.certified.refines` is `ScalarShapedCallRefines` (`Candidate.scalarReads`). -/
  scalarReads : Bool := false
  /-- `f.certified.typed`, the typed claim of `f.certified.refines` (`typedClaim?`), with the type
  context `f.certified.types`; `none` when the route does not state it. -/
  typed? : Option (Name × Name) := none

/-- The reason the shaped route states no `total`, with the premises of its principal claim:
`f.certified.typed` with `typedPremises` (and the parameter claims, the scalar heap relation or the
counts of the claim) when the route states it, otherwise `refinesName` with the
premises of its form (`scalarPremises`, `countedPremises`, `fieldPremises` or `premises`). -/
def Outcome.totalReason (outcome : Outcome) (refinesName : Name) : String :=
  let (name, stated) := match outcome.typed? with
    | some (typedName, typesName) =>
      let entry := typedPremises typesName
      let entry := if outcome.scalarReads then
          s!"{entry}; {claimedPremise? outcome.claimsName?}; {scalarHeapPremise}"
        else match outcome.claimsName? with
          | some claimsName => s!"{entry}; {claimedPremise claimsName}"
          | none => entry
      (typedName, if outcome.counted then s!"{entry}; {Counted.premise}" else entry)
    | none =>
      if outcome.scalarReads then
        (refinesName, scalarPremises outcome.shapesName outcome.claimsName?)
      else if outcome.counted then (refinesName, countedPremises outcome.shapesName)
      else match outcome.claimsName? with
        | some claimsName => (refinesName, fieldPremises outcome.shapesName claimsName)
        | none => (refinesName, premises outcome.shapesName)
  s!"the shaped route states no total; {name} has the premises {stated}"

/-- The witness `body w` of `ShapedWitness` of the body `code`, with its short form, for the
witness `w` of `Body.search` under `search`; `none` when the search leaves a hole. -/
def bodyWitness (search : Body.SearchContext) (code : Expr) : MetaM (Option (Expr × Format)) := do
  let (witness, holes) ← (Body.search search code).run #[]
  unless holes.isEmpty do return none
  return some (mkApp (mkConst ``ShapedWitness.body) (← Body.witnessExpr witness),
    "body (" ++ Body.witnessFormat witness ++ ")")

/-- The witness of `ShapedWitness` of the body `code`, with its short form: `value` for a `let`,
`rc` for an `inc` or a `dec`, then `objectTag` on the `cases`, whose arms are the witnesses of
`Body.search` under `search`; `none` when the search leaves a hole in an arm or the body has
another node. With the discriminant `objectId` of the object `cases` (`objectDiscriminant?`), a
`cases` on another local is a `cases` on a byte, whose arms have the witness of `shapedWitness`
or, when there is none, of `Body.search`. -/
partial def shapedWitness (search : Body.SearchContext) (code : Expr)
    (objectDiscriminant? : Option FVarId := none) : MetaM (Option (Expr × Format)) := do
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.let, #[_, _, next]) =>
      let some (witness, text) ← shapedWitness search next objectDiscriminant? | return none
      return some (mkApp (mkConst ``ShapedWitness.value) witness, "value (" ++ text ++ ")")
  | (``Code.inc, #[_, _, _, _, _, next, _]) | (``Code.dec, #[_, _, _, _, _, _, next, _]) =>
      let some (witness, text) ← shapedWitness search next objectDiscriminant? | return none
      return some (mkApp (mkConst ``ShapedWitness.rc) witness, "rc (" ++ text ++ ")")
  | (``Code.cases, #[_, cases]) =>
      let cases ← Body.kernelWhnf cases
      let #[_, _, _, discriminant, alternatives] := cases.getAppArgs | return none
      let alternatives ← Body.listElements (← mkAppM ``Array.toList #[alternatives])
      let byte ← match objectDiscriminant? with
        | some objectId => do
            let objectE := mkApp (mkConst ``FVarId.mk) (toExpr objectId.name)
            pure !(← isDefEq discriminant objectE)
        | none => pure false
      let mut arms := #[]
      let mut texts := #[]
      for alternative in alternatives do
        let armCode ← mkAppM ``Alt.getCode #[alternative]
        if byte then
          if let some (witness, text) ← shapedWitness search armCode objectDiscriminant? then
            arms := arms.push witness
            texts := texts.push text
            continue
        let some (witness, text) ← bodyWitness search armCode | return none
        arms := arms.push witness
        texts := texts.push text
      return some (mkApp (mkConst ``ShapedWitness.objectTag)
          (← mkListLit (mkConst ``ShapedWitness) arms.toList),
        "objectTag [" ++ Format.joinSep texts.toList ", " ++ "]")
  | _ => return none

/-- The witness of `ShapedWitness` of the body `code` of the member `current` with self calls in
tail position, with its short form: `value` for a `let` (an object projection, which
`checkFieldProjection` takes), `rc` for an `inc` or a `dec`, then `objectTag` on the `cases`,
whose arms are `body w` with the witness `w` of `Body.search` under `search` with a `hole` at each
self call of `current` in tail position (`SelfTail.tailHoles`), which `BodyProfile.checkSelfTails`
certifies, or, for an arm with object projections and then a `cases` on one of its reads
(`leadingReads?`) or on one of the locals `objects`, the witness of that arm again; `none` when the
body has another node. -/
partial def tailWitnessAt (objects : List FVarId) (search : Body.SearchContext) (current : Name) :
    Code .impure → MetaM (Option (Expr × Format))
  | .let _ next => do
      let some (witness, text) ← tailWitnessAt objects search current next | return none
      return some (mkApp (mkConst ``ShapedWitness.value) witness, "value (" ++ text ++ ")")
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => do
      let some (witness, text) ← tailWitnessAt objects search current next | return none
      return some (mkApp (mkConst ``ShapedWitness.rc) witness, "rc (" ++ text ++ ")")
  | .cases cases => do
      let mut arms := #[]
      let mut texts := #[]
      for alternative in cases.alts do
        let armCode := alternative.getCode
        -- An alternative with object projections and then a `cases` on one of its reads or on
        -- one of `objects` has its own `value` and `objectTag` nodes.
        if let some (reads, inner) := leadingReads? armCode then
          if reads.any (·.fvarId == inner.discr) || objects.contains inner.discr then
            let some (witness, text) ← tailWitnessAt objects search current armCode | return none
            arms := arms.push witness
            texts := texts.push text
            continue
        let .ok armE := Quote.quoteCode armCode | return none
        let (searched, _) ← (Body.search search armE).run #[]
        let witness := SelfTail.tailHoles current searched armCode
        arms := arms.push (mkApp (mkConst ``ShapedWitness.body) (← Body.witnessExpr witness))
        texts := texts.push ("body (" ++ Body.witnessFormat witness ++ ")")
      return some (mkApp (mkConst ``ShapedWitness.objectTag)
          (← mkListLit (mkConst ``ShapedWitness) arms.toList),
        "objectTag [" ++ Format.joinSep texts.toList ", " ++ "]")
  | _ => return none

/-- `tailWitnessAt` without such locals: an arm's `cases` has its own nodes only on one of the
arm's reads. -/
def tailWitness (search : Body.SearchContext) (current : Name) (code : Code .impure) :
    MetaM (Option (Expr × Format)) :=
  tailWitnessAt [] search current code

/-- The witness `body w` of the whole body `code` of the member `current` with self calls in tail
position (`Candidate.tailBody`), with its short form: `w` is the witness of `Body.search` under
`search` with a `hole` at each self call of `current` in tail position (`SelfTail.tailHoles`),
which `BodyProfile.checkSelfTails` certifies; `none` when the body has no quotation. -/
def tailBodyWitness (search : Body.SearchContext) (current : Name) (code : Code .impure) :
    MetaM (Option (Expr × Format)) := do
  let .ok codeE := Quote.quoteCode code | return none
  let (searched, _) ← (Body.search search codeE).run #[]
  let witness := SelfTail.tailHoles current searched code
  return some (mkApp (mkConst ``ShapedWitness.body) (← Body.witnessExpr witness),
    "body (" ++ Body.witnessFormat witness ++ ")")

/-- The witness of `ScalarShapedWitness` of the body `code`, a `cases`, with its short form, in
the grammar of `fieldReadTree`: `shaped (body w)` with the witness `w` of `Body.search` under
`search` where the search leaves no hole, else `projection` at a `let` of a scalar or `size_t`
field read, `objectProjection` at a `let` of an object projection, `memberTail k` at a `let` of a
full application of the member `members[k]` followed by the `return` of its destination,
`memberLet k` at another such `let`, `externCall k` at a `let` of a full application of the call
target `search.targetNames[k]` that is not a member, `naturalLiteral` at a `let` of a natural
literal, `scalarLiteral` at a `let` of another literal,
`scalarCases` at a `cases` on the destination of a scalar field read, a call of a member or a call
of a call target above it, or on one of the quoted parameters `parameters`, and `objectTag` at
another `cases`; `none` when neither applies. -/
def scalarWitness (search : Body.SearchContext) (code : Expr) (members : Array Name := #[])
    (parameters : Array Expr := #[]) :
    MetaM (Option (Expr × Format)) := do
  let witnessType := mkConst ``ScalarShapedWitness
  let rec go : Nat → Array Expr → Expr → MetaM (Option (Expr × Format))
    | fuel + 1, bytes, code => do
      let (witness, holes) ← (Body.search search code).run #[]
      if holes.isEmpty then
        return some (mkApp (mkConst ``ScalarShapedWitness.shaped)
            (mkApp (mkConst ``ShapedWitness.body) (← Body.witnessExpr witness)),
          "shaped (body (" ++ Body.witnessFormat witness ++ "))")
      let head ← Body.kernelWhnf code
      match head.getAppFnArgs with
      | (``Code.let, #[_, declaration, next]) =>
          let declaration ← Body.kernelWhnf declaration
          let value ← Body.kernelWhnf declaration.getAppArgs.back!
          if let (``LetValue.fap, #[_, nameE, _, _]) := value.getAppFnArgs then
            if let some index ← members.findIdxM? (isDefEq nameE <| toExpr ·) then
              let destination := declaration.getAppArgs[1]!
              if let (``Code.return, #[_, result]) := (← Body.kernelWhnf next).getAppFnArgs then
                if ← isDefEq result destination then
                  return some (mkApp (mkConst ``ScalarShapedWitness.memberTail) (mkNatLit index),
                    f!"memberTail {index}")
              let some (witness, text) ← go fuel (bytes.push destination) next | return none
              return some (mkApp2 (mkConst ``ScalarShapedWitness.memberLet) (mkNatLit index)
                witness, f!"memberLet {index} (" ++ text ++ ")")
            -- A call of the call target `targetNames[index]` that is not a member, whose
            -- destination a `cases` below may be on.
            if let some name ← Body.decodeName nameE then
              if let some index := search.targetNames.findIdx? (· == some name) then
                let some (witness, text) ← go fuel (bytes.push declaration.getAppArgs[1]!) next
                  | return none
                return some (mkApp2 (mkConst ``ScalarShapedWitness.externCall) (mkNatLit index)
                  witness, f!"externCall {index} (" ++ text ++ ")")
          if value.getAppFn.isConstOf ``LetValue.lit then
            let some (witness, text) ← go fuel bytes next | return none
            if (← Body.kernelWhnf value.getAppArgs.back!).getAppFn.isConstOf ``LitValue.nat then
              return some (mkApp (mkConst ``ScalarShapedWitness.naturalLiteral) witness,
                "naturalLiteral (" ++ text ++ ")")
            return some (mkApp (mkConst ``ScalarShapedWitness.scalarLiteral) witness,
              "scalarLiteral (" ++ text ++ ")")
          let sproj := value.getAppFn.isConstOf ``LetValue.sproj
          let bytes := if sproj then bytes.push declaration.getAppArgs[1]! else bytes
          let some (node, nodeText) :=
              if sproj ||
                  value.getAppFn.isConstOf ``LetValue.uproj then
                some (``ScalarShapedWitness.projection, "projection")
              else if value.getAppFn.isConstOf ``LetValue.oproj then
                some (``ScalarShapedWitness.objectProjection, "objectProjection")
              else none
            | return none
          let some (witness, text) ← go fuel bytes next | return none
          return some (mkApp (mkConst node) witness, nodeText ++ " (" ++ text ++ ")")
      | (``Code.cases, #[_, cases]) =>
          let cases ← Body.kernelWhnf cases
          let #[_, _, _, discriminant, alternatives] := cases.getAppArgs | return none
          let alternatives ← Body.listElements (← mkAppM ``Array.toList #[alternatives])
          let mut arms := #[]
          let mut texts := #[]
          for alternative in alternatives do
            let some (witness, text) ← go fuel bytes (← mkAppM ``Alt.getCode #[alternative])
              | return none
            arms := arms.push witness
            texts := texts.push text
          let byte ← (parameters ++ bytes).anyM (isDefEq discriminant ·)
          let (node, nodeText) := if byte then (``ScalarShapedWitness.scalarCases, "scalarCases")
            else (``ScalarShapedWitness.objectTag, "objectTag")
          return some (mkApp (mkConst node) (← mkListLit witnessType arms.toList),
            nodeText ++ " [" ++ Format.joinSep texts.toList ", " ++ "]")
      | _ => return none
    | 0, _, _ => return none
  go 64 #[] code

/-- The statement `claim ∧ ∀ b, T.ctorIdx b ∈ layouts.map ConstructorLayout.tag` for the
inductive type `typeName` with the tag function of `T` (`tagType?`), at universe 0, with the name
of `T` and its proof: `rfl` for `claim`, then `cases` on the value. It is the proof that `layouts`
cover the constructors of the type. -/
def constructorsCover (typeName : Name) (claimE layouts : Expr) :
    TermElabM (Name × Expr × Expr) := do
  let tagsE ← mkAppM ``List.map #[mkConst ``ConstructorLayout.tag, layouts]
  let some (.inductInfo typeInfo) := (← getEnv).find? typeName |
    throwError "shaped: {typeName} is not an inductive type"
  let some tagName ← tagType? typeInfo |
    throwError "shaped: {typeName} has no tag function `ctorIdx`"
  let ctorIdxInfo ← getConstInfo (tagName ++ `ctorIdx)
  let ctorIdxE := mkConst ctorIdxInfo.name (ctorIdxInfo.levelParams.map fun _ => Level.zero)
  let coverE ← forallTelescopeReducing (← inferType ctorIdxE) fun binders _ => do
    mkForallFVars binders (← mkAppM ``Membership.mem #[tagsE, mkAppN ctorIdxE binders])
  let statement ← mkAppM ``And #[claimE, coverE]
  let proof ← Term.withoutErrToSorry do
    let proof ← Term.elabTermEnsuringType (← `(by
      refine ⟨rfl, ?_⟩
      intros
      rename_i value
      cases value <;> exact List.mem_of_elem_eq_true rfl)) (some statement)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars proof
  if proof.hasSorry || proof.hasMVar then
    throwError "shaped: no proof that the layouts cover the constructors of {typeName}"
  return (tagName, statement, proof)

/-- The parameters for the type context of the typed claim of a candidate (`typedClaim?`): its
discriminant when its object `cases` is on a parameter (`Candidate.claimed` is empty), and the
parameters of `Candidate.others`, each once, with its inductive type and the layouts of all the
constructors of that type in the order of their tags (`typeConstructors?`, `Module.layoutsE`);
`none` when one of them has no such constructors or is of a type that the runtime represents in
its own way (`Lean.Compiler.LCNF.isRuntimeBuiltinType`). -/
def typedParameters? (candidate : Candidate) : MetaM (Option (List (FVarId × Name × Expr))) := do
  let mut entries := candidate.others.map fun (localId, typeName, _) => (localId, typeName)
  if candidate.claimed.isEmpty then
    if let some first := candidate.constructors.head? then
      let some (.ctorInfo info) := (← getEnv).find? first.name | return none
      entries := (candidate.discriminant, candidate.defaultType?.getD info.induct) :: entries
  let mut typed : Array (FVarId × Name × Expr) := #[]
  for (localId, typeName) in entries do
    if typed.any (·.1 == localId) then continue
    if isRuntimeBuiltinType typeName then return none
    let some constructors ← typeConstructors? typeName | return none
    typed := typed.push (localId, typeName, ← Module.layoutsE constructors)
  return some typed.toList

/-- The typed claim of the shaped route for `f` under the namespace `ns`, from its claim
`refinesName : refinesType`, `ShapedCallRefines`, `ShapedModuleCallRefines`, their counted forms,
`FieldShapedCallRefines`, `ScalarShapedCallRefines` or `ScalarShapedCallRefinesWith` at the shape
context of its arguments, at the parameters `typed` of `typedParameters?`. It adds `ns.types`, the
type context of their layouts (`TypeContext`); for each of them `ns.types_constructors_<i>`: the
type context gives it those layouts, and they cover the tags of its type (`constructorsCover`);
`ns.types_covers`: `TypeContext.Covers` of the type context, the shape context and the parameters of
`declarationE` is `true`, by one kernel evaluation; and `ns.typed`, `ShapedCallRefines.typed`,
`ShapedModuleCallRefines.typed`, `CountedShapedCallRefines.typed`,
`CountedShapedModuleCallRefines.typed`, `FieldShapedCallRefines.typed` or
`ScalarShapedCallRefinesWith.typed` of the claim. Its result: the names of `ns.typed` and `ns.types`
and the theorems with the kernel's heartbeats of each; `none`, with the environment restored, when
one of them fails. -/
def typedClaim? (hooks : Module.Hooks) (f ns refinesName : Name) (refinesType declarationE : Expr)
    (typed : List (FVarId × Name × Expr)) :
    TermElabM (Option (Name × Name × Array (Name × Nat))) := do
  let env ← getEnv
  try
    let fn := refinesType.getAppFn
    -- `ScalarShapedCallRefines` is `ScalarShapedCallRefinesWith` at `counted = false`.
    let arguments := if fn.isConstOf ``ScalarShapedCallRefines then
        refinesType.getAppArgs.insertIdxIfInBounds 6 (mkConst ``Bool.false)
      else refinesType.getAppArgs
    let counted := fn.isConstOf ``CountedShapedCallRefines ||
      fn.isConstOf ``CountedShapedModuleCallRefines
    let scalar := fn.isConstOf ``ScalarShapedCallRefines ||
      fn.isConstOf ``ScalarShapedCallRefinesWith
    let (theoremName, typedHead, runText) :=
      if counted then
        let run := "`CountedClightCallRun` at headroom `0` from every caller memory with \
          `CountsReady 0`"
        if arguments.size == 8 then
          (``CountedShapedCallRefines.typed, "CountedTypedCallRefines", run)
        else (``CountedShapedModuleCallRefines.typed, "CountedTypedModuleCallRefines", run)
      else if scalar then
        (``ScalarShapedCallRefinesWith.typed, "ScalarTypedCallRefinesWith",
          "`ReadyCallRun` at `ScalarCallReady` from every caller memory with `ScalarHeapReady`")
      else if fn.isConstOf ``FieldShapedCallRefines then
        (``FieldShapedCallRefines.typed, "FieldTypedCallRefines", "`ClightCallRun`")
      else if arguments.size == 8 then
        (``ShapedCallRefines.typed, "TypedModuleCallRefines", "`ClightCallRun`")
      else (``ShapedModuleCallRefines.typed, "TypedModuleCallRefines", "`ClightCallRun`")
    let typesName := ns ++ `types
    let layoutsType ← mkAppM ``List #[mkConst ``ConstructorLayout]
    hooks.addDefinition typesName (mkConst ``TypeContext)
      (← Module.shapeContextE (typed.map fun (localId, _, layouts) => (localId, layouts))
        layoutsType)
      s!"The type context of the typed claim for `{f}`: the parameters {typed.map (·.1.name)} \
        have the layouts of all the constructors of their inductive types {typed.map (·.2.1)}, \
        in the order of their tags; no other local has layouts."
    let mut theorems : Array (Name × Nat) := #[]
    for ((localId, typeName, layouts), position) in typed.zip (List.range typed.length) do
      let localE := mkApp (mkConst ``FVarId.mk) (toExpr localId.name)
      let claimE ← mkEq (mkApp (mkConst typesName) localE) (← mkAppM ``Option.some #[layouts])
      let (tagName, statement, proof) ← constructorsCover typeName claimE layouts
      let name := ns ++ Name.mkSimple s!"types_constructors_{position + 1}"
      let heartbeats ← hooks.addTheorem name statement proof
        s!"The type context `{typesName}` gives the parameter `{localId.name}` the layouts of \
          all the constructors of `{typeName}`, and the tag `{tagName}.ctorIdx` of every value \
          of `{tagName}`, with its universe parameters at 0, is the tag of one of them."
      theorems := theorems.push (name, heartbeats)
    let parametersE ← mkAppM ``Array.toList
      #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[declarationE]]]
    let coversName := ns ++ `types_covers
    let coversType ← mkEq
      (mkApp3 (mkConst ``TypeContext.Covers) (mkConst typesName) arguments[4]! parametersE)
      (mkConst ``Bool.true)
    let covers ← hooks.addTheorem coversName coversType
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The type context `{typesName}` covers the shape context of the claim \
        `{refinesName}` at the parameters of `{ns ++ `declaration}`: every parameter with a \
        shape has the constructor shape, and the type context gives it layouts, each of which \
        the shape claims, with a tag below `UInt32.size` (`TypeContext.Covers`), by one kernel \
        evaluation."
    let typedName := ns ++ `typed
    let typedValue := mkAppN (mkConst theoremName)
      (arguments ++ #[mkConst typesName, mkConst coversName, mkConst refinesName])
    let typedType ← instantiateMVars (← inferType typedValue)
    let heartbeats ← hooks.addTheorem typedName typedType typedValue
      s!"The typed claim of `{f}` (`{typedHead}`, claim level 1): every terminating \
        run of the body `{ns ++ `code}` from arguments of the parameter types, those of the \
        parameters of `{typesName}` values of constructors of their inductive types \
        (`ParametersRepresent`), is a {runText} of `{ns ++ `function}` whose result has \
        the generated type of the declaration's result type (`{theoremName}` of \
        `{refinesName}` on `{coversName}`)."
    return some (typedName, typesName, theorems ++ #[(coversName, covers), (typedName, heartbeats)])
  catch error =>
    trace[Meta.debug] "shaped: {f}: the typed claim: {error.toMessageData}"
    setEnv env
    return none

/-- The shaped route for `f` (see the module documentation): `some` with the theorems it adds, or
`none`, with the environment restored, when it does not take the body. -/
def certify? (hooks : Module.Hooks) (context : Context) : TermElabM (Option Outcome) := do
  let env ← getEnv
  try
    let ns := context.ns?.getD (context.f ++ `certified)
    let inputE := context.inputE
    let inlineName := ns ++ `inline_closure
    let inlineType ← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE)
      (mkConst ``Bool.true)
    let inline ← hooks.addTheorem inlineName inlineType
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure \
        header (`Config.lp64InlineClosure`)."
    let shapesName := ns ++ `shapes
    let shapeType := mkConst ``ObjectShape
    let layoutsE ← Module.layoutsE context.candidate.constructors
    let others := context.candidate.others
    let otherLayouts ← others.mapM fun (_, _, constructors) => Module.layoutsE constructors
    let fields := context.candidate.fields
    let fieldLayouts ← fields.mapM fun (_, _, constructors, _) => Module.layoutsE constructors
    let constructorShape (layouts : Expr) := mkApp (mkConst ``ObjectShape.constructor) layouts
    -- A local that a call passes at the parameter of a member with the tree shape
    -- (`Candidate.trees`), a field among them, has the tree shape with its layouts and the
    -- member's positions.
    let trees := context.candidate.trees
    let shapeOf (localId : FVarId) (layouts : Expr) : MetaM Expr := do
      match trees.find? (·.1 == localId) with
      | some (_, recursive) =>
          if !context.candidate.treeEntries.isEmpty then
            return ← Module.treeAtShapeE context.candidate.treeEntries
          return mkApp2 (mkConst ``ObjectShape.tree) layouts
            (← mkListLit (mkConst ``Nat) (recursive.map mkNatLit))
      | none => return constructorShape layouts
    let claimedShapes ← ((if context.candidate.constructors.isEmpty then []
        else [(context.candidate.discriminant, layoutsE)]) ++
        (others.map (·.1)).zip otherLayouts).mapM fun (localId, layouts) => do
          return (localId, ← shapeOf localId layouts)
    let fieldShapes ← ((fields.map (·.1)).zip fieldLayouts).mapM fun (localId, layouts) => do
      return (localId, ← shapeOf localId layouts)
    -- With self tail calls (`Candidate.tailCode?`), the locals of the recursive fields of the
    -- parameter (`Candidate.trees`) have its tree shape too.
    let tailShapes ← if context.candidate.tailCode?.isSome then
        (trees.filter (·.1 != context.candidate.discriminant)).mapM fun (localId, _) => do
          return (localId, ← shapeOf localId layoutsE)
      else pure []
    let shapesValue ← Module.shapeContextE (claimedShapes ++ fieldShapes ++ tailShapes)
    let trees := trees.filter fun (localId, _) =>
      claimedShapes.any (·.1 == localId) || fieldShapes.any (·.1 == localId) ||
        tailShapes.any (·.1 == localId)
    let treesText := if trees.isEmpty then "" else if context.candidate.tailCode?.isSome then
      s!", except that it and the locals {tailShapes.map (·.1.name)} of its object fields at the \
        positions {(trees.head?.map (·.2)).getD []} of its inductive type, and of theirs \
        (`Module.treeLocals`), have the tree shape with those layouts and those positions \
        (`ObjectShape.tree`)"
    else
      s!", except that the locals {trees.map (·.1.name)} of the arguments at the parameters of \
        the shaped members of the module with the tree shape have the tree shape with those \
        layouts and the recursive positions {trees.map (·.2)} of those members \
        (`ObjectShape.tree`)"
    let constructorNames := context.candidate.constructors.map (·.name)
    let discriminantText := if context.candidate.claimed.isEmpty then "parameter" else "local"
    -- With self tail calls after object projections (`leadingReads?`), the parameter of the tree
    -- shape is the object of the first projection, not the discriminant.
    let subjectText := match context.candidate.tailCode? with
      | some (.let ..) => s!"the parameter `{context.candidate.discriminant.name}` of the first \
          object projection before the object `cases` of `{ns ++ `code}`"
      | _ => s!"the {discriminantText} `{context.candidate.discriminant.name}` of the object \
          `cases` of `{ns ++ `code}`"
    let source := match context.candidate.defaultType? with
      | some typeName => s!"the inductive type `{typeName}` of the `cases`, whose alternatives \
          are constructor alternatives and a default alternative"
      | none => "its alternatives"
    let othersText := if others.isEmpty then "" else
      s!", and the parameters {others.map (·.1.name)} of the object `cases` in its arms and of \
        the arguments at the parameters of the shaped members of the module have the \
        constructor shape with the layouts of all the constructors of their inductive types \
        {others.map (·.2.1)}"
    let membersText := if context.candidate.members.isEmpty then "" else
      " and of the arguments at the parameters of the shaped members of the module"
    let fieldsText := s!"the locals {fields.map (·.1.name)} of the object `cases` on fields of \
      parameters{membersText} in `{ns ++ `code}` have the constructor shape with the layouts of \
      all the constructors of their inductive types {fields.map (·.2.1)}"
    hooks.addDefinition shapesName (mkConst ``ShapeContext) shapesValue
      (if context.candidate.constructors.isEmpty && !fields.isEmpty then
        s!"The shape context of the shaped route for `{context.f}`: \
          {fieldsText}{othersText}{treesText}; no \
          other local has a shape."
      else if context.candidate.constructors.isEmpty && !others.isEmpty &&
          context.candidate.members.isEmpty then
        s!"The shape context of the shaped route for `{context.f}`: the parameters \
          {others.map (·.1.name)} of the object `cases` in the arms of the `cases` on the results \
          of calls in `{ns ++ `code}` have the constructor shape with the layouts of all the \
          constructors of their inductive types {others.map (·.2.1)}; no other local has a shape."
      else if context.candidate.constructors.isEmpty && !others.isEmpty then
        s!"The shape context of the shaped route for `{context.f}`, whose body `{ns ++ `code}` \
          has no object `cases` on a parameter: the parameters {others.map (·.1.name)} of the \
          arguments at the parameters of the shaped members of the module have the constructor \
          shape with the layouts of all the constructors of their inductive types \
          {others.map (·.2.1)}{treesText}; no other local has a shape."
      else if context.candidate.constructors.isEmpty then
        s!"The shape context of the shaped route for `{context.f}`, whose body `{ns ++ `code}` \
          has no object `cases`: no local has a shape."
      else
        s!"The shape context of the shaped route for `{context.f}`: {subjectText} has the \
          constructor shape with the layouts of the constructors {constructorNames} of \
          {source} (`ObjectShape.constructor`){othersText}{treesText}; no other local has a \
          shape.")
    let claimed := context.candidate.claimed
    let claimsName? := if context.candidate.field || !fields.isEmpty then some (ns ++ `claims)
      else none
    let claimType ← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Nat], shapeType]
    -- The claim context: the claims of each local, in order, once each: the shape of the
    -- discriminant of a `cases` on a field (`Candidate.claimed`) and of each local of
    -- `Candidate.fields` in the shape context at the rest of its path.
    let mut claimsOf : Array (FVarId × Array (List Nat × Name × Expr)) := #[]
    let discriminantShape ← shapeOf context.candidate.discriminant layoutsE
    let claimEntries := claimed.map (fun (claimedId, path) =>
        (claimedId, path, context.candidate.discriminant.name, discriminantShape)) ++
      (fields.zip fieldShapes).flatMap fun ((_, typeName, _, path), (_, shape)) =>
        path.map fun (claimedId, rest) => (claimedId, rest, typeName, shape)
    for (claimedId, path, key, shape) in claimEntries do
      match claimsOf.findIdx? (·.1 == claimedId) with
      | some position =>
          unless claimsOf[position]!.2.any (fun (path', key', _) => path' == path && key' == key) do
            claimsOf := claimsOf.modify position fun (claimedId, entries) =>
              (claimedId, entries.push (path, key, shape))
      | none => claimsOf := claimsOf.push (claimedId, #[(path, key, shape)])
    let claimsE ← withLocalDeclD `localId (mkConst ``FVarId) fun localId => do
      let mut value ← mkListLit claimType []
      for (claimedId, entries) in claimsOf.reverse do
        let test ← mkAppM ``BEq.beq
          #[localId, mkApp (mkConst ``FVarId.mk) (toExpr claimedId.name)]
        let entriesE ← entries.toList.mapM fun (path, _, shape) => do
          mkAppM ``Prod.mk #[← mkListLit (mkConst ``Nat) (path.map mkNatLit), shape]
        value ← mkAppM ``cond #[test, ← mkListLit claimType entriesE, value]
      mkLambdaFVars #[localId] value
    if let some claimsName := claimsName? then
      let claimsValue := claimsE
      let claimsText := if !fields.isEmpty then
          s!"The claim context of the shaped route for `{context.f}`: the parameters and the \
            locals {claimsOf.toList.map (·.1.name)} of the projections before the locals \
            {fields.map (·.1.name)} of the object `cases` on fields of \
            parameters{membersText} in `{ns ++ `code}` claim their shapes in \
            `{shapesName}` at the object fields \
            {claimsOf.toList.map fun entries => entries.2.toList.map (·.1)} (`PathShaped`); no \
            other local has a claim."
        else if claimed.isEmpty then
          s!"The claim context of the shaped route for `{context.f}`, whose object `cases` on the \
            parameter `{context.candidate.discriminant.name}` is in an arm of a `cases` on a byte \
            of `{ns ++ `code}`: no local has a claim."
        else
          s!"The claim context of the shaped route for `{context.f}`: the parameter and the locals \
            {claimed.map (·.1.name)} of the projections before the discriminant \
            `{context.candidate.discriminant.name}` of the object `cases` of `{ns ++ `code}` each \
            claim the shape of the discriminant in `{shapesName}` at the object \
            fields {claimed.map (·.2)} (`PathShaped`); no other local has a claim."
      hooks.addDefinition claimsName (mkConst ``ClaimContext) claimsValue claimsText
    -- The claims whose layouts are those of all the constructors of an inductive type: the
    -- discriminant of a `cases` with a default alternative, and the other parameters
    -- (`Candidate.others`), each with the name of its theorem and the end of its docstring.
    let mut covered : Array (FVarId × Expr × Name × List Name × Name × String) := #[]
    if let some typeName := context.candidate.defaultType? then
      covered := covered.push (context.candidate.discriminant, layoutsE, typeName,
        constructorNames, ns ++ `shapes_constructors,
        s!"the default alternative of the `cases` of `{ns ++ `code}` is taken exactly for the \
          constructors of `{typeName}` other than those of its constructor alternatives.")
    for ((localId, typeName, constructors), layouts, position) in
        others.zip (otherLayouts.zip (List.range others.length)) do
      covered := covered.push (localId, layouts, typeName, constructors.map (·.name),
        ns ++ Name.mkSimple s!"shapes_constructors_{position + 1}",
        s!"the claim holds of every value of `{typeName}` at that parameter.")
    for ((localId, typeName, constructors, _), layouts, position) in
        fields.zip (fieldLayouts.zip (List.range fields.length)) do
      covered := covered.push (localId, layouts, typeName, constructors.map (·.name),
        ns ++ Name.mkSimple s!"shapes_constructors_{others.length + position + 1}",
        s!"the claim holds of every value of `{typeName}` at that field.")
    let mut coverage := #[]
    for (localId, layouts, typeName, names, coverageName, ending) in covered do
      let localE := mkApp (mkConst ``FVarId.mk) (toExpr localId.name)
      let claimE ← mkEq (mkApp (mkConst shapesName) localE)
        (← mkAppM ``Option.some #[← shapeOf localId layouts])
      let (tagName, statement, proof) ← constructorsCover typeName claimE layouts
      let text := if localId == context.candidate.discriminant then discriminantText
        else if fields.any (·.1 == localId) then "local" else "parameter"
      let heartbeats ← hooks.addTheorem coverageName statement proof
        s!"The shape context `{shapesName}` claims the layouts of all the constructors \
          {names} of `{typeName}` for the {text} `{localId.name}`, and the tag \
          `{tagName}.ctorIdx` of every value of `{tagName}`, with its universe parameters at 0, \
          is the tag of one of them: {ending}"
      coverage := coverage.push (coverageName, heartbeats)
    let claimsE := match claimsName? with
      | some claimsName => mkConst claimsName
      | none => claimsE
    let readyE := mkConst context.readyName
    -- The generated callee of the input over the program and runtime interface of the closing
    -- theorem `partialE`, and its base context, declaration, body and lowering, by `rfl`.
    -- At `tail`, the `SelfTailCallee` of that generated callee (`Module.selfTailCalleeE`).
    let withCalleeAt (tail : Bool) (partialE : Expr) : MetaM Expr := do
      let .forallE _ calleeType _ _ ← whnfR (← inferType partialE)
        | throwError "shaped: the closing theorem takes no callee"
      let #[programE, runtimeE] := calleeType.getAppArgs
        | throwError "shaped: unexpected callee type {calleeType}"
      let calleeE ← if tail then
          Module.selfTailCalleeE
            { name := context.f, input := inputE, ready := readyE, bodyReady := .anonymous }
            programE runtimeE
        else Module.generatedCalleeE context.line inputE readyE programE runtimeE
      let mut partialE := mkApp partialE calleeE
      for _ in [0:4] do
        let .forallE _ equation _ _ ← whnfR (← inferType partialE)
          | throwError "shaped: the closing theorem has no equation"
        let some (_, _, right) := equation.eq?
          | throwError "shaped: unexpected premise {equation}"
        partialE := mkApp partialE (← mkEqRefl right)
      return partialE
    let withCallee := withCalleeAt false
    -- The call table of the header targets over the lookup of the links, for the premise of the
    -- call table of the closing theorem `partialE`.
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let headerTable (partialE : Expr) : MetaM Expr := do
      let .forallE _ tableType _ _ ← whnfR (← inferType partialE)
        | throwError "shaped: {partialE.getAppFn} takes no call table"
      let #[programE, functionsE] := tableType.getAppArgs
        | throwError "shaped: unexpected call table type {tableType}"
      return mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
        (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
          (context.headerTargets programE functionsE namesNodupE))
    -- With self tail calls (`Candidate.tailCode?`), on the line route:
    -- `Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails` at the signature that
    -- claims the shape context at every name and no result shape, the `SelfTailCallee` of the
    -- input, the shape checker on `[declaration]` by one kernel evaluation
    -- (`f.certified.module_checked`) and no result shape of the modeled externs. With header calls
    -- (`Candidate.headerCalls`), its `_linked` form, whose premises before the `SelfTailCallee`
    -- are the declaration's `notExtern` (`CalleeEntryReady.notExtern`), the links and the call
    -- table `headerTable` of the header targets over their lookup. With self calls outside tail
    -- position (`Candidate.selfCalls`), its `_member` form, with the same premises before the
    -- `SelfTailCallee`, at the links of the C file or none.
    let tailRoute :
        TermElabM (Name × Expr × Array (Option Name) × Array (Name × Nat) × String) := do
      unless context.line do throwError "shaped: self tail calls off the line route"
      let noShape := mkApp (mkConst ``Option.none [.zero]) shapeType
      let signatureE ← withLocalDeclD `name (mkConst ``Name) fun name => do
        pure (mkApp2 (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeSignature.mk)
          (← mkLambdaFVars #[name] (mkConst shapesName)) (← mkLambdaFVars #[name] noShape))
      -- The `_member` form: the call table over the function map of the input alone and the
      -- links (`Closing.moduleLinkedFunctions`), with the target of the declaration first
      -- (`Module.memberTargets`), then the header targets with header calls.
      let selfCallsPrefix : TermElabM (Name × Expr × Array (Option Name)) := do
        if context.candidate.headerCalls && context.links?.isNone then
          throwError "shaped: header calls without the links of the C file"
        let (linksE, linkedE) := context.links?.getD
          (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
        let refinesConst :=
          ``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member
        let entryE ← mkAppM ``Closing.Input.LineCalleeReady.toCalleeEntryReady #[readyE]
        let notExternE ← mkAppM ``Closing.Input.CalleeEntryReady.notExtern #[entryE]
        let prefixE := mkAppN (mkConst refinesConst)
          #[inputE, mkConst inlineName, signatureE, notExternE, linksE, linkedE]
        let .forallE _ tableType _ _ ← whnfR (← inferType prefixE)
          | throwError "shaped: {refinesConst} takes no call table"
        let #[programE, functionsE] := tableType.getAppArgs
          | throwError "shaped: unexpected call table type {tableType}"
        let own : Module.Member :=
          { name := context.f, input := inputE, ready := readyE, bodyReady := .anonymous }
        let ownTargets ← Module.memberTargets #[own] functionsE namesNodupE
        let (headerTargets, headerNames) := if context.candidate.headerCalls then
            (context.headerTargets programE functionsE namesNodupE, context.headerNames)
          else ([], #[])
        let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
          (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
            (ownTargets programE ++ headerTargets))
        pure (refinesConst, mkApp prefixE tableE, #[some context.f] ++ headerNames)
      let (refinesConst, prefixE, targetNames) ← if context.candidate.selfCalls then selfCallsPrefix
        else match context.links? with
        | some (linksE, linkedE) =>
          if context.candidate.headerCalls then
            let refinesConst :=
              ``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_linked
            let entryE ← mkAppM ``Closing.Input.LineCalleeReady.toCalleeEntryReady #[readyE]
            let notExternE ← mkAppM ``Closing.Input.CalleeEntryReady.notExtern #[entryE]
            let prefixE := mkAppN (mkConst refinesConst)
              #[inputE, mkConst inlineName, signatureE, notExternE, linksE, linkedE]
            pure (refinesConst, mkApp prefixE (← headerTable prefixE), context.headerNames)
          else
            pure (``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails,
              mkAppN (mkConst ``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails)
                #[inputE, mkConst inlineName, signatureE], #[])
        | none =>
          if context.candidate.headerCalls then
            throwError "shaped: header calls without the links of the C file"
          pure (``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails,
            mkAppN (mkConst ``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails)
              #[inputE, mkConst inlineName, signatureE], #[])
      let mut partialE ← withCalleeAt true prefixE
      let .forallE _ moduleCheckedType _ _ ← whnfR (← inferType partialE)
        | throwError "shaped: {refinesConst} has no shape check"
      let moduleCheckedName := ns ++ `module_checked
      let heartbeats ← hooks.addTheorem moduleCheckedName moduleCheckedType
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        s!"The declaration `{ns ++ `declaration}` of `{context.f}` passes the shape checker \
          (`checkModule`) at the signature that claims the shape context `{shapesName}` at every \
          name and no result shape: one kernel evaluation to `true`."
      partialE := mkApp partialE (mkConst moduleCheckedName)
      let .forallE _ primResultsType _ _ ← whnfR (← inferType partialE)
        | throwError "shaped: {refinesConst} has no premise on the modeled externs"
      let primResultsE ← forallTelescope primResultsType fun binders body => do
        let some (_, lhs, _) := body.eq? | throwError "shaped: unexpected premise {body}"
        mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl lhs) body)
      pure (refinesConst, mkApp partialE primResultsE, targetNames,
        #[(moduleCheckedName, heartbeats)], s!"`[{ns ++ `declaration}]`")
    let (refinesConst, partialE, targetNames, memberTheorems, moduleText) ←
      match context.module? with
      | none =>
        match context.links?, context.candidate.headerCalls with
        | some (linksE, linkedE), true =>
          if context.candidate.tailCode?.isSome then tailRoute else
          match context.memberRoute?.filter fun _ => context.candidate.scalarReads with
          | some route =>
            -- With field reads at a module of members, of which the kernel decides that no
            -- declaration is a modeled extern,
            -- `Closing.Input.scalarShapedCallRefines_of_memberCalls_linked` at its module, the call
            -- table of the header targets over the lookup of the links and calls of members.
            let refinesConst := ``Closing.Input.scalarShapedCallRefines_of_memberCalls_linked
            let mut partialE := mkAppN (mkConst refinesConst)
              #[inputE, mkConst inlineName, route.P, mkConst shapesName, claimsE]
            let .forallE _ notExternType _ _ ← whnfR (← inferType partialE)
              | throwError "shaped: {refinesConst} takes no premise on the externs"
            partialE := mkAppN partialE #[← mkDecideProof notExternType, linksE, linkedE]
            partialE := mkApp partialE (← headerTable partialE)
            let .forallE _ memberCallsType _ _ ← whnfR (← inferType partialE)
              | throwError "shaped: {refinesConst} takes no calls of members"
            let memberCallsE ← route.memberCalls (mkConst inlineName) claimsE memberCallsType
            pure (refinesConst, ← withCallee (mkApp partialE memberCallsE), context.headerNames, #[],
              s!"{route.text} with the functions of `lean.h` it calls")
          | none =>
            -- The call table of the header targets over the lookup of the links, at the generated
            -- callee of the input (`Closing.Input.shapedCallRefines_of_validateShaped_linked`),
            -- whose declaration is not an extern (`CalleeEntryReady.notExtern`).
            -- With field reads,
            -- `Closing.Input.scalarShapedCallRefines_of_validateScalarShaped_linked`, whose premises
            -- are in the same order, with the claim context after the shape context.
            let refinesConst := if context.candidate.scalarReads then
                ``Closing.Input.scalarShapedCallRefines_of_validateScalarShaped_linked
              else ``Closing.Input.shapedCallRefines_of_validateShaped_linked
            let entryConst := if context.line then
                ``Closing.Input.LineCalleeReady.toCalleeEntryReady
              else ``Closing.Input.CalleeReady.toCalleeEntryReady
            let entryE ← mkAppM entryConst #[readyE]
            let notExternE ← mkAppM ``Closing.Input.CalleeEntryReady.notExtern #[entryE]
            let partialE := mkAppN (mkConst refinesConst)
              (#[inputE, mkConst inlineName, mkConst shapesName] ++
                (if context.candidate.scalarReads then #[claimsE] else #[]) ++
                #[notExternE, linksE, linkedE])
            pure (refinesConst, ← withCallee (mkApp partialE (← headerTable partialE)),
              context.headerNames, #[],
              s!"`[{ns ++ `declaration}]` with the functions of `lean.h` it calls")
        | _, _ =>
          match context.memberRoute?.filter fun _ => context.candidate.scalarReads with
          | some route =>
            -- With field reads at a module of members,
            -- `Closing.Input.scalarShapedCallRefines_of_memberCalls` at its module and calls of
            -- members.
            -- With counted members, `Closing.Input.scalarShapedCallRefinesWith_of_memberCalls` at
            -- `counted = true`.
            let refinesConst := if route.counted then
                ``Closing.Input.scalarShapedCallRefinesWith_of_memberCalls
              else ``Closing.Input.scalarShapedCallRefines_of_memberCalls
            let partialE := mkAppN (mkConst refinesConst)
              (#[inputE, mkConst inlineName, route.P, mkConst shapesName, claimsE] ++
                if route.counted then #[mkConst ``Bool.true] else #[])
            let .forallE _ memberCallsType _ _ ← whnfR (← inferType partialE)
              | throwError "shaped: {refinesConst} takes no calls of members"
            let memberCallsE ← route.memberCalls (mkConst inlineName) claimsE memberCallsType
            pure (refinesConst, ← withCallee (mkApp partialE memberCallsE), #[], route.theorems,
              route.text)
          | none =>
            -- With field reads, `Closing.Input.scalarShapedCallRefines_of_validateScalarShaped`
            -- at the claim context; with a claim context otherwise,
            -- `Closing.Input.fieldShapedCallRefines_of_validateFieldShaped`; for a counted
            -- candidate, `Closing.Input.countedShapedCallRefines_of_validateCountedShaped`.
            let (refinesConst, claimsArguments) :=
              if context.candidate.scalarReads then
                (``Closing.Input.scalarShapedCallRefines_of_validateScalarShaped, #[claimsE])
              else match claimsName? with
              | some claimsName =>
                  (``Closing.Input.fieldShapedCallRefines_of_validateFieldShaped, #[mkConst claimsName])
              | none =>
                  if context.candidate.counted then
                    (``Closing.Input.countedShapedCallRefines_of_validateCountedShaped, #[])
                  else (``Closing.Input.shapedCallRefines_of_validateShaped, #[])
            if context.candidate.tailCode?.isSome then tailRoute
            else pure (refinesConst, ← withCallee (mkAppN (mkConst refinesConst)
                (#[inputE, mkConst inlineName, mkConst shapesName] ++ claimsArguments)),
              #[], #[], s!"`[{ns ++ `declaration}]`")
      | some shapedMembers =>
        if claimsName?.isSome && !context.candidate.scalarReads then
          throwError "shaped: a claim context on the module route"
        -- With a counted candidate (`Candidate.countedModule`), counted members, whose bodies
        -- without an object `cases` have the witness `body`.
        let counted := context.candidate.counted
        let members ← shapedMembers inputE (mkConst inlineName)
          { members := context.candidate.members,
            witness := fun search code => do
              let shaped ← shapedWitness search code
              if shaped.isSome || !counted then return shaped
              bodyWitness search code,
            tailWitness, counted,
            noLinks := some (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil) }
        if members.self then
          -- The module of `f`, `f` first (`Module.ShapedMembers.self`): `members.refines` is the
          -- claim, at the shape context of `f` in the signature of the module.
          let memberNs := ns ++ `callee ++ context.f
          let refinesType ← instantiateMVars (← inferType members.refines)
          let arguments := refinesType.getAppArgs
          unless refinesType.getAppFn.isConstOf ``ShapedModuleCallRefines && arguments.size == 9 do
            throwError "shaped: the claim of the module of {context.f} is not \
              ShapedModuleCallRefines"
          let refinesType := mkAppN refinesType.getAppFn
            (((arguments.set! 6 context.functionE).set! 7 context.declarationE).set! 8
              context.codeE)
          let refines ← hooks.addTheorem context.refinesName refinesType members.refines
            s!"The Clight function `{ns ++ `function}` refines the impure LCNF body \
              `{ns ++ `code}` of the declaration `{ns ++ `declaration}` of `{context.f}` in the \
              model of the closed calls of the module of `{context.f}` over the top-half \
              primitives, over the program of its C file checked against the inline-closure \
              header and the data runtime layers over `EndToEnd.dispatcherBase` \
              (`ShapedModuleCallRefines`, claim level 1 with the premises \
              {premises (memberNs ++ `shapes)}): every terminating run of the body from \
              arguments of the parameter types with those shapes is a `ClightCallRun` of the \
              function whose result has the generated type of the \
              declaration's result type (`Closing.Input.shapedModuleCallRefines_of_tail_linked` \
              on `{memberNs ++ `body_ready}`: the calls of the body of itself outside tail \
              position are calls of the member `{context.f}`, those in tail position restarts)."
          return some
            { shapesName := memberNs ++ `shapes, witness := s!"{memberNs ++ `body_ready}",
              theorems := #[(inlineName, inline)] ++ coverage ++ members.theorems ++
                #[(context.refinesName, refines)] }
        -- With field reads, `Closing.Input.scalarShapedModuleCallRefines_of_validateScalarShaped`,
        -- whose premises before the shape context are those of
        -- `Closing.Input.shapedModuleCallRefines_of_validateShaped`, in its order, with the claim
        -- context after the shape context; with shaped members, the same for
        -- `Closing.Input.scalarShapedModuleCallRefines_of_members` and
        -- `Closing.Input.shapedModuleCallRefines_of_members`, or their `_linked` forms for a module
        -- linked with header targets (`Module.ShapedMembers.linked`); with a self tail recursive
        -- member (`Module.ShapedMembers.tails`),
        -- `Closing.Input.shapedModuleCallRefines_of_tails_linked` and, with field reads,
        -- `Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked`,
        -- whose premise `bodies` is `Closing.Input.bodiesRefineShaped_of_tails_linked` at the
        -- module premises of the first (`links` to `moduleChecked`, the arguments of
        -- `members.refines`), of which it keeps `notExtern`, `primResults` and `moduleChecked`;
        -- with counted members (`Module.ShapedMembers.counted`),
        -- `Closing.Input.countedShapedModuleCallRefines_of_members_linked`, with the premises of
        -- `Closing.Input.shapedModuleCallRefines_of_members_linked` in its order and the counted
        -- validator in `checked`.
        let refinesConst := match context.candidate.scalarReads, members.shaped, members.linked with
          | true, true, true =>
            if members.tails then ``Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked
            else ``Closing.Input.scalarShapedModuleCallRefines_of_members_linked
          | true, true, false => ``Closing.Input.scalarShapedModuleCallRefines_of_members
          | true, false, _ => ``Closing.Input.scalarShapedModuleCallRefines_of_validateScalarShaped
          | false, true, true =>
            if members.tails then ``Closing.Input.shapedModuleCallRefines_of_tails_linked
            else if members.counted then
              ``Closing.Input.countedShapedModuleCallRefines_of_members_linked
            else ``Closing.Input.shapedModuleCallRefines_of_members_linked
          | false, true, false => ``Closing.Input.shapedModuleCallRefines_of_members
          | false, false, _ => ``Closing.Input.shapedModuleCallRefines_of_validateShaped
        let refinesArguments := members.refines.getAppArgs
        let refinesE ←
          if refinesConst == ``Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked then do
            unless refinesArguments.size == 14 do
              throwError "shaped: unexpected premises of the module route with a self tail \
                recursive member"
            let bodiesE :=
              mkAppN (mkConst ``Closing.Input.bodiesRefineShaped_of_tails_linked) refinesArguments
            pure (mkAppN (mkConst refinesConst)
              (refinesArguments.extract 0 6 ++ #[bodiesE] ++ refinesArguments.extract 11 14))
          else pure (mkAppN (mkConst refinesConst) refinesArguments)
        let mut partialE ←
          withCallee (mkAppN refinesE (#[mkConst shapesName] ++
            (if context.candidate.scalarReads then #[claimsE] else #[]) ++ #[members.table]))
        let mut memberTheorems := members.theorems
        if members.shaped then
          -- No result shape, and the shape checker on the body of `f`, by one kernel evaluation.
          partialE := mkApp partialE (mkApp (mkConst ``Option.none [.zero]) shapeType)
          let .forallE _ shapeCheckedType _ _ ← whnfR (← inferType partialE)
            | throwError "shaped: {refinesConst} has no shape check"
          let shapesCheckedName := ns ++ `shapes_checked
          let checkerText := if context.candidate.scalarReads then
              s!"`codeClaimShapeOk` at the claim context `{ns ++ `claims}`"
            else "`codeShapeOk`"
          let heartbeats ← hooks.addTheorem shapesCheckedName shapeCheckedType
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
            s!"The body `{ns ++ `code}` of `{context.f}` passes the shape checker at the shape \
              context `{shapesName}`, the signature `{ns ++ `signature}` and no result shape: one \
              kernel evaluation of {checkerText} over the declarations of the callees \
              `{ns ++ `callee}`s to `true`."
          memberTheorems := memberTheorems.push (shapesCheckedName, heartbeats)
          partialE := mkApp partialE (mkConst shapesCheckedName)
        pure (refinesConst, partialE,
          members.targetNames, memberTheorems,
          s!"the declarations of the callees `{ns ++ `callee}`s of `{context.f}`")
    let partialType ← whnfR (← inferType partialE)
    -- The arguments of `BodyModule.validateShaped` in the premise of `refinesConst`.
    let arguments ← forallBoundedTelescope partialType (some 2) fun binders _ => do
      let #[_, checked] := binders | throwError "shaped: {refinesConst} has no premise"
      let some (_, lhs, _) := (← instantiateMVars (← inferType checked)).eq?
        | throwError "shaped: the premise of {refinesConst} is not an equation"
      pure lhs.getAppArgs
    let count := arguments.size
    let tails := refinesConst ==
        ``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails ||
      refinesConst ==
        ``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_linked ||
      refinesConst ==
        ``Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_member
    let counted := tails ||
      refinesConst == ``Closing.Input.countedShapedCallRefines_of_validateCountedShaped ||
      refinesConst == ``Closing.Input.countedShapedModuleCallRefines_of_members_linked
    -- `BodyModule.validateFieldShaped` has the claim context after the shape context, and
    -- `BodyModule.validateCountedShaped` has no shaped calls.
    let shift := if claimsName?.isSome then 1 else 0
    let scalarReads :=
      refinesConst == ``Closing.Input.scalarShapedCallRefines_of_validateScalarShaped ||
        refinesConst == ``Closing.Input.scalarShapedCallRefines_of_memberCalls ||
        refinesConst == ``Closing.Input.scalarShapedCallRefinesWith_of_memberCalls ||
        refinesConst == ``Closing.Input.scalarShapedCallRefines_of_memberCalls_linked ||
        refinesConst == ``Closing.Input.scalarShapedModuleCallRefines_of_validateScalarShaped ||
        refinesConst == ``Closing.Input.scalarShapedModuleCallRefines_of_members ||
        refinesConst == ``Closing.Input.scalarShapedModuleCallRefines_of_members_linked ||
        refinesConst == ``Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked ||
        refinesConst == ``Closing.Input.scalarShapedCallRefines_of_validateScalarShaped_linked
    -- `BodyModule.validateScalarShaped` has the getters after the object-tag layer, the claim
    -- context after the shape context, the calls of members after the shaped calls and the
    -- refinement of the calls of the call table after the calls of members.
    let (profileIndex, programIndex) := if counted then (8, 4)
      else if scalarReads then (13, 7) else (9 + shift, 5)
    unless count ≥ profileIndex do
      throwError "shaped: the premise of {refinesConst} has {count} arguments"
    let search : Body.SearchContext :=
      { profile := arguments[count - profileIndex]!,
        module := arguments[count - profileIndex + 1]!, P := arguments[count - programIndex]!,
        callee := arguments[count - 3]!, targetNames, checkNodes := false, counted }
    let checkName := ns ++ `shaped_check
    let validatorText := if scalarReads then "validateScalarShaped"
      else if claimsName?.isSome then "validateFieldShaped"
      else if tails then "validateCountedShapedWith true"
      else if counted then "validateCountedShaped" else "validateShaped"
    let callsText := if counted then "" else ", no shaped calls"
    let claimsText := match claimsName? with
      | some claimsName => s!", the claim context `{claimsName}`"
      | none => ""
    let attempt (checkNodes : Bool) : TermElabM (Option (Expr × Format × Nat)) := do
      let objectDiscriminant? :=
        if context.candidate.scalarCases then some context.candidate.discriminant else none
      -- A candidate without an object `cases` (`candidate?` with shaped members): `body`.
      let some (witnessE, text) ← if let some code := context.candidate.tailCode? then
            if context.candidate.tailBody then
              tailBodyWitness { search with checkNodes } context.f code
            else tailWitness { search with checkNodes } context.f code
          else if scalarReads then
            scalarWitness { search with checkNodes } context.codeE
              ((context.memberRoute?.map (·.names)).getD #[])
              (context.candidate.byteParameters.map toExpr)
          else if context.candidate.constructors.isEmpty then
            bodyWitness { search with checkNodes } context.codeE
          else shapedWitness { search with checkNodes } context.codeE objectDiscriminant?
        | return none
      let .forallE _ checkedType _ _ ← whnfR (← Meta.instantiateForall partialType #[witnessE])
        | return none
      let saved ← getEnv
      try
        let heartbeats ← hooks.addTheorem checkName checkedType
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          s!"The body `{ns ++ `code}` of `{context.f}` passes the shaped validator on the \
            witness `{text}`: one kernel evaluation of `BodyModule.{validatorText}` to `true` \
            for the profile `BodyProfile.header` at the arities of {moduleText}, the call \
            table of its functions, the object-tag layer `ObjectTagLayer.header`, the shape \
            context `{shapesName}`{claimsText}{callsText} and the generated callee of \
            `{context.readyName}`."
        return some (witnessE, text, heartbeats)
      catch error =>
        trace[Meta.debug] "shaped: {context.f}: the check: {error.toMessageData}"
        setEnv saved
        return none
    let unchecked ← attempt false
    let some (witnessE, text, check) ← if unchecked.isSome then pure unchecked else attempt true
      | do setEnv env; return none
    let refinesValue := mkAppN partialE #[witnessE, mkConst checkName]
    let refinesType ← instantiateMVars (← inferType refinesValue)
    let fn := refinesType.getAppFn
    let refinesArguments := refinesType.getAppArgs
    let size := refinesArguments.size
    unless (fn.isConstOf ``ShapedCallRefines && size == 8) ||
        (fn.isConstOf ``ShapedModuleCallRefines && size == 9) ||
        (fn.isConstOf ``FieldShapedCallRefines && size == 9) ||
        (fn.isConstOf ``CountedShapedCallRefines && size == 8) ||
        (fn.isConstOf ``CountedShapedModuleCallRefines && size == 9) ||
        (fn.isConstOf ``ScalarShapedCallRefines && size == 10) ||
        (fn.isConstOf ``ScalarShapedCallRefinesWith && size == 11) do
      throwError "shaped: {refinesConst} does not conclude ShapedCallRefines"
    -- With self tail calls, the shape context `shapesName` for the parameter shapes of the
    -- declaration under the signature.
    let refinesArguments := if tails then refinesArguments.set! (size - 4) (mkConst shapesName)
      else refinesArguments
    let refinesType := mkAppN fn
      ((refinesArguments.set! (size - 3) context.functionE).set! (size - 2) context.declarationE
        |>.set! (size - 1) context.codeE)
    let countedMembers := context.candidate.countedMembers
    let statementText := if countedMembers then "ScalarShapedCallRefinesWith` at `counted = true"
      else if scalarReads then "ScalarShapedCallRefines"
      else if claimsName?.isSome then "FieldShapedCallRefines"
      else if counted then
        (if size == 8 then "CountedShapedCallRefines" else "CountedShapedModuleCallRefines")
      else if size == 8 then "ShapedCallRefines" else "ShapedModuleCallRefines"
    let premisesText := if countedMembers then
        s!"{scalarPremises shapesName claimsName?}; CountsReady 0 at the entry"
      else if scalarReads then scalarPremises shapesName claimsName? else
      match claimsName? with
      | some claimsName => fieldPremises shapesName claimsName
      | none => if counted then countedPremises shapesName else premises shapesName
    let runText := if counted then "CountedClightCallRun` at headroom `0"
      else if countedMembers then "ReadyCallRun` at `ScalarCallReady true"
      else if scalarReads then "ReadyCallRun` at `ScalarHeapReady" else "ClightCallRun"
    let refines ← hooks.addTheorem context.refinesName refinesType refinesValue
      s!"The Clight function `{ns ++ `function}` refines the impure LCNF body \
        `{ns ++ `code}` of the declaration `{ns ++ `declaration}` of `{context.f}` in the model \
        of the closed calls of {moduleText} over the top-half primitives, over the \
        program of its C file checked against the inline-closure header and the data runtime \
        layers over `EndToEnd.dispatcherBase` (`{statementText}`, \
        claim level 1 with the \
        premises {premisesText}): every terminating run of the body from arguments of \
        the parameter types with those shapes{claimsText} is a \
        `{runText}` of the function whose result has the generated type of the \
        declaration's result type (`{refinesConst}` on `{checkName}`)."
    -- The typed claim of the claim of one declaration or of a module (`typedClaim?`).
    let typed? ← if context.ns?.isNone &&
        ((fn.isConstOf ``ShapedCallRefines && size == 8) ||
          (fn.isConstOf ``ShapedModuleCallRefines && size == 9) ||
          (fn.isConstOf ``CountedShapedCallRefines && size == 8) ||
          (fn.isConstOf ``CountedShapedModuleCallRefines && size == 9) ||
          (fn.isConstOf ``FieldShapedCallRefines && size == 9) ||
          (fn.isConstOf ``ScalarShapedCallRefines && size == 10) ||
          (fn.isConstOf ``ScalarShapedCallRefinesWith && size == 11)) then
        match ← typedParameters? context.candidate with
        | some typed =>
            typedClaim? hooks context.f ns context.refinesName refinesType context.declarationE
              typed
        | none => pure none
      else pure none
    return some
      { shapesName, witness := toString text, claimsName?, counted, scalarReads
        typed? := typed?.map fun (typedName, typesName, _) => (typedName, typesName)
        theorems := #[(inlineName, inline)] ++ coverage ++ memberTheorems ++
          #[(checkName, check), (context.refinesName, refines)] ++
          ((typed?.map (·.2.2)).getD #[]) }
  catch error =>
    trace[Meta.debug] "shaped: {context.f}: {error.toMessageData}"
    setEnv env
    return none

end CertiLean.Tactic.Certify.Shaped
