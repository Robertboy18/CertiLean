/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.ClaimedTyped
public import CertiLean.EndToEnd.Closing.Counted.ScalarShaped
public import CertiLean.EndToEnd.Closing.Counted.Shaped
public import CertiLean.EndToEnd.Closing.Counted.ShapedLinked
public import CertiLean.EndToEnd.Closing.Counted.ShapedNonTail
public import CertiLean.EndToEnd.Closing.Counted.Typed
public import CertiLean.EndToEnd.Closing.FieldShaped
public import CertiLean.EndToEnd.Closing.Scalar.Shaped
public import CertiLean.EndToEnd.Closing.Shaped.Linked
public import CertiLean.EndToEnd.Closing.Typed
public import CertiLean.Tactic.Certify.Calls
public import CertiLean.Tactic.Certify.Counted
public import CertiLean.Tactic.Certify.Counted.Reads
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.SelfTail

/-!
# The candidates of the shaped route of `certilean`

The premises that the claims of the shaped route state at the entry (`premises`,
`countedPremises`, `countedScalarPremises`, `scalarPremises` and the others), the candidate of a
body (`Candidate`) and its search (`candidate?`): a body that is leading `let`s and
reference-count steps followed by one object `cases` on a parameter, with the constructor layouts,
claims, field-read trees, scalar `cases` and members that the routes of `Tactic/Certify/Shaped.lean`
take, or a body without an object `cases` that starts with scalar or `size_t` field reads of a
parameter.
-/

public meta section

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

/-- The premises of the claim of the counted shaped route on a body with scalar and `size_t` field
reads (`CountedScalarShapedCallRefines`), as the report states them, for the shape context
`shapes`: those of `countedPremises` and the scalar heap relation of the caller memory
(`ScalarHeapReady`). -/
def countedScalarPremises (shapes : Name) : String :=
  s!"{countedPremises shapes}; ScalarHeapReady at the entry: the caller memory holds the scalar \
    and size_t areas of every constructor object of the source heap at its address"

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
  /-- Whether the route certifies the candidate with `BodyModule.validateCountedScalarShaped`: the
  body is call-free and the object `cases` on a parameter whose arms are bodies of the counted
  search, maybe after scalar or `size_t` field reads and object projections, with one such read
  (`armsBeforeCounted`), or it is such an arm itself that starts with a field read of a parameter
  (`countedReadsArm?`). -/
  countedReads : Bool := false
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
  try some <$> typeInfo.ctors.mapM getCtorLayout catch error =>
    stepFails (typeInfo.name.str "layouts") error
    return none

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

/-- For a `let` value `value` that calls a shaped member of `members` (`Module.ShapedMember`), the
locals that it passes at the parameter of the member's object `cases`, with the first constructor
of the member (`memberArgument?`), and at each of the member's other claimed parameters
(`Module.ShapedMember.others`), with the first constructor of its type; `[]` otherwise. -/
def memberArguments (members : List Module.ShapedMember) (value : LetValue .impure) :
    List (FVarId × Name) :=
  (memberArgument? members value).toList ++ match value with
    | .fap name arguments => Option.getD (do
        let member ← members.find? (·.declaration.name == name)
        return member.others.filterMap fun (localId, _, constructors) => do
          let position ← member.declaration.params.findIdx? (·.fvarId == localId)
          let first ← constructors.head?
          let .fvar argument ← arguments[position]? | none
          return (argument, first.name)) []
    | _ => []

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
of a shaped member of `members` or at one of its other claimed parameters (`memberArguments`),
each with the first constructor of the member or of the type of that parameter, in the order of
the body, through its `let`, `inc`, `dec` and `cases` nodes; with `joins`,
also through the body and the continuation of each join point. -/
partial def memberParameters (parameters : Array (Param .impure))
    (members : List Module.ShapedMember) (joins : Bool := false) :
    Code .impure → List (FVarId × Name)
  | .let declaration next =>
      let here := (memberArguments members declaration.value).filter fun (argument, _) =>
        parameters.any fun parameter =>
          parameter.fvarId == argument && Direct.isObjectType parameter.type
      here ++ memberParameters parameters members joins next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => memberParameters parameters members joins next
  | .jp declaration next =>
      if joins then
        memberParameters parameters members joins declaration.value ++
          memberParameters parameters members joins next
      else []
  | .cases cases => cases.alts.toList.flatMap (memberParameters parameters members joins ·.getCode)
  | _ => []

/-- The claims of `Candidate.others` for the parameters of `memberParameters` that are not in
`claimed`: each once, with the inductive type of the member's constructor and all the
constructors of that type in the order of their tags (`typeConstructors?`); a parameter whose
type has no such constructors is left out. With `joins`, `memberParameters` also walks the join
points. -/
def memberClaims (parameters : Array (Param .impure)) (members : List Module.ShapedMember)
    (code : Code .impure) (claimed : List FVarId) (joins : Bool := false) :
    MetaM (List (FVarId × Name × List CtorInfo)) := do
  let mut claims := #[]
  for (localId, constructor) in memberParameters parameters members joins code do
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
whose shape context claims those parameters (`Candidate.others`). With `moduleReads`, a body
with counted field reads (`Candidate.countedReads`) may have the call targets `targetNames`: the
module route of `certify?` then takes it with its callees as counted members. With `otherCases`,
the arms of the object `cases` of a body that is that `cases` may have object `cases` on other
parameters of object type without field reads, whose types the shape context claims too
(`otherClaims?`, `Candidate.others`). With `fieldMembers`, a body that starts with field reads of a
parameter, that the search leaves without holes, that has shaped members, object `cases` on fields
projected out of parameters or calls that pass such fields at the parameter of a shaped member
(`Candidate.fields`), and that passes no parameter to a member (`Candidate.others` is empty), is a
candidate with field reads too; the decision tries it only after every other route rejected the
body (`Verdict.routeFlagsWithRoots`). `fieldMembersSeen?` is set when the body is such a candidate
and no case before it takes the body: the result at `fieldMembers` is then that candidate, and
otherwise the result without `fieldMembers`. -/
def candidate? (parameters : Array (Param .impure)) (code : Code .impure)
    (targetNames : Array (Option Name) := #[]) (headerNames : Array (Option Name) := #[])
    (scalarReads : Bool := false) (members : List Module.ShapedMember := [])
    (memberNames : Array Name := #[]) (moduleReads : Bool := false) (otherCases : Bool := false)
    (fieldMembers : Bool := false) (fieldMembersSeen? : Option (IO.Ref Bool) := none) :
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
          -- A call-free body with a nonpersistent increment or decrement, which the scalar
          -- validator rejects, that starts with field reads: the counted validator with field
          -- reads, at the shape context that claims nothing; with `moduleReads`, also with call
          -- targets.
          if (targetNames.isEmpty || moduleReads) && members.isEmpty &&
              !Module.persistentCounts code &&
              (← countedReadsArm? { context with counted := true } code) == some true then
            return some { discriminant := objectId, constructors := [], countedReads := true }
          let fields ← fieldClaims parameters code members
          let objects := (fields.map (·.1)).toArray
          let others ← memberClaims parameters members code []
          -- With `fieldMembers`, also a body with `reads == some false`, which for a body that
          -- starts with a projection means that the search leaves the whole body without holes,
          -- with shaped members, that has object `cases` on fields projected out of parameters or
          -- passes such fields at the parameter of a shaped member (`fields` is not empty), and
          -- that passes no parameter to a member (`others` is empty): its shape context claims
          -- those fields, which the candidate below without field reads does not (it claims
          -- parameters, `memberClaims`).
          let reads ← fieldReadTree context code (objectCases := false) (objects := objects)
            (memberNames := memberNames)
          let fieldCandidate := reads == some false && !fields.isEmpty && !members.isEmpty &&
            others.isEmpty
          if fieldCandidate then
            if let some seen := fieldMembersSeen? then seen.set true
          if reads == some true || fieldMembers && fieldCandidate then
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
  -- With field reads or `otherCases`, an object `cases` in the arms may be on another parameter
  -- of object type, for which the shape context claims all the constructors of its type
  -- (`otherClaims?`).
  let others ← if (scalarReads || otherCases) && claimed.isEmpty && !scalarCases &&
      (match code with | .cases _ => true | _ => false) then
      pure ((← otherClaims? parameters cases.discr cases.alts).getD [])
    else pure []
  let othersIds := (others.map (·.1)).toArray
  -- A `cases` in an arm on a parameter of a scalar type is for the counted reads below only.
  let scalarArms := cases.alts.all (scalarCasesOnly othersIds ·.getCode)
  let scalarParameters := (parameters.filter (!Direct.isObjectType ·.type)).map (·.fvarId)
  unless scalarArms ||
      cases.alts.all (scalarCasesOnly (othersIds ++ scalarParameters) ·.getCode) do
    return none
  let .ok codeE := Quote.quoteCode code | return none
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused, targetNames,
      checkNodes := false }
  let (_, holes) ← (Body.search context codeE).run #[]
  -- A body that is the object `cases` on a parameter whose arms start with field reads.
  let readsCandidate := scalarReads && !holes.isEmpty &&
    claimed.isEmpty && !scalarCases && (match code with | .cases _ => true | _ => false)
  -- A call-free body with a nonpersistent increment or decrement, which the scalar validator
  -- rejects, whose arms start with field reads: the counted validator with field reads, with call
  -- targets only under `moduleReads`.
  let countedReads ← if readsCandidate && (targetNames.isEmpty || moduleReads) && members.isEmpty &&
      !Module.persistentCounts code then armsBeforeCounted context cases
    else pure false
  unless scalarArms || countedReads do return none
  let scalarReads ← if readsCandidate && !countedReads then armsAfterFieldReads context cases
    else pure false
  -- Without call targets, the arms may call the functions of `lean.h` with a header row.
  let scalarHeaders ← if readsCandidate && !scalarReads && !countedReads &&
      targetNames.isEmpty && !headerNames.isEmpty then
      armsAfterFieldReads { context with targetNames := headerNames } cases
    else pure false
  let scalarReads := scalarReads || scalarHeaders
  unless scalarReads || otherCases || others.isEmpty ||
      cases.alts.all (scalarCasesOnly #[] ·.getCode) do
    return none
  let others := if scalarReads || otherCases then others else []
  let mut headerCalls := scalarHeaders
  unless holes.isEmpty || scalarReads || countedReads do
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
        !Module.persistentCounts code && !scalarReads && !countedReads, scalarReads,
      countedReads, others, members, trees }

end CertiLean.Tactic.Certify.Shaped
