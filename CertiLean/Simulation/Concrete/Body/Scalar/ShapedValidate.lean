/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.FieldShaped
public import CertiLean.Simulation.Concrete.Body.Scalar.LetCheck
public import CertiLean.Simulation.Concrete.Body.Scalar.Member
public import CertiLean.Simulation.Concrete.Body.Scalar.Shaped
public import CertiLean.Simulation.Concrete.Body.ShapedValidate

/-!
# The validator of bodies with scalar and `size_t` field reads

`BodyModule.validateScalarShaped counted profile module layer getters shapes claims P calls
memberCalls externCalls callee witness code` is a Boolean function, evaluated by the kernel, that
checks a body `code` of the generated function `callee` against a witness `witness`
(`ScalarShapedWitness`), the shape context `shapes` and the claim context `claims`. Its soundness
theorem, `BodyModule.validateScalarShaped_sound`, concludes `ScalarShapedReadyWith … counted`; at
`counted = true` the validator rejects the `memberLet` and `externCall` nodes, and the calls of
members (`MemberCalls … true`) refine from `ScalarCallReady true`, with the counts.

* `ScalarShapedWitness.shaped w`: the body passes `BodyModule.validateShaped` with the witness `w`;
* `ScalarShapedWitness.objectTag arms`: the body is an object `cases` that passes
  `checkObjectCases`, the object-tag layer `layer` is given, and the alternatives pass the check
  against `arms`, one witness per alternative;
* `ScalarShapedWitness.projection next`: the body is a `let y := sproj[n, k] x` at a scalar field
  type (`scalarFieldTypeOf?`) with `k` a multiple of the field's width and `8 * n + k < 2 ^ 32`,
  at little-endian primitives, or a `let y := uproj[i] x` at the type `usize` with `i < 2 ^ 31`,
  with the projection identifiers, the generated-main definitions and the composite environment of
  the profile, the scalar getters `getters`, and no claim of `shapes` or `claims` for the
  destination, and its continuation passes the check against `next`;
* `ScalarShapedWitness.objectProjection next`: the body is a `let y := x.i` (`oproj`) that passes
  `BodyProfile.checkValue`, whose claims follow from those of the object (`projectionClaimed`),
  and its continuation passes the check against `next`;
* `ScalarShapedWitness.scalarCases arms`: the body is a `cases` that passes `checkCases` (its
  discriminant has the type `UInt8` when the emitter lowers it to a C `if`, `checkCases_uint8`,
  and a type that emits as `uint8_t` when it lowers it to a `switch`), and the alternatives pass
  the check against `arms`, one witness per alternative;
* `ScalarShapedWitness.memberLet index next`: the body is a `let y := g x₁ … xₙ` of a member `g`
  that passes `BodyModule.checkMemberLet` with the calls of members `memberCalls` (`MemberCalls`:
  the members refine their bodies from and to `ScalarHeapReady` and keep the claims on field
  paths), and its continuation passes the check against `next`;
* `ScalarShapedWitness.memberTail index`: the body is `let y := g x₁ … xₙ; return y` for a member
  `g` and passes `BodyModule.checkMemberTail` with the calls of members `memberCalls`;
* `ScalarShapedWitness.scalarLiteral next`: the body is a `let` of a scalar literal that passes
  `BodyProfile.checkScalarLiteralLet` (the profile has the literal refinement, the literal's shape
  implies the claim of `shapes` for the destination and `claims` has none for it), and its
  continuation passes the check against `next`;
* `ScalarShapedWitness.externCall index next`: the body is a non-tail `let y := f x₁ … xₙ` of a
  standard extern `f` with a header row that passes `BodyModule.checkExternLet` in the call table
  of `module`, whose calls refine from and to `ScalarHeapReady` (`externCalls`), and its
  continuation passes the check against `next`;
* `ScalarShapedWitness.naturalLiteral next`: the body is a `let` of a natural literal that passes
  `BodyProfile.checkNaturalLiteralLet` (below `2 ^ 32`, at an object type, the profile has the
  literal header and refinement, and the contexts ask of the destination as for a scalar
  literal), and its continuation passes the check against `next`.

The results hold for every profile, call table, layer, shape context, claim context, module, calls
of members, refinement of the calls of the call table and generated callee.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.SemanticBridge (caseAlternativesUseSwitch)
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ConstructorLayout ClaimContext
  projectionClaimed)

/--
`ScalarShapedWitness` is the witness of a body with scalar and `size_t` field reads: `shaped w`
for a body that `BodyModule.validateShaped` accepts with the witness `w`, `objectTag arms` for an
object `cases` with one witness per alternative, `projection next` for a `let` of a scalar or
`size_t` field read followed by a body with the witness `next`, `objectProjection next` for a
`let` of an object projection followed by a body with the witness `next`, `scalarCases arms`
for a `cases` on a byte, with one witness per alternative, `memberLet index next` for a `let` of a
call of a member at the position `index` of the members' call table followed by a body with the
witness `next`, `memberTail index` for a tail call of a member, `scalarLiteral next` for a `let`
of a scalar literal followed by a body with the witness `next`, `externCall index next` for a
`let` of a call of a standard extern at the position `index` of the call table followed by a body
with the witness `next`, and `naturalLiteral next` for a `let` of a small natural literal followed
by a body with the witness `next`.
-/
inductive ScalarShapedWitness : Type where
  | shaped (witness : ShapedWitness)
  | objectTag (arms : List ScalarShapedWitness)
  | projection (next : ScalarShapedWitness)
  | objectProjection (next : ScalarShapedWitness)
  | scalarCases (arms : List ScalarShapedWitness)
  | memberLet (index : Nat) (next : ScalarShapedWitness)
  | memberTail (index : Nat)
  | scalarLiteral (next : ScalarShapedWitness)
  | externCall (index : Nat) (next : ScalarShapedWitness)
  | naturalLiteral (next : ScalarShapedWitness)

/-- `scalarMemberPost counted`: the postcondition of the claims of the members in `MemberCalls`:
`ScalarHeapReady` at `counted = false`, which the `let` of a call of a member asks, and nothing at
`counted = true`, where the validator takes only tail calls of members. -/
def scalarMemberPost : Bool → BlockAllocation → Runtime.State → Memory.State → Prop
  | false => ScalarHeapReady
  | true => fun _ _ _ => True

/-- `MemberCalls program runtime projectionIds P primitives claims counted`: the calls of members
that the `memberLet` and `memberTail` nodes of `ScalarShapedWitness` check. It is a shape signature
under which the closed calls of the module `P` over `primitives` are shaped (`ShapedCalls`),
primitives `base` whose partial applications at the arities of `P` are `primitives`, a call table
`table` of the members with a module `module` over it, and the parameter claims `memberClaims` of
each member, such that no call of `base` answers a name of `table`, every declaration of `P` with a
name that `table` maps to a function has a body that the function refines from `ScalarCallReady
counted` to `scalarMemberPost counted` (from and to `ScalarHeapReady` at `counted = false`) from the
parameter shapes and claims of its name (`MemberCallRefinesWith`), and, at `counted = false`, every
closed call of such a name keeps each claim of `claims` on a nonempty field path of the value of its
local. These are the premises of `BodyModule.checkMemberLet_sound` and
`BodyModule.checkMemberTail_sound`; the validator checks a `memberLet` node only at
`counted = false`. -/
structure MemberCalls (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (claims : ClaimContext) (counted : Bool)
    extends ShapedCalls P primitives where
  /-- The primitives without the partial applications of `P`. -/
  base : Runtime.Primitives
  /-- `primitives` are `base` with the partial applications at the arities of `P`. -/
  primitives_eq : primitives = base.withPartialApply (GlobalInfo.ofDecls P)
  /-- The call table of the members. -/
  table : Name → Option Clight.Function
  /-- The call targets of the members. -/
  module : BodyModule program table
  /-- The parameter claims of each member. -/
  memberClaims : Name → ClaimContext
  /-- No call of `base` answers a name of the table. -/
  notPrimitive :
    ∀ name function, table name = some function →
      ∀ values state finalState result, ¬ base.call name values state finalState result
  /-- Every declaration of `P` with a name of the table has a body that the function of the name
  refines from `ScalarCallReady counted` to `scalarMemberPost counted`. -/
  refines :
    ∀ name function, table name = some function → ∀ d ∈ P, d.name = name →
      ∃ body, d.value = .code body ∧
        MemberCallRefinesWith (ScalarCallReady counted) (scalarMemberPost counted) program runtime
          projectionIds base (signature.locals name) (memberClaims name) P function d body
  /-- At `counted = false`, every closed call of a name of the table keeps each claim of `claims`
  on a nonempty field path of the value of its local. -/
  pathsKept :
    counted = false → ∀ name function, table name = some function →
    ∀ values state finalState result,
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name values state finalState result →
        ∀ ⦃localId path shape value⦄, (path, shape) ∈ claims localId → path ≠ [] →
          state.read localId = some value →
          CertiLean.Simulation.Concrete.Heap.PathShaped state.heap shape path value →
            CertiLean.Simulation.Concrete.Heap.PathShaped finalState.heap shape path value

/-- `scalarFieldTypeOf? type`: the scalar field type whose supported type has the expression
`type`, if any. -/
def scalarFieldTypeOf? (type : Expr) : Option ScalarFieldType :=
  match SupportedType.ofExpr? type with
  | some .float => some .float
  | some .float32 => some .float32
  | some .uint8 => some .uint8
  | some .uint16 => some .uint16
  | some .uint32 => some .uint32
  | some .uint64 => some .uint64
  | _ => none

/-- `scalarFieldTypeOf?` is sound: the scalar field type it finds has the expression `type`. -/
theorem scalarFieldTypeOf?_sound {type : Expr} {fieldType : ScalarFieldType}
    (found : scalarFieldTypeOf? type = some fieldType) : fieldType.supported.expr = type := by
  unfold scalarFieldTypeOf? at found
  split at found <;> cases found <;>
    exact SupportedType.ofExpr?_eq_some_iff.mp (by assumption)

/-- `isUSizeType type`: `type` is the expression of the supported type `usize`. -/
def isUSizeType (type : Expr) : Bool :=
  match SupportedType.ofExpr? type with
  | some .usize => true
  | _ => false

/-- `isUSizeType` is sound. -/
theorem isUSizeType_sound {type : Expr} (checked : isUSizeType type = true) :
    SupportedType.usize.expr = type := by
  unfold isUSizeType at checked
  split at checked
  · exact SupportedType.ofExpr?_eq_some_iff.mp (by assumption)
  · cases checked

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives}

/-- `profile.checkFieldRead getters shapes declaration`: the value of `declaration` is a
`sproj[n, k] x` at a scalar field type with `k` a multiple of the field's width and
`8 * n + k < 2 ^ 32`, with the little-endian byte order of the profile, or a `uproj[i] x` at the
type `usize` with `i < 2 ^ 31`; the profile gives the projection identifiers, the generated-main
definitions and the composite environment, `getters` is given, and `shapes` claims nothing for the
destination. -/
def BodyProfile.checkFieldRead
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (getters : Option (PLift (GetterMembers program))) (shapes : ShapeContext)
    (declaration : LetDecl .impure) : Bool :=
  profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
    profile.composites.isSome && getters.isSome && (shapes declaration.fvarId).isNone &&
    match declaration.value with
    | .sproj wordIndex offset _ =>
        match scalarFieldTypeOf? declaration.type with
        | some fieldType =>
            profile.littleEndian.isSome &&
              decide (offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0) &&
              decide (8 * wordIndex + offset < UInt32.size)
        | none => false
    | .uproj index _ => isUSizeType declaration.type && decide (index < 2 ^ 31)
    | _ => false

end

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext} {claims : ClaimContext}

/-- `BodyProfile.checkFieldRead` is sound: a `let` that passes it, whose destination has no claim
of `claims`, followed by a certified body, is certified. -/
theorem BodyProfile.checkFieldRead_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {getters : Option (PLift (GetterMembers program))}
    {declaration : LetDecl .impure} {next : Code .impure} {counted : Bool}
    (checked : profile.checkFieldRead getters shapes declaration = true)
    (noClaims : claims declaration.fvarId = [])
    (nextReady :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted next) :
    ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
      shapes claims counted (.let declaration next) := by
  unfold BodyProfile.checkFieldRead at checked
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
    ⟨⟨getterMembers⟩, _⟩⟩, unclaimed⟩, value⟩ := checked
  split at value
  · rename_i wordIndex offset objectId valueShape
    split at value
    · rename_i fieldType found
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at value
      obtain ⟨⟨⟨⟨littleEndian⟩, _⟩, aligned⟩, fit⟩ := value
      exact .scalarProjection projectionIds_eq certificate composites_eq getterMembers littleEndian
        valueShape (scalarFieldTypeOf?_sound found) aligned fit unclaimed noClaims nextReady
    · cases value
  · rename_i index objectId valueShape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at value
    obtain ⟨typed, bound⟩ := value
    exact .usizeProjection projectionIds_eq certificate composites_eq getterMembers valueShape
      (isUSizeType_sound typed) bound unclaimed noClaims nextReady
  · cases value

end

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

mutual

/-- `module.validateScalarShaped counted profile layer getters shapes claims P calls memberCalls
externCalls callee witness code`: the witness `witness` matches the body `code`, every `shaped` node
passes `BodyModule.validateShaped`, every `objectTag` node is an object `cases` that passes
`checkObjectCases`, with an object-tag layer, every `projection` node is a `let` that passes
`BodyProfile.checkFieldRead` with no claim of `claims` for the destination, every `objectProjection`
node is a `let` of an object projection that passes `BodyProfile.checkValue` whose claims follow
from those of the object (`projectionClaimed`), every `scalarCases` node is a `cases` that passes
`checkCases`, and, with calls of members `memberCalls`, every `memberLet` node is a `let` that
passes `BodyModule.checkMemberLet` and every `memberTail` node a body that passes
`BodyModule.checkMemberTail`, in the members' module, signature and claims, every `scalarLiteral`
node is a `let` that passes `BodyProfile.checkScalarLiteralLet`, every `naturalLiteral` node is a
`let` that passes `BodyProfile.checkNaturalLiteralLet`, and, with a refinement
`externCalls` of the calls of the call table from and to `ScalarHeapReady`, every `externCall` node
is a `let` that passes `BodyModule.checkExternLet` in `module`. At `counted = true` it rejects every
`memberLet` and `externCall` node. -/
def BodyModule.validateScalarShaped (counted : Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (getters : Option (PLift (GetterMembers program))) (shapes : ShapeContext)
    (claims : ClaimContext) (P : List (Decl .impure)) (calls : Option (ShapedCalls P primitives))
    (memberCalls : Option (MemberCalls program runtime projectionIds P primitives claims counted))
    (externCalls :
      Option (PLift (CallsRefineAt ScalarHeapReady program runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))))
    (callee : GeneratedCallee program runtime) : ScalarShapedWitness → Code .impure → Bool
  | .shaped witness, code => module.validateShaped profile layer shapes P calls callee witness code
  | .objectTag arms, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          layer.isSome &&
            checkObjectCases callee.directContext shapes discriminant &&
            BodyModule.validateScalarShapedArms counted profile module layer getters shapes claims P
              calls memberCalls externCalls callee arms alternatives.toList
      | _ => false
  | .projection next, code =>
      match code with
      | .let declaration rest =>
          profile.checkFieldRead getters shapes declaration &&
            (claims declaration.fvarId).isEmpty &&
            BodyModule.validateScalarShaped counted profile module layer getters shapes claims P
              calls memberCalls externCalls callee next rest
      | _ => false
  | .objectProjection next, code =>
      match code with
      | .let declaration rest =>
          match declaration.value with
          | .oproj index objectId =>
              profile.checkValue declaration &&
                projectionClaimed shapes claims declaration.fvarId index objectId &&
                BodyModule.validateScalarShaped counted profile module layer getters shapes claims P
                  calls memberCalls externCalls callee next rest
          | _ => false
      | _ => false
  | .scalarCases arms, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          checkCases callee.toJoinedCallee discriminant alternatives.toList &&
            BodyModule.validateScalarShapedArms counted profile module layer getters shapes claims P
              calls memberCalls externCalls callee arms alternatives.toList
      | _ => false
  | .memberLet index next, code =>
      match code with
      | .let declaration rest =>
          !counted && memberCalls.any (fun members =>
              members.module.checkMemberLet profile P callee index members.signature shapes claims
                members.memberClaims declaration rest) &&
            BodyModule.validateScalarShaped counted profile module layer getters shapes claims P
              calls memberCalls externCalls callee next rest
      | _ => false
  | .memberTail index, code =>
      memberCalls.any fun members =>
        members.module.checkMemberTail profile P callee index members.signature shapes claims
          members.memberClaims code
  | .scalarLiteral next, code =>
      match code with
      | .let declaration rest =>
          profile.checkScalarLiteralLet shapes claims declaration &&
            BodyModule.validateScalarShaped counted profile module layer getters shapes claims P
              calls memberCalls externCalls callee next rest
      | _ => false
  | .externCall index next, code =>
      match code with
      | .let declaration rest =>
          !counted && externCalls.isSome &&
            module.checkExternLet profile P callee index shapes claims declaration rest &&
            BodyModule.validateScalarShaped counted profile module layer getters shapes claims P
              calls memberCalls externCalls callee next rest
      | _ => false
  | .naturalLiteral next, code =>
      match code with
      | .let declaration rest =>
          profile.checkNaturalLiteralLet shapes claims declaration &&
            BodyModule.validateScalarShaped counted profile module layer getters shapes claims P
              calls memberCalls externCalls callee next rest
      | _ => false
  termination_by structural witness => witness

/-- `module.validateScalarShapedArms counted profile layer getters shapes claims P calls
memberCalls externCalls callee arms alternatives`: one witness of `arms` for each alternative of
`alternatives`, in order, and each passes `BodyModule.validateScalarShaped`. -/
def BodyModule.validateScalarShapedArms (counted : Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (getters : Option (PLift (GetterMembers program))) (shapes : ShapeContext)
    (claims : ClaimContext) (P : List (Decl .impure)) (calls : Option (ShapedCalls P primitives))
    (memberCalls : Option (MemberCalls program runtime projectionIds P primitives claims counted))
    (externCalls :
      Option (PLift (CallsRefineAt ScalarHeapReady program runtime projectionIds P functions
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))))
    (callee : GeneratedCallee program runtime) :
    List ScalarShapedWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      BodyModule.validateScalarShaped counted profile module layer getters shapes claims P calls
        memberCalls externCalls callee arm
          alternative.getCode &&
        BodyModule.validateScalarShapedArms counted profile module layer getters shapes claims P
          calls memberCalls externCalls callee arms alternatives
  | _, _ => false
  termination_by structural arms => arms

end

end

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext} {claims : ClaimContext}

mutual

/-- **The soundness of the validator of bodies with scalar and `size_t` field reads.** For every
profile, call table, object-tag layer, getters, shape context, claim context, module `P`, shaped
calls, `counted`, calls of members (`MemberCalls … counted`), refinement of the calls of the call
table, generated callee `callee` and body `code`, a witness that passes
`BodyModule.validateScalarShaped counted` certifies `code` (`ScalarShapedReadyWith … counted`): its
member nodes by `BodyModule.checkMemberLet_sound` and
`BodyModule.checkMemberTail_sound`, its scalar literal nodes by
`BodyProfile.checkScalarLiteralLet_sound` and its extern call nodes by
`BodyModule.checkExternLet_sound`. -/
theorem BodyModule.validateScalarShaped_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {getters : Option (PLift (GetterMembers program))}
    {calls : Option (ShapedCalls P primitives)}
    {counted : Bool}
    {memberCalls : Option (MemberCalls program runtime projectionIds P primitives claims counted)}
    {externCalls} :
    ∀ (witness : ScalarShapedWitness) (code : Code .impure),
      module.validateScalarShaped counted profile layer getters shapes claims P calls
        memberCalls externCalls callee witness code =
          true →
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims counted code
  | .shaped witness, code, checked =>
      .shaped (BodyModule.validateShaped_sound witness code checked)
  | .objectTag arms, code, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true] at checked
          obtain ⟨⟨layerSome, objectChecked⟩, armsChecked⟩ := checked
          obtain ⟨objectLayer, _⟩ := Option.isSome_iff_exists.mp layerSome
          obtain ⟨_, _, lookup, objectType, shape⟩ := checkObjectCases_sound objectChecked
          exact .objectTag objectLayer lookup objectType shape
            (BodyModule.validateScalarShapedArms_sound arms alternatives armsChecked)
      | _ => simp [BodyModule.validateScalarShaped] at checked
  | .projection next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true, List.isEmpty_iff]
            at checked
          obtain ⟨⟨readChecked, noClaims⟩, nextChecked⟩ := checked
          exact BodyProfile.checkFieldRead_sound readChecked noClaims
            (BodyModule.validateScalarShaped_sound next rest nextChecked)
      | _ => simp [BodyModule.validateScalarShaped] at checked
  | .objectProjection next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped] at checked
          split at checked
          · rename_i index objectId valueShape
            simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true,
              Option.isSome_iff_exists] at checked
            obtain ⟨⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
              objectType⟩, claimed⟩, nextChecked⟩ := checked
            exact .objectProjection projectionIds_eq certificate composites_eq valueShape objectType
              claimed (BodyModule.validateScalarShaped_sound next rest nextChecked)
          · cases checked
      | _ => simp [BodyModule.validateScalarShaped] at checked
  | .scalarCases arms, code, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true] at checked
          obtain ⟨casesChecked, armsChecked⟩ := checked
          have armsReady :=
            BodyModule.validateScalarShapedArms_sound arms alternatives armsChecked
          cases route : caseAlternativesUseSwitch alternatives with
          | false => exact .scalarIf (checkCases_uint8 casesChecked route) route armsReady
          | true =>
              unfold checkCases at casesChecked
              split at casesChecked
              · rename_i type lookup
                split at casesChecked
                · split at casesChecked
                  · rename_i uint8
                    exact .scalarSwitch lookup uint8 route armsReady
                  · cases casesChecked
                · rename_i other
                  exact absurd (route.symm.trans other) (by decide)
              · cases casesChecked
      | _ => simp [BodyModule.validateScalarShaped] at checked
  | .memberLet index next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true, Option.any_eq_true,
            Bool.not_eq_true'] at checked
          obtain ⟨⟨plain, members, _, memberChecked⟩, nextChecked⟩ := checked
          have nextReady := BodyModule.validateScalarShaped_sound next rest nextChecked
          subst plain
          exact BodyModule.checkMemberLet_sound members.primitives_eq members.notPrimitive
            members.refines members.callsShaped (members.pathsKept rfl) memberChecked nextReady
      | _ => simp [BodyModule.validateScalarShaped] at checked
  | .memberTail index, code, checked => by
      simp only [BodyModule.validateScalarShaped, Option.any_eq_true] at checked
      obtain ⟨members, _, memberChecked⟩ := checked
      exact BodyModule.checkMemberTail_sound members.primitives_eq members.notPrimitive
        members.refines code memberChecked
  | .scalarLiteral next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true] at checked
          exact BodyProfile.checkScalarLiteralLet_sound checked.1
            (BodyModule.validateScalarShaped_sound next rest checked.2)
      | _ => simp [BodyModule.validateScalarShaped] at checked
  | .externCall index next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true, Option.isSome_iff_exists,
            Bool.not_eq_true'] at checked
          obtain ⟨⟨⟨plain, ⟨refines⟩, _⟩, externChecked⟩, nextChecked⟩ := checked
          have nextReady := BodyModule.validateScalarShaped_sound next rest nextChecked
          subst plain
          exact BodyModule.checkExternLet_sound refines externChecked nextReady
      | _ => simp [BodyModule.validateScalarShaped] at checked
  | .naturalLiteral next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateScalarShaped, Bool.and_eq_true] at checked
          exact BodyProfile.checkNaturalLiteralLet_sound checked.1
            (BodyModule.validateScalarShaped_sound next rest checked.2)
      | _ => simp [BodyModule.validateScalarShaped] at checked
  termination_by structural witness => witness

/-- `BodyModule.validateScalarShapedArms` is sound: alternatives that pass the check against the
witnesses `arms` have certified bodies. -/
theorem BodyModule.validateScalarShapedArms_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {getters : Option (PLift (GetterMembers program))}
    {calls : Option (ShapedCalls P primitives)}
    {counted : Bool}
    {memberCalls : Option (MemberCalls program runtime projectionIds P primitives claims counted)}
    {externCalls} :
    ∀ (arms : List ScalarShapedWitness) (alternatives : List (Alt .impure)),
      module.validateScalarShapedArms counted profile layer getters shapes claims P calls
          memberCalls externCalls callee arms alternatives = true →
        ∀ alternative ∈ alternatives,
          ScalarShapedReadyWith certified program runtime projectionIds P primitives functions
            callee shapes claims counted alternative.getCode
  | [], [], _ => fun _ member => nomatch member
  | [], _ :: _, checked => by simp [BodyModule.validateScalarShapedArms] at checked
  | _ :: _, [], checked => by simp [BodyModule.validateScalarShapedArms] at checked
  | arm :: arms, first :: alternatives, checked => by
      simp only [BodyModule.validateScalarShapedArms, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact BodyModule.validateScalarShaped_sound arm _ checked.1
      · exact BodyModule.validateScalarShapedArms_sound arms alternatives checked.2 alternative
          later
  termination_by structural arms => arms

end

end

end CertiLean.CompCert.V318.Concrete.Runtime
