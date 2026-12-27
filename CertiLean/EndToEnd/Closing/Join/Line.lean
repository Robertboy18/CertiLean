/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Callee
public import CertiLean.EndToEnd.Closing.Line

import all Lean.Compiler.LCNF.Basic

/-!
# The bodies of the line route with join points and object stores

A joined callee (`JoinedCallee`) asks three facts of its body beyond the function-section
certificate of the recording: its self calls have ready arguments, it has no partial-application
obligation in the generated function, and it is ready for the compiler (`CodeReady`) under a
global table that the emitter context covers. `LineReady` gives them for bodies without join
points; `JoinLineReady` gives them for bodies that may also declare join points anywhere, jump to
them, store objects and tags into objects and free objects, as the reset blocks of Lean's
`expandResetReuse` do.

`JoinLineReady values globals seen bound joins code` admits the nodes of `LineReady` (with
`let` values that pass the test `values`), join declarations whose join point and parameters are
not in `seen`, whose body is again such a body with the parameters bound and whose continuation
may jump to the join point, jumps to a join point of `joins` with as many arguments as its
parameters, object stores (`oset`) of an argument, tag stores (`setTag`) of a tag within the
limits `RuntimeLimits.lean64` and frees (`del`), into variables of `bound`. Every `let` and join
declaration binds a variable not in `seen`. The line route uses the test `lineValueCheck globals`,
which admits no partial application; the counted route also admits those
(`Input.routeValueCheck`).

* `joinLineCheck` decides it (`JoinLineReady.of_joinLineCheck`); the kernel evaluates it on a
  closed body.
* `JoinLineReady.localPartialApplicationsReady` and `JoinLineReady.codeReady_parameters` are two
  of the three facts, for a test `values` that gives them for one `let` value; the third, that the
  self calls have ready arguments, is `Closing.selfCallsCheck` (`selfCallsReady_of_selfCallsCheck`),
  as on the line route.
* `joinLineGlobals context code` is the global table of a body: the arity of each function that
  `context` resolves with a supported signature, and the tags of the constructors of the
  `cases` blocks anywhere in the body, join bodies included (`joinLineConstructors`); `context`
  covers it (`contextCoversGlobals_joinLineGlobals`).

For an input (`Closing.Input`):

* `Input.joinLineCalleeCheck` is the check of the input: the entry checks of the callee route,
  `joinLineCheck` on the body from the parameters that are not void, at the table
  `joinLineGlobals`, and `selfCallsCheck` on the body at the current function and its
  parameters;
* `Input.JoinLineCalleeReady` is the readiness it gives (`Input.of_joinLineCalleeCheck`,
  `Input.of_joinLineCalleeCheck_of_evaluation_eq`) and `JoinLineCalleeReady.joinedCallee` the
  joined callee of the declaration, at every checked program with the input of the certified
  one and every runtime interface.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

/-! ## The global table of a body -/

mutual

/-- The constructors named by the alternatives of the `cases` blocks of a body, through every
node with a continuation and through the bodies of its join declarations. -/
def joinLineConstructors : Code .impure → List CtorInfo
  | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next
  | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next =>
      joinLineConstructors next
  | .jp ⟨_, _, _, _, value⟩ next => joinLineConstructors value ++ joinLineConstructors next
  | .cases (.mk _ _ _ alternatives) => joinLineAlternativeArrayConstructors alternatives
  | _ => []

/-- The constructors named by alternatives and by the `cases` blocks of their arms. -/
def joinLineAlternativeArrayConstructors : Array (Alt .impure) → List CtorInfo
  | ⟨alternatives⟩ => joinLineAlternativeListConstructors alternatives

/-- The constructors named by alternatives and by the `cases` blocks of their arms. -/
def joinLineAlternativeListConstructors : List (Alt .impure) → List CtorInfo
  | [] => []
  | alternative :: alternatives =>
      joinLineAlternativeConstructors alternative ++ joinLineAlternativeListConstructors alternatives

/-- The constructor an alternative names, if any, and those of the `cases` blocks of its arm. -/
def joinLineAlternativeConstructors : Alt .impure → List CtorInfo
  | .alt _ _ code _ => joinLineConstructors code
  | .ctorAlt info code _ => info :: joinLineConstructors code
  | .default code => joinLineConstructors code

end

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/--
The global table of a body with join points in the emitter context `context`: the arity
`lineArity context` of each function, and for the name of a constructor the tags of the
constructors of the body's `cases` blocks (`joinLineConstructors`) whose names have its type key
(`constructorTypeKey`), the keys compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`).
-/
def joinLineGlobals (context : Direct.Context) (code : Code .impure) : GlobalInfo where
  functionArity := lineArity context
  constructorTags name :=
    ((joinLineConstructors code).filter fun info =>
      constructorTypeKey info.name == constructorTypeKey name).map (·.cidx)

end ByteComparisons

/-- The emitter context covers the global table `joinLineGlobals` of every body. -/
theorem contextCoversGlobals_joinLineGlobals (context : Direct.Context) (code : Code .impure) :
    Readiness.ContextCoversGlobals context (joinLineGlobals context code) :=
  contextCoversGlobals_of_functionArity rfl

/-! ## The bodies of the route -/

/--
A body of the line route with join points, from the variables `seen` it may not bind, the
variables `bound` it may read and the join points `joins` with their arities it may jump to:
`let`s whose values pass the test `values`, from the variables that they may read and the type of
the `let`, and bind variables not in `seen`; join
declarations whose join point and parameters (`joinParamsCheck`) are not in `seen`, whose body is
again such a body with the parameters seen and bound, and whose continuation is one with the join
point seen and added to `joins`; jumps to a join point of `joins` with as many arguments as its
parameters, reading variables of `bound`; `cases` blocks on a variable of `bound` that meet the tag
conditions `CasesReady globals`, whose explicit alternatives name constructors within the limits
`RuntimeLimits.lean64` and whose arms are again such bodies; `inc` and single `dec` instructions,
scalar sets (`sset`) at a stored scalar type, `USize` sets (`uset`), object stores (`oset`), tag
stores (`setTag`) of a tag within the limits and frees (`del`), on variables of `bound`; `return`
of a variable of `bound`, and `unreachable`.
-/
inductive JoinLineReady (values : List FVarId → Expr → LetValue .impure → Bool)
    (globals : GlobalInfo) :
    List FVarId → List FVarId → List (FVarId × Nat) → Code .impure → Prop where
  | return {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      (member : fvarId ∈ bound) :
      JoinLineReady values globals seen bound joins (.return fvarId)
  | unreachable {seen bound : List FVarId} {joins : List (FVarId × Nat)} {type : Expr} :
      JoinLineReady values globals seen bound joins (.unreach type)
  | letDecl {seen bound : List FVarId} {joins : List (FVarId × Nat)}
      {declaration : LetDecl .impure} {next : Code .impure}
      (fresh : seen.contains declaration.fvarId = false)
      (value : values bound declaration.type declaration.value = true)
      (nextReady : JoinLineReady values globals (declaration.fvarId :: seen)
        (declaration.fvarId :: bound) joins next) :
      JoinLineReady values globals seen bound joins (.let declaration next)
  | joinPoint {seen bound : List FVarId} {joins : List (FVarId × Nat)}
      {declaration : FunDecl .impure} {next : Code .impure}
      (fresh : seen.contains declaration.fvarId = false)
      (parameters : joinParamsCheck (declaration.fvarId :: seen) declaration.params.toList = true)
      (bodyReady : JoinLineReady values globals
        (declaration.params.toList.map (·.fvarId) ++ seen)
        (declaration.params.toList.map (·.fvarId) ++ bound) joins declaration.value)
      (nextReady : JoinLineReady values globals (declaration.fvarId :: seen) bound
        ((declaration.fvarId, declaration.params.size) :: joins) next) :
      JoinLineReady values globals seen bound joins (.jp declaration next)
  | jump {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {arguments : Array (Arg .impure)}
      (declared : joinDeclared fvarId arguments.size joins = true)
      (argumentsReady : argumentsCheck bound arguments = true) :
      JoinLineReady values globals seen bound joins (.jmp fvarId arguments)
  | cases {seen bound : List FVarId} {joins : List (FVarId × Nat)} {cases : Cases .impure}
      (discriminant : cases.discr ∈ bound)
      (tags : CasesReady globals cases)
      (constructorsReady : ∀ alternative ∈ cases.alts.toList, ∀ info,
        AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info)
      (arms : ∀ alternative ∈ cases.alts.toList,
        JoinLineReady values globals seen bound joins alternative.getCode) :
      JoinLineReady values globals seen bound joins (.cases cases)
  | increment {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {count : Nat} {check persistent : Bool} {next : Code .impure} (member : fvarId ∈ bound)
      (nextReady : JoinLineReady values globals seen bound joins next) :
      JoinLineReady values globals seen bound joins (.inc fvarId count check persistent next)
  | decrement {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {count : Nat} {check persistent : Bool} {objects : Option Nat} {next : Code .impure}
      (member : fvarId ∈ bound) (count_eq : count = 1)
      (nextReady : JoinLineReady values globals seen bound joins next) :
      JoinLineReady values globals seen bound joins
        (.dec fvarId count check persistent objects next)
  | scalarSet {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {index offset : Nat} {valueId : FVarId} {type : Expr} {next : Code .impure}
      (object : fvarId ∈ bound) (value : valueId ∈ bound) (stored : StoredScalarType type)
      (nextReady : JoinLineReady values globals seen bound joins next) :
      JoinLineReady values globals seen bound joins (.sset fvarId index offset valueId type next)
  | usizeSet {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {index : Nat} {valueId : FVarId} {next : Code .impure} (object : fvarId ∈ bound)
      (value : valueId ∈ bound) (nextReady : JoinLineReady values globals seen bound joins next) :
      JoinLineReady values globals seen bound joins (.uset fvarId index valueId next)
  | objectSet {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {index : Nat} {value : Arg .impure} {next : Code .impure} (object : fvarId ∈ bound)
      (valueReady : argumentsCheck bound #[value] = true)
      (nextReady : JoinLineReady values globals seen bound joins next) :
      JoinLineReady values globals seen bound joins (.oset fvarId index value next)
  | setTag {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {tag : Nat} {next : Code .impure} (object : fvarId ∈ bound)
      (tagReady : tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (nextReady : JoinLineReady values globals seen bound joins next) :
      JoinLineReady values globals seen bound joins (.setTag fvarId tag next)
  | delete {seen bound : List FVarId} {joins : List (FVarId × Nat)} {fvarId : FVarId}
      {next : Code .impure} (member : fvarId ∈ bound)
      (nextReady : JoinLineReady values globals seen bound joins next) :
      JoinLineReady values globals seen bound joins (.del fvarId next)

/-! ## The check -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

mutual

/-- Whether a body is a body of the line route with join points (`JoinLineReady`), with the test
`values` of the `let` values. The variables are compared by the UTF-8 bytes of their names
(`EmitC.Utf8.FVarId.bytesBEq`). -/
def joinLineCheck (values : List FVarId → Expr → LetValue .impure → Bool) (globals : GlobalInfo) :
    List FVarId → List FVarId → List (FVarId × Nat) → Code .impure → Bool
  | _, bound, _, .return fvarId => bound.contains fvarId
  | _, _, _, .unreach _ => true
  | seen, bound, joins, .let declaration next =>
      !seen.contains declaration.fvarId &&
        values bound declaration.type declaration.value &&
        joinLineCheck values globals (declaration.fvarId :: seen) (declaration.fvarId :: bound)
          joins next
  | seen, bound, joins, .jp ⟨fvarId, _, params, _, value⟩ next =>
      !seen.contains fvarId && joinParamsCheck (fvarId :: seen) params.toList &&
        joinLineCheck values globals (params.toList.map (·.fvarId) ++ seen)
          (params.toList.map (·.fvarId) ++ bound) joins value &&
        joinLineCheck values globals (fvarId :: seen) bound ((fvarId, params.size) :: joins) next
  | _, bound, joins, .jmp fvarId arguments =>
      joinDeclared fvarId arguments.size joins && argumentsCheck bound arguments
  | seen, bound, joins, .cases (.mk typeName resultType discriminant alternatives) =>
      bound.contains discriminant &&
        casesCheck globals (.mk typeName resultType discriminant alternatives) &&
        joinLineCheckAlternatives values globals seen bound joins alternatives
  | seen, bound, joins, .inc fvarId _ _ _ next =>
      bound.contains fvarId && joinLineCheck values globals seen bound joins next
  | seen, bound, joins, .dec fvarId count _ _ _ next =>
      bound.contains fvarId && decide (count = 1) &&
        joinLineCheck values globals seen bound joins next
  | seen, bound, joins, .sset fvarId _ _ valueId type next =>
      bound.contains fvarId && bound.contains valueId && storedScalarType? type &&
        joinLineCheck values globals seen bound joins next
  | seen, bound, joins, .uset fvarId _ valueId next =>
      bound.contains fvarId && bound.contains valueId &&
        joinLineCheck values globals seen bound joins next
  | seen, bound, joins, .oset fvarId _ value next =>
      bound.contains fvarId && argumentsCheck bound #[value] &&
        joinLineCheck values globals seen bound joins next
  | seen, bound, joins, .setTag fvarId tag next =>
      bound.contains fvarId && decide (tag ≤ RuntimeLimits.lean64.maxCtorTag) &&
        joinLineCheck values globals seen bound joins next
  | seen, bound, joins, .del fvarId next =>
      bound.contains fvarId && joinLineCheck values globals seen bound joins next
  | _, _, _, .fun .. => false

/-- Whether every alternative passes `joinLineCheckAlternative`. -/
def joinLineCheckAlternatives (values : List FVarId → Expr → LetValue .impure → Bool)
    (globals : GlobalInfo) (seen bound : List FVarId) (joins : List (FVarId × Nat)) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => joinLineCheckAlternativeList values globals seen bound joins alternatives

/-- Whether every alternative of a list passes `joinLineCheckAlternative`. -/
def joinLineCheckAlternativeList (values : List FVarId → Expr → LetValue .impure → Bool)
    (globals : GlobalInfo) (seen bound : List FVarId) (joins : List (FVarId × Nat)) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      joinLineCheckAlternative values globals seen bound joins alternative &&
        joinLineCheckAlternativeList values globals seen bound joins alternatives

/-- Whether an alternative names a constructor within the limits (`ctorCheck`), or is a default,
and its arm passes `joinLineCheck`. -/
def joinLineCheckAlternative (values : List FVarId → Expr → LetValue .impure → Bool)
    (globals : GlobalInfo) (seen bound : List FVarId) (joins : List (FVarId × Nat)) :
    Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ => ctorCheck info && joinLineCheck values globals seen bound joins code
  | .default code => joinLineCheck values globals seen bound joins code

end

end ByteComparisons

variable {values : List FVarId → Expr → LetValue .impure → Bool} {globals : GlobalInfo}
  {seen bound : List FVarId} {joins : List (FVarId × Nat)}

/-- Every alternative of a list that passes `joinLineCheckAlternativeList` passes
`joinLineCheckAlternative`. -/
theorem joinLineCheckAlternativeList_mem :
    ∀ {alternatives : List (Alt .impure)},
      joinLineCheckAlternativeList values globals seen bound joins alternatives = true →
        ∀ alternative ∈ alternatives,
          joinLineCheckAlternative values globals seen bound joins alternative = true
  | [], _, _, member => nomatch member
  | _ :: _, checked, _, member => by
      simp only [joinLineCheckAlternativeList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checked.1
      · exact joinLineCheckAlternativeList_mem checked.2 _ member

/-- The constructor of an alternative that passes `joinLineCheckAlternative` is within the
limits. -/
theorem JoinLineReady.constructorReady_of_joinLineCheckAlternative :
    ∀ {alternative : Alt .impure},
      joinLineCheckAlternative values globals seen bound joins alternative = true →
        ∀ info, AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info
  | .alt .., checked, _, _ => by simp [joinLineCheckAlternative] at checked
  | .ctorAlt _ _ _, checked, _, named => by
      simp only [joinLineCheckAlternative, Bool.and_eq_true] at checked
      cases named
      exact ctorReady_of_ctorCheck checked.1
  | .default _, _, _, named => nomatch named

mutual

/-- `joinLineCheck` is sound. -/
theorem JoinLineReady.of_joinLineCheck :
    ∀ {seen bound : List FVarId} {joins : List (FVarId × Nat)} {code : Code .impure},
      joinLineCheck values globals seen bound joins code = true →
        JoinLineReady values globals seen bound joins code
  | _, _, _, .return _, checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq] at checked
      exact .return (List.contains_iff_mem.mp checked)
  | _, _, _, .unreach _, _ => .unreachable
  | _, _, _, .let _ _, checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true,
        Bool.not_eq_true'] at checked
      exact .letDecl checked.1.1 checked.1.2 (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .jp ⟨_, _, _, _, _⟩ _, checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true,
        Bool.not_eq_true'] at checked
      exact .joinPoint checked.1.1.1 checked.1.1.2 (JoinLineReady.of_joinLineCheck checked.1.2)
        (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .jmp _ _, checked => by
      simp only [joinLineCheck, Bool.and_eq_true] at checked
      exact .jump checked.1 checked.2
  | _, _, _, .cases (.mk typeName resultType discriminant ⟨alternatives⟩), checked => by
      simp only [joinLineCheck, joinLineCheckAlternatives, EmitC.Utf8.FVarId.contains_bytesBEq,
        Bool.and_eq_true] at checked
      obtain ⟨⟨discriminantBound, tags⟩, armsChecked⟩ := checked
      exact .cases (List.contains_iff_mem.mp discriminantBound) (casesReady_of_casesCheck tags)
        (fun alternative member =>
          JoinLineReady.constructorReady_of_joinLineCheckAlternative
            (joinLineCheckAlternativeList_mem armsChecked alternative member))
        (JoinLineReady.of_joinLineCheckAlternativeList armsChecked)
  | _, _, _, .inc .., checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .increment (List.contains_iff_mem.mp checked.1)
        (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .dec .., checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true,
        decide_eq_true_eq] at checked
      exact .decrement (List.contains_iff_mem.mp checked.1.1) checked.1.2
        (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .sset .., checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .scalarSet (List.contains_iff_mem.mp checked.1.1.1)
        (List.contains_iff_mem.mp checked.1.1.2)
        ((storedScalarType?_eq_true_iff _).mp checked.1.2)
        (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .uset .., checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .usizeSet (List.contains_iff_mem.mp checked.1.1)
        (List.contains_iff_mem.mp checked.1.2) (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .oset .., checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .objectSet (List.contains_iff_mem.mp checked.1.1) checked.1.2
        (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .setTag .., checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true,
        decide_eq_true_eq] at checked
      exact .setTag (List.contains_iff_mem.mp checked.1.1) checked.1.2
        (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .del .., checked => by
      simp only [joinLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .delete (List.contains_iff_mem.mp checked.1) (JoinLineReady.of_joinLineCheck checked.2)
  | _, _, _, .fun .., checked => by simp [joinLineCheck] at checked

/-- The arm of every alternative of a list that passes `joinLineCheckAlternativeList` is a body
of the route. -/
theorem JoinLineReady.of_joinLineCheckAlternativeList {seen bound : List FVarId}
    {joins : List (FVarId × Nat)} :
    ∀ {alternatives : List (Alt .impure)},
      joinLineCheckAlternativeList values globals seen bound joins alternatives = true →
        ∀ alternative ∈ alternatives,
          JoinLineReady values globals seen bound joins alternative.getCode
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [joinLineCheckAlternativeList, Bool.and_eq_true] at checked
      have headReady := JoinLineReady.of_joinLineCheckAlternative checked.1
      have tailReady := JoinLineReady.of_joinLineCheckAlternativeList checked.2
      intro alternative member
      rcases List.mem_cons.mp member with rfl | member
      · exact headReady
      · exact tailReady alternative member

/-- The arm of an alternative that passes `joinLineCheckAlternative` is a body of the route. -/
theorem JoinLineReady.of_joinLineCheckAlternative {seen bound : List FVarId}
    {joins : List (FVarId × Nat)} :
    ∀ {alternative : Alt .impure},
      joinLineCheckAlternative values globals seen bound joins alternative = true →
        JoinLineReady values globals seen bound joins alternative.getCode
  | .alt .., checked => by simp [joinLineCheckAlternative] at checked
  | .ctorAlt _ code _, checked => by
      simp only [joinLineCheckAlternative, Bool.and_eq_true] at checked
      exact JoinLineReady.of_joinLineCheck (code := code) checked.2
  | .default code, checked => JoinLineReady.of_joinLineCheck (code := code) checked

end

/-! ## The facts of the joined callee -/

namespace JoinLineReady

variable {code : Code .impure}

/-- A body of the route meets the function-local partial-application obligations when each `let`
value that passes the test `values` does. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    (valuesReady : ∀ {bound : List FVarId} {type : Expr} {value : LetValue .impure},
      values bound type value = true →
        Nonempty (PartialApplicationLocalReadiness.LetValueReady directContext clightContext
          function value))
    (ready : JoinLineReady values globals seen bound joins code) :
    Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
      clightContext function code) := by
  induction ready with
  | «return» => exact ⟨.return⟩
  | unreachable => exact ⟨.unreachable⟩
  | letDecl _ value _ next =>
      obtain ⟨value⟩ := valuesReady value
      obtain ⟨rest⟩ := next
      exact ⟨.letDecl value rest⟩
  | joinPoint _ _ _ _ body next =>
      obtain ⟨body⟩ := body
      obtain ⟨rest⟩ := next
      exact ⟨.joinPoint body rest⟩
  | jump => exact ⟨.jump⟩
  | cases _ _ _ _ arms =>
      obtain ⟨alternatives⟩ := CasesLineReady.altsLocalPartialApplicationsReady arms
      exact ⟨.cases alternatives⟩
  | increment _ _ next | decrement _ _ _ next | scalarSet _ _ _ _ next | usizeSet _ _ _ next
  | objectSet _ _ _ next | setTag _ _ _ next | delete _ _ next =>
      obtain ⟨rest⟩ := next
      first
        | exact ⟨.increment rest⟩
        | exact ⟨.decrement rest⟩
        | exact ⟨.scalarSet rest⟩
        | exact ⟨.usizeSet rest⟩
        | exact ⟨.objectSet rest⟩
        | exact ⟨.setTag rest⟩
        | exact ⟨.delete rest⟩

/-- A body of the route is ready for the compiler in every scope whose used variables are in
`seen`, that has the variables of `bound` and that declares the join points of `joins` with their
arities, when each `let` value that passes the test `values` is ready in such a scope. -/
theorem codeReady
    (valuesReady : ∀ {scope : Scope} {bound : List FVarId} {type : Expr} {value : LetValue .impure},
      (∀ fvarId ∈ bound, scope.variables fvarId) → values bound type value = true →
        LetReady globals RuntimeLimits.lean64 scope type value)
    (ready : JoinLineReady values globals seen bound joins code) :
    ∀ {scope : Scope}, (∀ fvarId, scope.used fvarId → fvarId ∈ seen) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      (∀ join ∈ joins, scope.joins join.1 join.2) →
      CodeReady globals RuntimeLimits.lean64 scope code := by
  induction ready with
  | «return» member =>
      intro scope _ variables _
      exact .return (variables _ member)
  | unreachable =>
      intro _ _ _ _
      exact .unreachable
  | @letDecl seen bound joins declaration next fresh value _ nextReady =>
      intro scope used variables joinsHold
      refine .letDecl (valuesReady variables value)
        (fun usedFresh =>
          Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedFresh))) ?_
      refine nextReady ?_ ?_ joinsHold
      · intro fvarId usedNext
        rcases usedNext with rfl | usedBefore
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (used _ usedBefore)
      · intro fvarId member
        rcases List.mem_cons.mp member with rfl | member
        · exact .inl rfl
        · exact .inr (variables _ member)
  | @joinPoint seen bound joins declaration next fresh parameters _ _ bodyReady nextReady =>
      intro scope used variables joinsHold
      obtain ⟨parametersFresh, parametersDistinct, -⟩ :=
        paramsReady_of_joinParamsCheck (scope := scope) (joinId := declaration.fvarId)
          (seen := declaration.fvarId :: seen)
          (fun other usedVariable => List.mem_cons_of_mem _ (used other usedVariable))
          List.mem_cons_self parameters
      refine .joinPoint
        (fun usedJoin => Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedJoin)))
        parametersFresh parametersDistinct ?_ ?_
      · refine bodyReady ?_ ?_ ?_
        · intro other usedVariable
          rcases Scope.addParams_used usedVariable with member | usedBefore
          · exact List.mem_append_left _ member
          · exact List.mem_append_right _ (used _ usedBefore)
        · intro other member
          rcases List.mem_append.mp member with member | member
          · exact Scope.addParams_variables (.inl member)
          · exact Scope.addParams_variables (.inr (variables _ member))
        · intro join member
          rw [Scope.addParams_joins]
          exact joinsHold join member
      · refine nextReady ?_ variables ?_
        · intro other usedVariable
          rcases usedVariable with rfl | usedBefore
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (used _ usedBefore)
        · intro join member
          rcases List.mem_cons.mp member with rfl | member
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (joinsHold join member)
  | jump declared argumentsReady =>
      intro scope _ variables joinsHold
      exact .jump (joins_of_joinDeclared (holds := scope.joins) joinsHold declared)
        (argsReady_of_argumentsCheck variables argumentsReady)
  | cases discriminant tags constructorsReady _ arms =>
      intro scope used variables joinsHold
      refine .cases (variables _ discriminant) tags fun alternative member => ?_
      have arm := arms alternative member used variables joinsHold
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt info =>
          exact .constructor (constructorsReady _ member info rfl) arm
      | default => exact .default arm
  | increment member _ nextReady =>
      intro scope used variables joinsHold
      exact .increment (variables _ member) (nextReady used variables joinsHold)
  | decrement member count_eq _ nextReady =>
      intro scope used variables joinsHold
      exact .decrement (variables _ member) count_eq (nextReady used variables joinsHold)
  | scalarSet object value stored _ nextReady =>
      intro scope used variables joinsHold
      exact .scalarSet (variables _ object) (variables _ value) stored
        (nextReady used variables joinsHold)
  | usizeSet object value _ nextReady =>
      intro scope used variables joinsHold
      exact .usizeSet (variables _ object) (variables _ value) (nextReady used variables joinsHold)
  | objectSet object valueReady _ nextReady =>
      intro scope used variables joinsHold
      exact .objectSet (variables _ object) (argsReady_of_argumentsCheck variables valueReady).1
        (nextReady used variables joinsHold)
  | setTag object tagReady _ nextReady =>
      intro scope used variables joinsHold
      exact .setTag (variables _ object) tagReady (nextReady used variables joinsHold)
  | delete member _ nextReady =>
      intro scope used variables joinsHold
      exact .delete (variables _ member) (nextReady used variables joinsHold)

/-- A body of the route from the parameters, with no join point declared, is ready for the
compiler in the scope of the parameters. -/
theorem codeReady_parameters {parameters : List (Param .impure)}
    (valuesReady : ∀ {scope : Scope} {bound : List FVarId} {type : Expr} {value : LetValue .impure},
      (∀ fvarId ∈ bound, scope.variables fvarId) → values bound type value = true →
        LetReady globals RuntimeLimits.lean64 scope type value)
    (ready : JoinLineReady values globals (parameters.map (·.fvarId))
      (parameters.map (·.fvarId)) [] code) :
    CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams parameters) code :=
  ready.codeReady valuesReady
    (fun _ used => (Scope.addParams_used used).resolve_right id)
    (fun _ member => Scope.addParams_variables (.inl member))
    (fun _ member => nomatch member)

end JoinLineReady

/-! ## The joined callee of a body of the route -/

namespace Input

variable (input : Input)

/--
The test of the line route with join points: the declaration has a body (`isCode`), the body is
a body of the route (`joinLineCheck`) from the parameters that are not void (`cParameters`), seen
and bound, with no join point, with the globals `joinLineGlobals input.directContext input.code`
the self calls of the body have arguments ready for the parameters of the current function of
the emitter context (`selfCallsCheck`), and the function, entry, name and extern-name checks of
the callee route hold.
-/
def joinLineCalleeCheck : Bool :=
  input.isCode &&
    joinLineCheck (lineValueCheck (joinLineGlobals input.directContext input.code))
      (joinLineGlobals input.directContext input.code) (input.cParameters.map (·.fvarId))
      (input.cParameters.map (·.fvarId)) [] input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck && input.localNamesCheck &&
    input.externNameCheck

/--
The facts the joined callee of the declaration needs on the line route with join points: the
entry facts of the callee route (`CalleeEntryReady`), a body of the route (`JoinLineReady`) from
the parameters that are not void (`cParameters`) with no join point, with the globals
`joinLineGlobals input.directContext input.code`, whose self calls have arguments ready for the
parameters of the current function of the emitter context.
-/
structure JoinLineCalleeReady : Prop extends input.CalleeEntryReady where
  body :
    JoinLineReady (lineValueCheck (joinLineGlobals input.directContext input.code))
      (joinLineGlobals input.directContext input.code) (input.cParameters.map (·.fvarId))
      (input.cParameters.map (·.fvarId)) [] input.code
  selfCalls :
    Readiness.CodeSelfCallsReady input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code

/-- `joinLineCalleeCheck` is sound. -/
theorem of_joinLineCalleeCheck (checked : input.joinLineCalleeCheck = true) :
    input.JoinLineCalleeReady := by
  simp only [joinLineCalleeCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨isCode, body⟩, selfCalls⟩, function⟩, entry⟩, names⟩, localNames⟩, externName⟩ :=
    checked
  exact {
    toCalleeEntryReady :=
      of_calleeEntryChecks input isCode function entry names localNames externName
    body := JoinLineReady.of_joinLineCheck body
    selfCalls := selfCallsReady_of_selfCallsCheck selfCalls }

/-- `of_joinLineCalleeCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), whose source identifiers the certifier gives by their digits. -/
theorem of_joinLineCalleeCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).joinLineCalleeCheck = true) :
    input.JoinLineCalleeReady := by
  have ready := of_joinLineCalleeCheck _ checked
  rwa [withEvaluation_eq] at ready

variable {input}

/--
**The joined callee of a declaration on the line route with join points.**

For an input on the route (`JoinLineCalleeReady`), the joined callee
`CalleeEntryReady.joinedCallee` of its entry facts and of the facts of its body
(`JoinLineCalleeReady.selfCalls`, `JoinLineReady.localPartialApplicationsReady` in the empty join
environment, the globals `joinLineGlobals` and `JoinLineReady.codeReady_parameters`), at every
checked program `program` with the input of `input.program` and every runtime interface
`runtime`.
-/
noncomputable def JoinLineCalleeReady.joinedCallee (ready : input.JoinLineCalleeReady)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : JoinedCallee program runtime :=
  ready.toCalleeEntryReady.joinedCallee
    ready.selfCalls
    (PartialApplicationLocalReadiness.Environment.empty
      (ready.body.localPartialApplicationsReady fun value =>
        ⟨localPartialApplicationReady_of_lineValueCheck value⟩))
    (joinLineGlobals input.directContext input.code)
    (contextCoversGlobals_joinLineGlobals _ _)
    (by
      rw [← input.cParameters_eq]
      exact ready.body.codeReady_parameters fun variables value =>
        letReady_of_lineValueCheck variables value)
    program runtime

end Input

end Closing

end CertiLean.EndToEnd
