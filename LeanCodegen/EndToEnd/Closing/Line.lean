/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Closing.Callee

/-!
# The bodies of the line route

A generated callee (`GeneratedCallee`) asks four facts of its body before any body certificate
applies: the body emits no join point, its self calls have ready arguments, it has no
partial-application obligation in the generated function, and it is ready for the compiler
(`CodeReady`) under a global table that the emitter context covers; and it asks the readiness of
the body's partial applications in the Clight model of its program. The callee route of the
certifier takes the four facts from `Closing.ProjectedLineReady`, which admits only literal
`let`s, field projections, `UInt32` unboxes, partial applications, constructors and `cases` blocks
on bytes, and the readiness in the Clight model from the certificate of its C file
(`Input.partialApplicationsReadyAt`), so only at a program with the input of the certified one.

`LineReady globals current bound code` admits more: `let`s of literals, erased values,
constructor applications, field projections, boxes, unboxes, sharing tests and full applications
of other functions whose arity `globals` records; `cases` blocks of any type that meet the tag
conditions of `globals`; `inc` and single `dec` instructions; scalar sets (`sset`) of a value of
a stored scalar type; `return` and `unreachable`. Every variable it reads is in `bound`, and every
`let` binds a variable not in `bound`.

* `lineCheck` decides it (`LineReady.of_lineCheck`); the kernel evaluates it on a closed body.
* `LineReady.emitJoinPoints_eq`, `LineReady.selfCallsReady`,
  `LineReady.localPartialApplicationsReady` and `LineReady.codeReady_parameters` are the four
  facts; a body of the route creates no partial application, so its partial applications are
  ready in every Clight model (`LineReady.partialApplicationsReady`), at every program.
* `lineGlobals context code` is the global table of a body: the arity of each function that
  `context` resolves with a supported signature, and the tags of the constructors of the body's
  `cases` blocks; `context` covers it (`contextCoversGlobals_lineGlobals`).

The line route of the certifier uses them for an input (`Closing.Input`):

* `Input.lineCalleeCheck` is the check of the input: the entry checks of the callee route
  (`Input.CalleeEntryReady`) and `lineCheck` on the body, at the table `lineGlobals`;
* `Input.LineCalleeReady` is the readiness it gives (`Input.of_lineCalleeCheck`,
  `Input.of_lineCalleeCheck_of_evaluation_eq`), `LineCalleeReady.calleeBody` the four facts and
  `LineCalleeReady.callee` the generated callee, at every checked program and runtime interface
  (`CalleeEntryReady.calleeWith` at `LineReady.partialApplicationsReady`);
* `LineCalleeReady.callRefines`: from the body validator's `CalleeBodyReady` of the body under
  that callee at the dispatcher runtime, the declaration's `CallRefines` (claim level 1);
  `LineCalleeReady.callRefines_linked` the same when the call table of the validator holds
  functions of `lean.h` with rows of the header table (`Header.HeaderLink`).
-/

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

namespace Closing

/-! ## The global table of a body -/

mutual

/-- The constructors named by the alternatives of the `cases` blocks of a body, through `let`,
`inc` and `dec`. -/
def lineConstructors : Code .impure → List CtorInfo
  | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next => lineConstructors next
  | .cases (.mk _ _ _ alternatives) => lineAlternativeArrayConstructors alternatives
  | _ => []

/-- The constructors named by alternatives and by the `cases` blocks of their arms. -/
def lineAlternativeArrayConstructors : Array (Alt .impure) → List CtorInfo
  | ⟨alternatives⟩ => lineAlternativeListConstructors alternatives

/-- The constructors named by alternatives and by the `cases` blocks of their arms. -/
def lineAlternativeListConstructors : List (Alt .impure) → List CtorInfo
  | [] => []
  | alternative :: alternatives =>
      lineAlternativeConstructors alternative ++ lineAlternativeListConstructors alternatives

/-- The constructor an alternative names, if any, and those of the `cases` blocks of its arm. -/
def lineAlternativeConstructors : Alt .impure → List CtorInfo
  | .alt _ _ code _ => lineConstructors code
  | .ctorAlt info code _ => info :: lineConstructors code
  | .default code => lineConstructors code

end

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/--
The global table of a body in the emitter context `context`: the arity `lineArity context` of
each function, and for the name of a constructor the tags of the constructors of the body's
`cases` blocks whose names have its prefix, the prefixes compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`).
-/
def lineGlobals (context : Direct.Context) (code : Code .impure) : GlobalInfo where
  functionArity := lineArity context
  constructorTags name :=
    ((lineConstructors code).filter fun info => info.name.getPrefix == name.getPrefix).map
      (·.cidx)

end ByteComparisons

/-- The emitter context covers the global table `lineGlobals` of every body. -/
theorem contextCoversGlobals_lineGlobals (context : Direct.Context) (code : Code .impure) :
    Readiness.ContextCoversGlobals context (lineGlobals context code) :=
  contextCoversGlobals_of_functionArity rfl

/-! ## The `let` values of the route -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq EmitC.Utf8.FVarId.bytesBEq

/--
Whether a `let` value of type `type` is one of the route: a literal of its type, an erased value,
a constructor application within the limits `RuntimeLimits.lean64` with one argument per field,
a field projection, a full application of a function other than `current` with the arity
`globals` records, a box of a scalar, an unbox to a scalar type or a sharing test, reading only
variables of `bound`. The names and the variables are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesDecEq`, `EmitC.Utf8.FVarId.bytesBEq`).
-/
def lineValueCheck (globals : GlobalInfo) (current : Name) (bound : List FVarId) (type : Expr) :
    LetValue .impure → Bool
  | .lit literal =>
      match literalRow? literal with
      | some row => ScalarRow.ofImpureType? type == some row
      | none => true
  | .erased => true
  | .ctor info arguments =>
      ctorCheck info && decide (arguments.size = info.size) && argumentsCheck bound arguments
  | .oproj _ objectId => bound.contains objectId
  | .fap name arguments =>
      !decide (name = current) && decide (globals.functionArity name = some arguments.size) &&
        argumentsCheck bound arguments
  | .box boxedType valueId => bound.contains valueId && boxingScalarType? boxedType
  | .unbox valueId => bound.contains valueId && boxingScalarType? type
  | .isShared valueId => bound.contains valueId
  | .fvar .. | .uproj .. | .sproj .. | .pap .. | .reset .. | .reuse .. => false

end ByteComparisons

variable {globals : GlobalInfo} {current : Name} {bound : List FVarId} {type : Expr}

/-- A value of the route is ready for the compiler in a scope that has the variables of
`bound`. -/
theorem letReady_of_lineValueCheck {scope : Scope}
    (variables : ∀ fvarId ∈ bound, scope.variables fvarId) :
    ∀ {value : LetValue .impure}, lineValueCheck globals current bound type value = true →
      LetReady globals RuntimeLimits.lean64 scope type value
  | .lit literal, checked => by
      simp only [lineValueCheck] at checked
      show LiteralTypeReady type literal
      cases literal <;> simp only [literalRow?, beq_iff_eq] at checked <;>
        first
          | trivial
          | exact ScalarRow.eq_of_ofImpureType? checked
  | .erased, _ => trivial
  | .ctor info arguments, checked => by
      simp only [lineValueCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact ⟨ctorReady_of_ctorCheck checked.1.1, checked.1.2,
        argsReady_of_argumentsCheck variables checked.2⟩
  | .oproj _ objectId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq] at checked
      exact variables _ (List.contains_iff_mem.mp checked)
  | .fap name arguments, checked => by
      simp only [lineValueCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact ⟨checked.1.2, argsReady_of_argumentsCheck variables checked.2⟩
  | .box boxedType valueId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact ⟨variables _ (List.contains_iff_mem.mp checked.1), checked.2⟩
  | .unbox valueId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact ⟨variables _ (List.contains_iff_mem.mp checked.1), checked.2⟩
  | .isShared valueId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq] at checked
      exact variables _ (List.contains_iff_mem.mp checked)
  | .fvar .., checked | .uproj .., checked | .sproj .., checked | .pap .., checked
  | .reset .., checked | .reuse .., checked => by simp [lineValueCheck] at checked

/-- A value of the route is no full application of `current`. -/
theorem selfCallReady_of_lineValueCheck {parameters : List (Param .impure)} :
    ∀ {value : LetValue .impure}, lineValueCheck globals current bound type value = true →
      Readiness.LetValueSelfCallReady current parameters value
  | .fap name arguments, checked => by
      intro same
      simp only [lineValueCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        at checked
      exact absurd same checked.1.1
  | .lit .., _ | .erased, _ | .ctor .., _ | .oproj .., _ | .box .., _ | .unbox .., _
  | .isShared .., _ | .fvar .., _ | .uproj .., _ | .sproj .., _ | .pap .., _ | .reset .., _
  | .reuse .., _ => trivial

/-- A value of the route is no partial application: it has no callable obligation at any
memory. -/
def partialApplicationReady_of_lineValueCheck {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context} :
    ∀ {value : LetValue .impure}, lineValueCheck globals current bound type value = true →
      PartialApplicationReadiness.LetValueReady model directContext clightContext value
  | .pap .., checked => nomatch checked
  | .lit .., _ | .erased, _ | .ctor .., _ | .oproj .., _ | .fap .., _ | .box .., _
  | .unbox .., _ | .isShared .., _ | .fvar .., _ | .uproj .., _ | .sproj .., _ | .reset .., _
  | .reuse .., _ => ()

/-- A value of the route is no partial application: it has no callable obligation in the
generated function. -/
def localPartialApplicationReady_of_lineValueCheck {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function} :
    ∀ {value : LetValue .impure}, lineValueCheck globals current bound type value = true →
      PartialApplicationLocalReadiness.LetValueReady directContext clightContext
        function value
  | .pap .., checked => nomatch checked
  | .lit .., _ | .erased, _ | .ctor .., _ | .oproj .., _ | .fap .., _ | .box .., _
  | .unbox .., _ | .isShared .., _ | .fvar .., _ | .uproj .., _ | .sproj .., _ | .reset .., _
  | .reuse .., _ => ()

/-! ## The bodies of the route -/

/--
A body of the line route, reading the variables of `bound`: `let`s whose values pass
`lineValueCheck globals current` and bind variables not in `bound`, `cases` blocks on a variable
of `bound` that meet the tag conditions `CasesReady globals`, whose explicit alternatives name
constructors within the limits `RuntimeLimits.lean64` and whose arms are again bodies of the route,
`inc` and single `dec` instructions on variables of `bound`, scalar sets (`sset`) into a variable of
`bound` of a variable of `bound` at a stored scalar type (`StoredScalarType`), `return` of a
variable of `bound`, and `unreachable`.
-/
inductive LineReady (globals : GlobalInfo) (current : Name) :
    List FVarId → Code .impure → Prop where
  | return {bound : List FVarId} {fvarId : FVarId} (member : fvarId ∈ bound) :
      LineReady globals current bound (.return fvarId)
  | unreachable {bound : List FVarId} {type : Expr} :
      LineReady globals current bound (.unreach type)
  | letDecl {bound : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
      (fresh : bound.contains declaration.fvarId = false)
      (value : lineValueCheck globals current bound declaration.type declaration.value = true)
      (nextReady : LineReady globals current (declaration.fvarId :: bound) next) :
      LineReady globals current bound (.let declaration next)
  | cases {bound : List FVarId} {cases : Cases .impure}
      (discriminant : cases.discr ∈ bound)
      (tags : CasesReady globals cases)
      (constructorsReady : ∀ alternative ∈ cases.alts.toList, ∀ info,
        AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info)
      (arms : ∀ alternative ∈ cases.alts.toList,
        LineReady globals current bound alternative.getCode) :
      LineReady globals current bound (.cases cases)
  | increment {bound : List FVarId} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {next : Code .impure} (member : fvarId ∈ bound)
      (nextReady : LineReady globals current bound next) :
      LineReady globals current bound (.inc fvarId count check persistent next)
  | decrement {bound : List FVarId} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {next : Code .impure} (member : fvarId ∈ bound)
      (count_eq : count = 1)
      (nextReady : LineReady globals current bound next) :
      LineReady globals current bound (.dec fvarId count check persistent objects next)
  | scalarSet {bound : List FVarId} {fvarId : FVarId} {index offset : Nat} {valueId : FVarId}
      {type : Expr} {next : Code .impure} (object : fvarId ∈ bound) (value : valueId ∈ bound)
      (stored : StoredScalarType type) (nextReady : LineReady globals current bound next) :
      LineReady globals current bound (.sset fvarId index offset valueId type next)

/-! ## The check -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

mutual

/-- Whether a body is a body of the line route reading the variables of `bound`
(`LineReady`). The variables are compared by the UTF-8 bytes of their names (`EmitC.Utf8.FVarId.bytesBEq`). -/
def lineCheck (globals : GlobalInfo) (current : Name) : List FVarId → Code .impure → Bool
  | bound, .return fvarId => bound.contains fvarId
  | _, .unreach _ => true
  | bound, .let declaration next =>
      !bound.contains declaration.fvarId &&
        lineValueCheck globals current bound declaration.type declaration.value &&
        lineCheck globals current (declaration.fvarId :: bound) next
  | bound, .cases (.mk typeName resultType discriminant alternatives) =>
      bound.contains discriminant &&
        casesCheck globals (.mk typeName resultType discriminant alternatives) &&
        lineCheckAlternatives globals current bound alternatives
  | bound, .inc fvarId _ _ _ next => bound.contains fvarId && lineCheck globals current bound next
  | bound, .dec fvarId count _ _ _ next =>
      bound.contains fvarId && decide (count = 1) && lineCheck globals current bound next
  | bound, .sset fvarId _ _ valueId type next =>
      bound.contains fvarId && bound.contains valueId && storedScalarType? type &&
        lineCheck globals current bound next
  | _, _ => false

/-- Whether every alternative passes `lineCheckAlternative`. -/
def lineCheckAlternatives (globals : GlobalInfo) (current : Name) (bound : List FVarId) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => lineCheckAlternativeList globals current bound alternatives

/-- Whether every alternative of a list passes `lineCheckAlternative`. -/
def lineCheckAlternativeList (globals : GlobalInfo) (current : Name) (bound : List FVarId) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      lineCheckAlternative globals current bound alternative &&
        lineCheckAlternativeList globals current bound alternatives

/-- Whether an alternative names a constructor within the limits (`ctorCheck`), or is a default,
and its arm passes `lineCheck`. -/
def lineCheckAlternative (globals : GlobalInfo) (current : Name) (bound : List FVarId) :
    Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ => ctorCheck info && lineCheck globals current bound code
  | .default code => lineCheck globals current bound code

end

end ByteComparisons

/-- Every alternative of a list that passes `lineCheckAlternativeList` passes
`lineCheckAlternative`. -/
theorem lineCheckAlternativeList_mem :
    ∀ {alternatives : List (Alt .impure)},
      lineCheckAlternativeList globals current bound alternatives = true →
        ∀ alternative ∈ alternatives, lineCheckAlternative globals current bound alternative = true
  | [], _, _, member => nomatch member
  | _ :: _, checked, _, member => by
      simp only [lineCheckAlternativeList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checked.1
      · exact lineCheckAlternativeList_mem checked.2 _ member

/-- The constructor of an alternative that passes `lineCheckAlternative` is within the limits. -/
theorem LineReady.constructorReady_of_lineCheckAlternative :
    ∀ {alternative : Alt .impure}, lineCheckAlternative globals current bound alternative = true →
      ∀ info, AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info
  | .alt .., checked, _, _ => by simp [lineCheckAlternative] at checked
  | .ctorAlt _ _ _, checked, _, named => by
      simp only [lineCheckAlternative, Bool.and_eq_true] at checked
      cases named
      exact ctorReady_of_ctorCheck checked.1
  | .default _, _, _, named => nomatch named

mutual

/-- `lineCheck` is sound. -/
theorem LineReady.of_lineCheck :
    ∀ {bound : List FVarId} {code : Code .impure}, lineCheck globals current bound code = true →
      LineReady globals current bound code
  | _, .return _, checked => by
      simp only [lineCheck, EmitC.Utf8.FVarId.contains_bytesBEq] at checked
      exact .return (List.contains_iff_mem.mp checked)
  | _, .unreach _, _ => .unreachable
  | _, .let declaration next, checked => by
      simp only [lineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true, Bool.not_eq_true'] at checked
      exact .letDecl checked.1.1 checked.1.2 (LineReady.of_lineCheck checked.2)
  | _, .cases (.mk typeName resultType discriminant ⟨alternatives⟩), checked => by
      simp only [lineCheck, lineCheckAlternatives, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      obtain ⟨⟨discriminantBound, tags⟩, armsChecked⟩ := checked
      exact .cases (List.contains_iff_mem.mp discriminantBound) (casesReady_of_casesCheck tags)
        (fun alternative member =>
          LineReady.constructorReady_of_lineCheckAlternative
            (lineCheckAlternativeList_mem armsChecked alternative member))
        (LineReady.of_lineCheckAlternativeList armsChecked)
  | _, .inc .., checked => by
      simp only [lineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .increment (List.contains_iff_mem.mp checked.1) (LineReady.of_lineCheck checked.2)
  | _, .dec .., checked => by
      simp only [lineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact .decrement (List.contains_iff_mem.mp checked.1.1) checked.1.2
        (LineReady.of_lineCheck checked.2)
  | _, .sset .., checked => by
      simp only [lineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .scalarSet (List.contains_iff_mem.mp checked.1.1.1)
        (List.contains_iff_mem.mp checked.1.1.2) ((storedScalarType?_eq_true_iff _).mp checked.1.2)
        (LineReady.of_lineCheck checked.2)
  | _, .fun .., checked | _, .jp .., checked | _, .jmp .., checked | _, .oset .., checked
  | _, .uset .., checked | _, .setTag .., checked
  | _, .del .., checked => by
      simp [lineCheck] at checked

/-- The arm of every alternative of a list that passes `lineCheckAlternativeList` is a body of
the route. -/
theorem LineReady.of_lineCheckAlternativeList {bound : List FVarId} :
    ∀ {alternatives : List (Alt .impure)},
      lineCheckAlternativeList globals current bound alternatives = true →
        ∀ alternative ∈ alternatives, LineReady globals current bound alternative.getCode
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [lineCheckAlternativeList, Bool.and_eq_true] at checked
      have headReady := LineReady.of_lineCheckAlternative checked.1
      have tailReady := LineReady.of_lineCheckAlternativeList checked.2
      intro alternative member
      rcases List.mem_cons.mp member with rfl | member
      · exact headReady
      · exact tailReady alternative member

/-- The arm of an alternative that passes `lineCheckAlternative` is a body of the route. -/
theorem LineReady.of_lineCheckAlternative {bound : List FVarId} :
    ∀ {alternative : Alt .impure}, lineCheckAlternative globals current bound alternative = true →
      LineReady globals current bound alternative.getCode
  | .alt .., checked => by simp [lineCheckAlternative] at checked
  | .ctorAlt _ code _, checked => by
      simp only [lineCheckAlternative, Bool.and_eq_true] at checked
      exact LineReady.of_lineCheck (code := code) checked.2
  | .default code, checked => LineReady.of_lineCheck (code := code) checked

end

/-! ## The facts of the generated callee -/

namespace LineReady

variable {code : Code .impure}

/-- A body of the route emits no join point. -/
theorem emitJoinPoints_eq {context : Direct.Context}
    (ready : LineReady globals current bound code) :
    Direct.emitJoinPoints context code = .ok [] := by
  induction ready with
  | «return» | unreachable | cases =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | letDecl _ _ _ nextJoins | increment _ _ nextJoins | decrement _ _ _ nextJoins
  | scalarSet _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

/-- A body of the route makes no self call. -/
theorem selfCallsReady {parameters : List (Param .impure)}
    (ready : LineReady globals current bound code) :
    Readiness.CodeSelfCallsReady current parameters code := by
  induction ready with
  | «return» => exact .return
  | unreachable => exact .unreachable
  | letDecl _ value _ next => exact .letDecl (selfCallReady_of_lineValueCheck value) next
  | cases _ _ _ _ arms =>
      exact .cases fun alternative member =>
        CasesLineReady.altSelfCallsReady (arms alternative member)
  | increment _ _ next => exact .increment next
  | decrement _ _ _ next => exact .decrement next
  | scalarSet _ _ _ _ next => exact .scalarSet next

/-- A body of the route creates no partial application: its partial applications are ready in
every Clight model, so at every checked program and runtime interface. -/
theorem partialApplicationsReady {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    (ready : LineReady globals current bound code) :
    Nonempty (PartialApplicationReadiness.CodeReady model directContext
      clightContext code) := by
  induction ready with
  | «return» => exact ⟨.return⟩
  | unreachable => exact ⟨.unreachable⟩
  | letDecl _ value _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.letDecl (partialApplicationReady_of_lineValueCheck value) rest⟩
  | cases _ _ _ _ arms =>
      obtain ⟨alternatives⟩ := CasesLineReady.altsPartialApplicationsReady arms
      exact ⟨.cases alternatives⟩
  | increment _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.increment rest⟩
  | decrement _ _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.decrement rest⟩
  | scalarSet _ _ _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.scalarSet rest⟩

/-- A body of the route has no function-local partial-application obligation. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    (ready : LineReady globals current bound code) :
    Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
      clightContext function code) := by
  induction ready with
  | «return» => exact ⟨.return⟩
  | unreachable => exact ⟨.unreachable⟩
  | letDecl _ value _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.letDecl (localPartialApplicationReady_of_lineValueCheck value) rest⟩
  | cases _ _ _ _ arms =>
      obtain ⟨alternatives⟩ := CasesLineReady.altsLocalPartialApplicationsReady arms
      exact ⟨.cases alternatives⟩
  | increment _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.increment rest⟩
  | decrement _ _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.decrement rest⟩
  | scalarSet _ _ _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.scalarSet rest⟩

/-- A body of the route is ready for the compiler in every scope whose used variables are in
`bound` and that has the variables of `bound`. -/
theorem codeReady (ready : LineReady globals current bound code) :
    ∀ {scope : Scope}, (∀ fvarId, scope.used fvarId → fvarId ∈ bound) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      CodeReady globals RuntimeLimits.lean64 scope code := by
  induction ready with
  | «return» member =>
      intro scope _ variables
      exact .return (variables _ member)
  | unreachable =>
      intro _ _ _
      exact .unreachable
  | @letDecl bound declaration next fresh value _ nextReady =>
      intro scope used variables
      refine .letDecl (letReady_of_lineValueCheck variables value) ?_ ?_
      · intro usedFresh
        have member := used _ usedFresh
        rw [← List.contains_iff_mem] at member
        rw [member] at fresh
        cases fresh
      · refine nextReady ?_ ?_
        · intro fvarId usedNext
          rcases usedNext with rfl | usedBefore
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (used _ usedBefore)
        · intro fvarId member
          rcases List.mem_cons.mp member with rfl | member
          · exact .inl rfl
          · exact .inr (variables _ member)
  | cases discriminant tags constructorsReady _ arms =>
      intro scope used variables
      refine .cases (variables _ discriminant) tags fun alternative member => ?_
      have arm := arms alternative member used variables
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt info =>
          exact .constructor (constructorsReady _ member info rfl) arm
      | default => exact .default arm
  | increment member _ nextReady =>
      intro scope used variables
      exact .increment (variables _ member) (nextReady used variables)
  | decrement member count_eq _ nextReady =>
      intro scope used variables
      exact .decrement (variables _ member) count_eq (nextReady used variables)
  | scalarSet object value stored _ nextReady =>
      intro scope used variables
      exact .scalarSet (variables _ object) (variables _ value) stored (nextReady used variables)

/-- A body of the route from the parameters is ready for the compiler in the scope of the
parameters. -/
theorem codeReady_parameters {parameters : List (Param .impure)}
    (ready : LineReady globals current (parameters.map (·.fvarId)) code) :
    CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams parameters) code :=
  ready.codeReady
    (fun _ used => (Scope.addParams_used used).resolve_right id)
    (fun _ member => Scope.addParams_variables (.inl member))

end LineReady

/-! ## The line route of the validator -/

namespace Input

variable (input : Input)

/--
The test of the line route of the validator: the declaration has a body (`isCode`), the body is
a body of the line route from the parameters (`lineCheck`), with the globals
`lineGlobals input.directContext input.code` and the current function of the emitter context, and
the function, entry, name and extern-name checks of the callee route hold.
-/
def lineCalleeCheck : Bool :=
  input.isCode &&
    lineCheck (lineGlobals input.directContext input.code) input.directContext.currentFunction
      (input.parameters.map (·.fvarId)) input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck && input.localNamesCheck &&
    input.externNameCheck

/--
The facts the generated callee of the declaration needs on the line route: the entry facts of
the callee route (`CalleeEntryReady`), and a body of the line route (`LineReady`) from the
parameters, with the globals `lineGlobals input.directContext input.code` and the current
function of the emitter context.
-/
structure LineCalleeReady : Prop extends input.CalleeEntryReady where
  body :
    LineReady (lineGlobals input.directContext input.code) input.directContext.currentFunction
      (input.parameters.map (·.fvarId)) input.code

/-- `lineCalleeCheck` is sound. -/
theorem of_lineCalleeCheck (checked : input.lineCalleeCheck = true) : input.LineCalleeReady := by
  simp only [lineCalleeCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨isCode, line⟩, function⟩, entry⟩, names⟩, localNames⟩, externName⟩ := checked
  exact {
    toCalleeEntryReady :=
      of_calleeEntryChecks input isCode function entry names localNames externName
    body := LineReady.of_lineCheck line }

/--
`of_lineCalleeCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), whose source identifiers the certifier computes from character lists.
-/
theorem of_lineCalleeCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).lineCalleeCheck = true) :
    input.LineCalleeReady := by
  have ready := of_lineCalleeCheck _ checked
  rwa [withEvaluation_eq] at ready

variable {input}

/-- The facts of the body of an input on the line route (`LineCalleeReady`), with the globals
`lineGlobals input.directContext input.code`. -/
def LineCalleeReady.calleeBody (ready : input.LineCalleeReady) : input.CalleeBody where
  joinPoints := ready.body.emitJoinPoints_eq
  selfCallsReady := ready.body.selfCallsReady
  localPartialApplicationsReady := ready.body.localPartialApplicationsReady
  globals := lineGlobals input.directContext input.code
  globalsCovered := contextCoversGlobals_lineGlobals _ _
  ready := ready.body.codeReady_parameters

/--
**The generated callee of a declaration on the line route.**

For an input on the line route (`LineCalleeReady`), the generated callee
`CalleeEntryReady.calleeWith` of its entry facts, of the facts of its body
`LineCalleeReady.calleeBody` and of the readiness of its partial applications in the Clight
model, which `LineReady.partialApplicationsReady` gives because the body creates none, for every
checked program `program` and runtime interface `runtime`.
-/
noncomputable def LineCalleeReady.callee (ready : input.LineCalleeReady)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) :
    GeneratedCallee program runtime :=
  ready.toCalleeEntryReady.calleeWith ready.calleeBody program runtime
    ready.body.partialApplicationsReady

/--
**The body of a declaration on the line route refines under its closed calls (claim level 1).**

For an input on the line route (`LineCalleeReady`), at the runtime of the closed theorems
`EndToEnd.dispatcher input.program` with its projection identifiers `EndToEnd.dispatcherIds`, if
the body `input.code` is certified over the generated callee `ready.callee` of the declaration
for the top-half primitives with the partial applications at the arities of the declaration
(`BodyReady`, which `BodyModule.validate_sound` gives), then the Clight function
`input.function` refines the body with the calls of the declaration closed (`CallRefines`).
-/
theorem LineCalleeReady.callRefines (ready : input.LineCalleeReady)
    (bodyReady : input.BodyReady (dispatcher input.program) dispatcherIds input.functions
      (ready.callee input.program (dispatcher input.program))) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.toCalleeEntryReady.callRefines ready.calleeBody bodyReady

/--
**The body of a declaration on the line route refines under its closed calls, linked with
header-table functions (claim level 1).**

`CalleeEntryReady.callRefines_linked` on the line route: for an input on the line route
(`LineCalleeReady`) and a list `links` of extern names with Clight functions, each the function of
the table body of its name over an injective naming, the table body of a narrow conversion
`UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat`, or the header's `lean_usize_to_nat` for
`USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), if the body `input.code` is
certified over the generated callee `ready.callee` of the declaration for the top-half primitives
with the partial applications at the arities of the declaration and the function map
`input.linkedFunctions links` (`BodyReady`), then the Clight function `input.function` refines the
body with the calls of the declaration closed (`CallRefines`).
-/
theorem LineCalleeReady.callRefines_linked (ready : input.LineCalleeReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (bodyReady : input.BodyReady (dispatcher input.program) dispatcherIds
      (input.linkedFunctions links) (ready.callee input.program (dispatcher input.program))) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.toCalleeEntryReady.callRefines_linked ready.calleeBody links linked bodyReady

end Input

end Closing

end LeanCodegen.EndToEnd
