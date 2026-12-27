/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Callee

import all Lean.Compiler.LCNF.Basic

/-!
# The bodies of the line route

A generated callee (`GeneratedCallee`) asks four facts of its body before any body certificate
applies: the body emits no join point, its self calls have ready arguments, it has no
partial-application obligation in the generated function, and it is ready for the compiler
(`CodeReady`) under a global table that the emitter context covers; and it asks the readiness of
the body's partial applications in the Clight model of its program. The callee route of the
certifier takes the four facts from `Closing.ProjectedLineReady`, which admits only literal
`let`s, field projections, `UInt32` unboxes, partial applications, constructors, increments, boxes
of scalars and `cases` blocks on bytes, and the readiness in the Clight model from the certificate of its C file
(`Input.partialApplicationsReadyAt`), so only at a program with the input of the certified one.

`LineReady globals bound code` admits more: `let`s of literals, erased values,
constructor applications, field projections, boxes, unboxes, sharing tests, full applications
of functions whose arity `globals` records and applications of a closure to between one and
`RuntimeHeaderClight.closureMaxArgs` arguments; `cases` blocks of any type that meet the tag
conditions of `globals`; `inc` and single `dec` instructions; scalar sets (`sset`) of a value of
a stored scalar type; `USize` sets (`uset`); `return` and `unreachable`. Every variable it reads is in `bound`, and every
`let` binds a variable not in `bound`.

* `lineCheck` decides it (`LineReady.of_lineCheck`); the kernel evaluates it on a closed body. A
  self call in tail position (`selfTailCall`), which the emitter writes as a jump to the start of
  the function, is a body of the route that the body validator certifies at `tails = true` only.
* `LineReady.emitJoinPoints_eq`, `LineReady.localPartialApplicationsReady` and
  `LineReady.codeReady_parameters` are three of the four facts; a body of the route creates no
  partial application, so its partial applications are ready in every Clight model
  (`LineReady.partialApplicationsReady`), at every program.
* `selfCallsCheck current parameters code` decides the fourth, that every full application of
  `current` in the body has arguments ready for `parameters` (`Readiness.CodeSelfCallsReady`): one
  argument per parameter, each a variable, or an erased value at a parameter of the erased or the
  void type (`selfCallsReady_of_selfCallsCheck`); the kernel evaluates it on a closed body.
* `lineGlobals context code` is the global table of a body: the arity of each function that
  `context` resolves with a supported signature, and the tags of the constructors of the body's
  `cases` blocks; `context` covers it (`contextCoversGlobals_lineGlobals`).

The line route of the certifier uses them for an input (`Closing.Input`):

* `Input.lineCalleeCheck` is the check of the input: the entry checks of the callee route
  (`Input.CalleeEntryReady`), `lineCheck` on the body, at the table `lineGlobals`, and
  `selfCallsCheck` on the body at the current function and its parameters;
* `Input.LineCalleeReady` is the readiness it gives (`Input.of_lineCalleeCheck`,
  `Input.of_lineCalleeCheck_of_evaluation_eq`), `LineCalleeReady.calleeBody` the four facts and
  `LineCalleeReady.callee` the generated callee, at every checked program and runtime interface
  (`CalleeEntryReady.calleeWith` at `LineReady.partialApplicationsReady`);
* `LineCalleeReady.callRefines`: from the body validator's `CalleeBodyReady` of the body under
  that callee at the dispatcher runtime, the declaration's `CallRefines` (compiler IR → C refinement);
  `LineCalleeReady.callRefines_linked` the same when the call table of the validator holds
  functions of `lean.h` with rows of the header table (`Header.HeaderLink`).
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
`cases` blocks whose names have its type key (`constructorTypeKey`), the keys compared by the UTF-8
bytes of their components (`EmitC.Utf8.Name.bytesBEq`).
-/
def lineGlobals (context : Direct.Context) (code : Code .impure) : GlobalInfo where
  functionArity := lineArity context
  constructorTags name :=
    ((lineConstructors code).filter fun info =>
      constructorTypeKey info.name == constructorTypeKey name).map (·.cidx)

end ByteComparisons

/-- The emitter context covers the global table `lineGlobals` of every body. -/
theorem contextCoversGlobals_lineGlobals (context : Direct.Context) (code : Code .impure) :
    Readiness.ContextCoversGlobals context (lineGlobals context code) :=
  contextCoversGlobals_of_functionArity rfl

/-! ## The `let` values of the route -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

/--
Whether a `let` value of type `type` is one of the route: a literal of its type, an erased value,
a constructor application within the limits `RuntimeLimits.lean64` with one argument per field,
a field projection, a full application of a function with the arity `globals` records, an
application of a closure to between one and `RuntimeHeaderClight.closureMaxArgs` arguments, a box
of a scalar, an unbox to a scalar type, a sharing test, a `size_t` field read (`uproj`) or a
scalar field read (`sproj`) at a stored scalar type (`StoredScalarType`), reading only variables
of `bound`. The variables are compared by the UTF-8 bytes of their names
(`EmitC.Utf8.FVarId.bytesBEq`).
-/
def lineValueCheck (globals : GlobalInfo) (bound : List FVarId) (type : Expr) :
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
      decide (globals.functionArity name = some arguments.size) && argumentsCheck bound arguments
  | .fvar closure arguments =>
      bound.contains closure &&
        decide (0 < arguments.size ∧ arguments.size ≤ RuntimeHeaderClight.closureMaxArgs) &&
        argumentsCheck bound arguments
  | .box boxedType valueId => bound.contains valueId && boxingScalarType? boxedType
  | .unbox valueId => bound.contains valueId && boxingScalarType? type
  | .isShared valueId => bound.contains valueId
  | .pap .. | .reset .. | .reuse .. => false
  | .uproj _ objectId => bound.contains objectId
  | .sproj _ _ objectId => bound.contains objectId && storedScalarType? type

end ByteComparisons

variable {globals : GlobalInfo} {bound : List FVarId} {type : Expr}

/-- A value of the route is ready for the compiler in a scope that has the variables of
`bound`. -/
theorem letReady_of_lineValueCheck {scope : Scope}
    (variables : ∀ fvarId ∈ bound, scope.variables fvarId) :
    ∀ {value : LetValue .impure}, lineValueCheck globals bound type value = true →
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
      exact ⟨checked.1, argsReady_of_argumentsCheck variables checked.2⟩
  | .fvar closure arguments, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true,
        decide_eq_true_eq] at checked
      exact ⟨variables _ (List.contains_iff_mem.mp checked.1.1), checked.1.2.1,
        Nat.le_trans checked.1.2.2 (by decide), argsReady_of_argumentsCheck variables checked.2⟩
  | .box boxedType valueId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact ⟨variables _ (List.contains_iff_mem.mp checked.1), checked.2⟩
  | .unbox valueId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact ⟨variables _ (List.contains_iff_mem.mp checked.1), checked.2⟩
  | .isShared valueId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq] at checked
      exact variables _ (List.contains_iff_mem.mp checked)
  | .pap .., checked | .reset .., checked
  | .reuse .., checked => by simp [lineValueCheck] at checked
  | .uproj _ objectId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq] at checked
      exact variables _ (List.contains_iff_mem.mp checked)
  | .sproj _ _ objectId, checked => by
      simp only [lineValueCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact ⟨variables _ (List.contains_iff_mem.mp checked.1),
        (storedScalarType?_eq_true_iff _).mp checked.2⟩

/-- A value of the route is no partial application: it has no callable obligation at any
memory. -/
def partialApplicationReady_of_lineValueCheck {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context} :
    ∀ {value : LetValue .impure}, lineValueCheck globals bound type value = true →
      PartialApplicationReadiness.LetValueReady model directContext clightContext value
  | .pap .., checked => nomatch checked
  | .lit .., _ | .erased, _ | .ctor .., _ | .oproj .., _ | .fap .., _ | .box .., _
  | .unbox .., _ | .isShared .., _ | .fvar .., _ | .uproj .., _ | .sproj .., _ | .reset .., _
  | .reuse .., _ => ()

/-- A value of the route is no partial application: it has no callable obligation in the
generated function. -/
def localPartialApplicationReady_of_lineValueCheck {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function} :
    ∀ {value : LetValue .impure}, lineValueCheck globals bound type value = true →
      PartialApplicationLocalReadiness.LetValueReady directContext clightContext
        function value
  | .pap .., checked => nomatch checked
  | .lit .., _ | .erased, _ | .ctor .., _ | .oproj .., _ | .fap .., _ | .box .., _
  | .unbox .., _ | .isShared .., _ | .fvar .., _ | .uproj .., _ | .sproj .., _ | .reset .., _
  | .reuse .., _ => ()

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq EmitC.Utf8.FVarId.bytesBEq

/-- Whether the `let` of `declaration` followed by `next` is a self call in tail position: a full
application of `current` whose variable `next` returns, which the emitter writes as assignments of
the parameters and a jump to the start of the function (`Direct.isTailCall` at a context whose
current function is `current`). The names and the variables are compared by the UTF-8 bytes of
their components (`EmitC.Utf8.Name.bytesBEq`, `EmitC.Utf8.FVarId.bytesBEq`). -/
def selfTailCall (current : Name) (declaration : LetDecl .impure) : Code .impure → Bool
  | .return resultId =>
      match declaration.value with
      | .fap name _ => resultId == declaration.fvarId && name == current
      | _ => false
  | _ => false

end ByteComparisons

/-! ## The bodies of the route -/

/--
A body of the line route, reading the variables of `bound`: `let`s whose values pass
`lineValueCheck globals` and bind variables not in `bound`, `cases` blocks on a variable
of `bound` that meet the tag conditions `CasesReady globals`, whose explicit alternatives name
constructors within the limits `RuntimeLimits.lean64` and whose arms are again bodies of the route,
`inc` and single `dec` instructions on variables of `bound`, scalar sets (`sset`) into a variable of
`bound` of a variable of `bound` at a stored scalar type (`StoredScalarType`), `return` of a
variable of `bound`, `unreachable`, and `USize` sets (`uset`) into a variable of `bound` of a
variable of `bound`.
-/
inductive LineReady (globals : GlobalInfo) :
    List FVarId → Code .impure → Prop where
  | return {bound : List FVarId} {fvarId : FVarId} (member : fvarId ∈ bound) :
      LineReady globals bound (.return fvarId)
  | unreachable {bound : List FVarId} {type : Expr} :
      LineReady globals bound (.unreach type)
  | letDecl {bound : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
      (fresh : bound.contains declaration.fvarId = false)
      (value : lineValueCheck globals bound declaration.type declaration.value = true)
      (nextReady : LineReady globals (declaration.fvarId :: bound) next) :
      LineReady globals bound (.let declaration next)
  | cases {bound : List FVarId} {cases : Cases .impure}
      (discriminant : cases.discr ∈ bound)
      (tags : CasesReady globals cases)
      (constructorsReady : ∀ alternative ∈ cases.alts.toList, ∀ info,
        AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info)
      (arms : ∀ alternative ∈ cases.alts.toList,
        LineReady globals bound alternative.getCode) :
      LineReady globals bound (.cases cases)
  | increment {bound : List FVarId} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {next : Code .impure} (member : fvarId ∈ bound)
      (nextReady : LineReady globals bound next) :
      LineReady globals bound (.inc fvarId count check persistent next)
  | decrement {bound : List FVarId} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {next : Code .impure} (member : fvarId ∈ bound)
      (count_eq : count = 1)
      (nextReady : LineReady globals bound next) :
      LineReady globals bound (.dec fvarId count check persistent objects next)
  | scalarSet {bound : List FVarId} {fvarId : FVarId} {index offset : Nat} {valueId : FVarId}
      {type : Expr} {next : Code .impure} (object : fvarId ∈ bound) (value : valueId ∈ bound)
      (stored : StoredScalarType type) (nextReady : LineReady globals bound next) :
      LineReady globals bound (.sset fvarId index offset valueId type next)
  | usizeSet {bound : List FVarId} {fvarId : FVarId} {index : Nat} {valueId : FVarId}
      {next : Code .impure} (object : fvarId ∈ bound) (value : valueId ∈ bound)
      (nextReady : LineReady globals bound next) :
      LineReady globals bound (.uset fvarId index valueId next)

/-! ## The check -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

mutual

/-- Whether a body is a body of the line route reading the variables of `bound`
(`LineReady`). The variables are compared by the UTF-8 bytes of their names (`EmitC.Utf8.FVarId.bytesBEq`). -/
def lineCheck (globals : GlobalInfo) : List FVarId → Code .impure → Bool
  | bound, .return fvarId => bound.contains fvarId
  | _, .unreach _ => true
  | bound, .let declaration next =>
      !bound.contains declaration.fvarId &&
        lineValueCheck globals bound declaration.type declaration.value &&
        lineCheck globals (declaration.fvarId :: bound) next
  | bound, .cases (.mk typeName resultType discriminant alternatives) =>
      bound.contains discriminant &&
        casesCheck globals (.mk typeName resultType discriminant alternatives) &&
        lineCheckAlternatives globals bound alternatives
  | bound, .inc fvarId _ _ _ next => bound.contains fvarId && lineCheck globals bound next
  | bound, .dec fvarId count _ _ _ next =>
      bound.contains fvarId && decide (count = 1) && lineCheck globals bound next
  | bound, .sset fvarId _ _ valueId type next =>
      bound.contains fvarId && bound.contains valueId && storedScalarType? type &&
        lineCheck globals bound next
  | bound, .uset fvarId _ valueId next =>
      bound.contains fvarId && bound.contains valueId && lineCheck globals bound next
  | _, _ => false

/-- Whether every alternative passes `lineCheckAlternative`. -/
def lineCheckAlternatives (globals : GlobalInfo) (bound : List FVarId) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => lineCheckAlternativeList globals bound alternatives

/-- Whether every alternative of a list passes `lineCheckAlternative`. -/
def lineCheckAlternativeList (globals : GlobalInfo) (bound : List FVarId) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      lineCheckAlternative globals bound alternative &&
        lineCheckAlternativeList globals bound alternatives

/-- Whether an alternative names a constructor within the limits (`ctorCheck`), or is a default,
and its arm passes `lineCheck`. -/
def lineCheckAlternative (globals : GlobalInfo) (bound : List FVarId) :
    Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ => ctorCheck info && lineCheck globals bound code
  | .default code => lineCheck globals bound code

end

end ByteComparisons

/-- Every alternative of a list that passes `lineCheckAlternativeList` passes
`lineCheckAlternative`. -/
theorem lineCheckAlternativeList_mem :
    ∀ {alternatives : List (Alt .impure)},
      lineCheckAlternativeList globals bound alternatives = true →
        ∀ alternative ∈ alternatives, lineCheckAlternative globals bound alternative = true
  | [], _, _, member => nomatch member
  | _ :: _, checked, _, member => by
      simp only [lineCheckAlternativeList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checked.1
      · exact lineCheckAlternativeList_mem checked.2 _ member

/-- The constructor of an alternative that passes `lineCheckAlternative` is within the limits. -/
theorem LineReady.constructorReady_of_lineCheckAlternative :
    ∀ {alternative : Alt .impure}, lineCheckAlternative globals bound alternative = true →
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
    ∀ {bound : List FVarId} {code : Code .impure}, lineCheck globals bound code = true →
      LineReady globals bound code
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
  | _, .uset .., checked => by
      simp only [lineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .usizeSet (List.contains_iff_mem.mp checked.1.1) (List.contains_iff_mem.mp checked.1.2)
        (LineReady.of_lineCheck checked.2)
  | _, .fun .., checked | _, .jp .., checked | _, .jmp .., checked | _, .oset .., checked
  | _, .setTag .., checked
  | _, .del .., checked => by
      simp [lineCheck] at checked

/-- The arm of every alternative of a list that passes `lineCheckAlternativeList` is a body of
the route. -/
theorem LineReady.of_lineCheckAlternativeList {bound : List FVarId} :
    ∀ {alternatives : List (Alt .impure)},
      lineCheckAlternativeList globals bound alternatives = true →
        ∀ alternative ∈ alternatives, LineReady globals bound alternative.getCode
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
    ∀ {alternative : Alt .impure}, lineCheckAlternative globals bound alternative = true →
      LineReady globals bound alternative.getCode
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
    (ready : LineReady globals bound code) :
    Direct.emitJoinPoints context code = .ok [] := by
  induction ready with
  | «return» | unreachable | cases =>
      simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | letDecl _ _ _ nextJoins | increment _ _ nextJoins | decrement _ _ _ nextJoins
  | scalarSet _ _ _ _ nextJoins | usizeSet _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

/-- A body of the route creates no partial application: its partial applications are ready in
every Clight model, so at every checked program and runtime interface. -/
theorem partialApplicationsReady {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    (ready : LineReady globals bound code) :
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
  | usizeSet _ _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.usizeSet rest⟩

/-- A body of the route has no function-local partial-application obligation. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    (ready : LineReady globals bound code) :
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
  | usizeSet _ _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.usizeSet rest⟩

/-- A body of the route is ready for the compiler in every scope whose used variables are in
`bound` and that has the variables of `bound`. -/
theorem codeReady (ready : LineReady globals bound code) :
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
  | usizeSet object value _ nextReady =>
      intro scope used variables
      exact .usizeSet (variables _ object) (variables _ value) (nextReady used variables)

/-- A body of the route from the parameters is ready for the compiler in the scope of the
parameters. -/
theorem codeReady_parameters {parameters : List (Param .impure)}
    (ready : LineReady globals (parameters.map (·.fvarId)) code) :
    CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams parameters) code :=
  ready.codeReady
    (fun _ used => (Scope.addParams_used used).resolve_right id)
    (fun _ member => Scope.addParams_variables (.inl member))

end LineReady

/-! ## The self calls of a body -/

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Whether `type` is the erased type `ImpureType.erased` or the void type `ImpureType.void`, the
names compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesDecEq`). -/
def erasedOrVoidCheck : Expr → Bool
  | .const name [] => decide (name = ``lcErased) || decide (name = ``lcVoid)
  | _ => false

/-- Whether the arguments of a call are ready for `parameters` (`Readiness.CallArgumentsReady`):
one argument per parameter, each a variable, or an erased value at a parameter of the erased or
the void type (`erasedOrVoidCheck`). -/
def callArgumentsCheck : List (Param .impure) → List (Arg .impure) → Bool
  | [], [] => true
  | _ :: parameters, .fvar _ :: arguments => callArgumentsCheck parameters arguments
  | parameter :: parameters, .erased :: arguments =>
      erasedOrVoidCheck parameter.type && callArgumentsCheck parameters arguments
  | _, _ => false

/-- Whether a full application of `current` in a `let` value has arguments ready for
`parameters` (`callArgumentsCheck`); every other value passes. The names are compared by the
UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesDecEq`). -/
def selfCallValueCheck (current : Name) (parameters : List (Param .impure)) :
    LetValue .impure → Bool
  | .fap name arguments =>
      !decide (name = current) || callArgumentsCheck parameters arguments.toList
  | _ => true

mutual

/-- Whether every full application of `current` in a body has arguments ready for `parameters`
(`selfCallValueCheck`), through `let`s, join declarations (their bodies and continuations), jumps,
`cases` blocks, increments, decrements, scalar, `USize`, object and tag sets, frees, `return` and
`unreachable`; a local function declaration fails. -/
def selfCallsCheck (current : Name) (parameters : List (Param .impure)) : Code .impure → Bool
  | .let declaration next =>
      selfCallValueCheck current parameters declaration.value &&
        selfCallsCheck current parameters next
  | .jp ⟨_, _, _, _, value⟩ next =>
      selfCallsCheck current parameters value && selfCallsCheck current parameters next
  | .cases (.mk _ _ _ alternatives) => selfCallsCheckAlternatives current parameters alternatives
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .sset _ _ _ _ _ next | .uset _ _ _ next
  | .oset _ _ _ next | .setTag _ _ next | .del _ next =>
      selfCallsCheck current parameters next
  | .return _ | .unreach _ | .jmp _ _ => true
  | .fun .. => false

/-- Whether the arm of every alternative passes `selfCallsCheck`. -/
def selfCallsCheckAlternatives (current : Name) (parameters : List (Param .impure)) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => selfCallsCheckAlternativeList current parameters alternatives

/-- Whether the arm of every alternative of a list passes `selfCallsCheck`. -/
def selfCallsCheckAlternativeList (current : Name) (parameters : List (Param .impure)) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      selfCallsCheckAlternative current parameters alternative &&
        selfCallsCheckAlternativeList current parameters alternatives

/-- Whether an alternative is not pure and its arm passes `selfCallsCheck`. -/
def selfCallsCheckAlternative (current : Name) (parameters : List (Param .impure)) :
    Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt _ code _ | .default code => selfCallsCheck current parameters code

end

end ByteComparisons

variable {current : Name} {parameters : List (Param .impure)}

/-- `erasedOrVoidCheck` is sound. -/
theorem erasedOrVoid_of_erasedOrVoidCheck :
    ∀ {type : Expr}, erasedOrVoidCheck type = true →
      type = ImpureType.erased ∨ type = ImpureType.void
  | .const name [], checked => by
      simp only [erasedOrVoidCheck, Bool.or_eq_true, decide_eq_true_eq] at checked
      rcases checked with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  | .const _ (_ :: _), checked | .bvar _, checked | .fvar _, checked | .mvar _, checked
  | .sort _, checked | .app .., checked | .lam .., checked | .forallE .., checked
  | .letE .., checked | .lit _, checked | .mdata .., checked | .proj .., checked =>
      nomatch checked

/-- `callArgumentsCheck` is sound. -/
theorem callArgumentsReady_of_callArgumentsCheck :
    ∀ {parameters : List (Param .impure)} {arguments : List (Arg .impure)},
      callArgumentsCheck parameters arguments = true →
        Readiness.CallArgumentsReady parameters arguments
  | [], [], _ => .nil
  | parameter :: _, .fvar argumentId :: _, checked => by
      simp only [callArgumentsCheck] at checked
      exact .fvar parameter argumentId (callArgumentsReady_of_callArgumentsCheck checked)
  | parameter :: _, .erased :: _, checked => by
      simp only [callArgumentsCheck, Bool.and_eq_true] at checked
      exact .erased parameter (erasedOrVoid_of_erasedOrVoidCheck checked.1)
        (callArgumentsReady_of_callArgumentsCheck checked.2)
  | [], _ :: _, checked | _ :: _, [], checked | _ :: _, .type _ _ :: _, checked =>
      nomatch checked

/-- `selfCallValueCheck` is sound. -/
theorem selfCallReady_of_selfCallValueCheck :
    ∀ {value : LetValue .impure}, selfCallValueCheck current parameters value = true →
      Readiness.LetValueSelfCallReady current parameters value
  | .fap name arguments, checked => by
      intro same
      simp only [selfCallValueCheck, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at checked
      exact callArgumentsReady_of_callArgumentsCheck
        (checked.resolve_left fun different => different same)
  | .lit .., _ | .erased, _ | .ctor .., _ | .oproj .., _ | .box .., _ | .unbox .., _
  | .isShared .., _ | .fvar .., _ | .uproj .., _ | .sproj .., _ | .pap .., _ | .reset .., _
  | .reuse .., _ => trivial

mutual

/-- `selfCallsCheck` is sound. -/
theorem selfCallsReady_of_selfCallsCheck :
    ∀ {code : Code .impure}, selfCallsCheck current parameters code = true →
      Readiness.CodeSelfCallsReady current parameters code
  | .let _ _, checked => by
      simp only [selfCallsCheck, Bool.and_eq_true] at checked
      exact .letDecl (selfCallReady_of_selfCallValueCheck checked.1)
        (selfCallsReady_of_selfCallsCheck checked.2)
  | .cases (.mk _ _ _ ⟨_⟩), checked => by
      simp only [selfCallsCheck, selfCallsCheckAlternatives] at checked
      exact .cases (selfCallsReady_of_selfCallsCheckAlternativeList checked)
  | .inc .., checked => by
      simp only [selfCallsCheck] at checked
      exact .increment (selfCallsReady_of_selfCallsCheck checked)
  | .dec .., checked => by
      simp only [selfCallsCheck] at checked
      exact .decrement (selfCallsReady_of_selfCallsCheck checked)
  | .sset .., checked => by
      simp only [selfCallsCheck] at checked
      exact .scalarSet (selfCallsReady_of_selfCallsCheck checked)
  | .uset .., checked => by
      simp only [selfCallsCheck] at checked
      exact .usizeSet (selfCallsReady_of_selfCallsCheck checked)
  | .jp ⟨_, _, _, _, _⟩ _, checked => by
      simp only [selfCallsCheck, Bool.and_eq_true] at checked
      exact .joinPoint (selfCallsReady_of_selfCallsCheck checked.1)
        (selfCallsReady_of_selfCallsCheck checked.2)
  | .oset .., checked => by
      simp only [selfCallsCheck] at checked
      exact .objectSet (selfCallsReady_of_selfCallsCheck checked)
  | .setTag .., checked => by
      simp only [selfCallsCheck] at checked
      exact .setTag (selfCallsReady_of_selfCallsCheck checked)
  | .del .., checked => by
      simp only [selfCallsCheck] at checked
      exact .delete (selfCallsReady_of_selfCallsCheck checked)
  | .return _, _ => .return
  | .unreach _, _ => .unreachable
  | .jmp _ _, _ => .jump
  | .fun .., checked => by
      simp [selfCallsCheck] at checked

/-- The arm of every alternative of a list that passes `selfCallsCheckAlternativeList` passes
`selfCallsCheck`. -/
theorem selfCallsReady_of_selfCallsCheckAlternativeList :
    ∀ {alternatives : List (Alt .impure)},
      selfCallsCheckAlternativeList current parameters alternatives = true →
        ∀ alternative ∈ alternatives, Readiness.AltSelfCallsReady current parameters alternative
  | [], _ => fun _ member => nomatch member
  | _ :: _, checked => by
      simp only [selfCallsCheckAlternativeList, Bool.and_eq_true] at checked
      have headReady := selfCallsReady_of_selfCallsCheckAlternative checked.1
      have tailReady := selfCallsReady_of_selfCallsCheckAlternativeList checked.2
      intro alternative member
      rcases List.mem_cons.mp member with rfl | member
      · exact headReady
      · exact tailReady alternative member

/-- The arm of an alternative that passes `selfCallsCheckAlternative` passes `selfCallsCheck`. -/
theorem selfCallsReady_of_selfCallsCheckAlternative :
    ∀ {alternative : Alt .impure},
      selfCallsCheckAlternative current parameters alternative = true →
        Readiness.AltSelfCallsReady current parameters alternative
  | .alt .., checked => by simp [selfCallsCheckAlternative] at checked
  | .ctorAlt _ code _, checked =>
      .constructor (selfCallsReady_of_selfCallsCheck (code := code) checked)
  | .default code, checked => .default (selfCallsReady_of_selfCallsCheck (code := code) checked)

end

/-! ## The line route of the validator -/

namespace Input

variable (input : Input)

/--
The test of the line route of the validator: the declaration has a body (`isCode`), the body is
a body of the line route from the parameters that are not void (`cParameters`, `lineCheck`),
with the globals `lineGlobals input.directContext input.code`, the self calls of the body have
arguments ready for the parameters of the current function of the emitter context
(`selfCallsCheck`), and the function, entry, name and extern-name checks of the callee route
hold.
-/
def lineCalleeCheck : Bool :=
  input.isCode &&
    lineCheck (lineGlobals input.directContext input.code) (input.cParameters.map (·.fvarId))
      input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck && input.localNamesCheck &&
    input.externNameCheck

/--
The facts the generated callee of the declaration needs on the line route: the entry facts of
the callee route (`CalleeEntryReady`), a body of the line route (`LineReady`) from the
parameters that are not void (`cParameters`), with the globals
`lineGlobals input.directContext input.code`, whose self calls have arguments ready for the
parameters of the current function of the emitter context.
-/
structure LineCalleeReady : Prop extends input.CalleeEntryReady where
  body :
    LineReady (lineGlobals input.directContext input.code) (input.cParameters.map (·.fvarId))
      input.code
  selfCalls :
    Readiness.CodeSelfCallsReady input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code

/-- `lineCalleeCheck` is sound. -/
theorem of_lineCalleeCheck (checked : input.lineCalleeCheck = true) : input.LineCalleeReady := by
  simp only [lineCalleeCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨isCode, line⟩, selfCalls⟩, function⟩, entry⟩, names⟩, localNames⟩, externName⟩ :=
    checked
  exact {
    toCalleeEntryReady :=
      of_calleeEntryChecks input isCode function entry names localNames externName
    body := LineReady.of_lineCheck line
    selfCalls := selfCallsReady_of_selfCallsCheck selfCalls }

/--
`of_lineCalleeCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), whose source identifiers the certifier gives by their digits.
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
  selfCallsReady := ready.selfCalls
  localPartialApplicationsReady := ready.body.localPartialApplicationsReady
  globals := lineGlobals input.directContext input.code
  globalsCovered := contextCoversGlobals_lineGlobals _ _
  ready := by
    rw [← input.cParameters_eq]
    exact ready.body.codeReady_parameters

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
**The body of a declaration on the line route refines under its closed calls (compiler IR → C refinement).**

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
header-table functions (compiler IR → C refinement).**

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

end CertiLean.EndToEnd
