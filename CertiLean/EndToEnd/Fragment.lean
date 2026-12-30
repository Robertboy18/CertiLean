/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Refinement
public import CertiLean.Impure.Scope
public import CertiLean.Simulation.Concrete.Cases.Check

import all Lean.Compiler.LCNF.Basic

/-!
# The body fragments of the closing theorem

A `Fragment` names a class of impure LCNF bodies for which a body theorem of
`Simulation.Concrete` holds at every emitted function:

* `return`: the body `return x`, whose theorem
  (`LocatedRoot.returnBodyCertificate`) holds for every
  primitive set;
* `straightLine`: a chain of literal and erased `let`s ending in a `return`
  (`StraightLineReady`), whose theorem
  (`LocatedRoot.body_of_casesLine` at `CasesLineReady.ofStraightLine`) holds for every
  primitive set whose literal steps are steps of the concrete literal
  relation;
* `casesLine`: such chains with `cases` blocks on bytes, which the emitter
  lowers to C `if`s and `switch`es (`CasesLineReady`), whose theorem
  (`LocatedRoot.body_of_casesLine`) holds under the same
  condition.

`Fragment.Contract` is that condition on the primitive set, and `accepts` the
kernel-evaluable test of a body in an emitter context. Every accepted body is
certified by `CasesLineReady` (`casesLine_of_accepts`). For such bodies, the
readiness conditions the located root needs that are not facts of the
function section (self calls, partial applications, and the lexical readiness
of the body from its parameters) follow from the shape of the body:
`CasesLineReady.selfCallsReady`, `partialApplicationsReady`,
`localPartialApplicationsReady`, and `codeReady_of_lexicalCheck` for the
check `lexicalCheck`, whose constructor tags are `globals` of the body. The
closing checks evaluate `lexicalCheckBody`, which asks for the tags of the first
constructor of each `cases` block only, once the constructors of the block share
its type key (`constructorTypeKey`), and implies `lexicalCheck` with the tags `bodyGlobals` of the
body (`lexicalCheck_of_lexicalCheckBody`).

`run` evaluates a body whose literals are all scalar, through its object-field
projections, `UInt32` unboxes and `cases` blocks, and `run_sound` turns a
result into a source execution under `literalPrimitives`.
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

/-- The classes of bodies the closing theorem covers. -/
inductive Fragment where
  /-- The body `return x`. -/
  | return
  /-- A chain of literal and erased `let`s ending in a `return`. -/
  | straightLine
  /-- Chains of literal and erased `let`s and `cases` blocks on bytes, ending in `return`s. -/
  | casesLine

namespace Fragment

/--
The condition on the primitive set under which the body theorem of a fragment
holds: none for `return`, and for `straightLine` and `casesLine` that every
literal step is a step of the concrete literal relation
`LiteralEvaluation RuntimeLimits.lean64`.
-/
def Contract : Fragment → CertiLean.Runtime.Primitives → Prop
  | .return, _ => True
  | .straightLine, primitives | .casesLine, primitives =>
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64

/-- `literalPrimitives` meets the contract of every fragment. -/
theorem contract_literalPrimitives : ∀ fragment : Fragment, fragment.Contract literalPrimitives
  | .return => trivial
  | .straightLine | .casesLine => fun _ _ _ _ literal => literal

/-- Whether `code` is in the fragment, in the emitter context `directContext`. -/
def accepts : Fragment → Direct.Context → Code .impure → Bool
  | .return, _, .return _ => true
  | .return, _, _ => false
  | .straightLine, _, code => StraightLineReady.check code
  | .casesLine, directContext, code => CasesLineReady.check directContext code

/--
The fragment `certilean` uses for `code`: `return` for a bare return,
`straightLine` for a body that `StraightLineReady.check` accepts, and
`casesLine` otherwise.
-/
def select : Code .impure → Fragment
  | .return _ => .return
  | code => if StraightLineReady.check code then .straightLine else .casesLine

/-- A body accepted by a fragment is certified by `CasesLineReady`. -/
theorem casesLine_of_accepts :
    ∀ {fragment : Fragment} {directContext : Direct.Context} {code : Code .impure},
      fragment.accepts directContext code = true → CasesLineReady directContext code
  | .return, _, .return fvarId, _ => .return fvarId
  | .straightLine, _, _, accepted => .ofStraightLine (StraightLineReady.of_check accepted)
  | .casesLine, _, _, accepted => CasesLineReady.of_check accepted

end Fragment

/-! ## Readiness of bodies with `cases` blocks on bytes -/

namespace CasesLineReady

/-- An alternative whose arm makes no self call makes none. -/
theorem altSelfCallsReady {currentFunction : Name} {currentParameters : List (Param .impure)}
    {alternative : Alt .impure}
    (ready : Readiness.CodeSelfCallsReady currentFunction currentParameters
      alternative.getCode) :
    Readiness.AltSelfCallsReady currentFunction currentParameters alternative := by
  cases alternative with
  | alt _ _ _ pure => cases pure
  | ctorAlt => exact .constructor ready
  | default => exact .default ready

/-- A body certified by `CasesLineReady` makes no self call. -/
theorem selfCallsReady {currentFunction : Name} {currentParameters : List (Param .impure)}
    {context : Direct.Context} {code : Code .impure} (ready : CasesLineReady context code) :
    Readiness.CodeSelfCallsReady currentFunction currentParameters code := by
  induction ready with
  | «return» => exact .return
  | erased value _ _ next => exact .letDecl (by rw [value]; trivial) next
  | natural value _ _ _ next => exact .letDecl (by rw [value]; trivial) next
  | scalar value _ _ next => exact .letDecl (by rw [value]; trivial) next
  | scalarIf _ _ _ arms | scalarSwitch _ _ _ arms =>
      exact .cases fun alternative member => altSelfCallsReady (arms alternative member)

/-- Alternatives whose arms create no partial application create none. -/
theorem altsPartialApplicationsReady {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context} :
    ∀ {alternatives : List (Alt .impure)},
      (∀ alternative ∈ alternatives,
        Nonempty (PartialApplicationReadiness.CodeReady model directContext
          clightContext alternative.getCode)) →
      Nonempty (PartialApplicationReadiness.AltsReady model directContext
        clightContext alternatives)
  | [], _ => ⟨.nil⟩
  | alternative :: alternatives, arms => by
      obtain ⟨tail⟩ := altsPartialApplicationsReady fun other member =>
        arms other (List.mem_cons_of_mem _ member)
      obtain ⟨arm⟩ := arms alternative List.mem_cons_self
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt => exact ⟨.cons (.constructor arm) tail⟩
      | default => exact ⟨.cons (.default arm) tail⟩

/-- A body certified by `CasesLineReady` creates no partial application. -/
theorem partialApplicationsReady {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {context : Direct.Context} {code : Code .impure} (ready : CasesLineReady context code) :
    Nonempty (PartialApplicationReadiness.CodeReady model directContext
      clightContext code) := by
  induction ready with
  | «return» => exact ⟨.return⟩
  | erased value _ _ next | natural value _ _ _ next | scalar value _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.letDecl (by rw [value]; exact ()) rest⟩
  | scalarIf _ _ _ arms | scalarSwitch _ _ _ arms =>
      obtain ⟨alternatives⟩ := altsPartialApplicationsReady arms
      exact ⟨.cases alternatives⟩

/-- Alternatives whose arms have no function-local partial-application obligation have none. -/
theorem altsLocalPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function} :
    ∀ {alternatives : List (Alt .impure)},
      (∀ alternative ∈ alternatives,
        Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
          clightContext function alternative.getCode)) →
      Nonempty (PartialApplicationLocalReadiness.AltsReady directContext
        clightContext function alternatives)
  | [], _ => ⟨.nil⟩
  | alternative :: alternatives, arms => by
      obtain ⟨tail⟩ := altsLocalPartialApplicationsReady fun other member =>
        arms other (List.mem_cons_of_mem _ member)
      obtain ⟨arm⟩ := arms alternative List.mem_cons_self
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt => exact ⟨.cons (.constructor arm) tail⟩
      | default => exact ⟨.cons (.default arm) tail⟩

/-- A body certified by `CasesLineReady` has no function-local partial-application obligation. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    {context : Direct.Context} {code : Code .impure} (ready : CasesLineReady context code) :
    Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
      clightContext function code) := by
  induction ready with
  | «return» => exact ⟨.return⟩
  | erased value _ _ next | natural value _ _ _ next | scalar value _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.letDecl (by rw [value]; exact ()) rest⟩
  | scalarIf _ _ _ arms | scalarSwitch _ _ _ arms =>
      obtain ⟨alternatives⟩ := altsLocalPartialApplicationsReady arms
      exact ⟨.cases alternatives⟩

end CasesLineReady

/-! ## The lexical readiness of a body -/

/-- The row of the type a scalar literal has: `none` for natural and string literals. -/
def literalRow? : LitValue → Option ScalarRow
  | .uint8 _ => some .uint8
  | .uint16 _ => some .uint16
  | .uint32 _ => some .uint32
  | .uint64 _ => some .uint64
  | .usize _ => some .usize
  | .nat _ | .str _ => none

/-- Whether the type of a literal `let` is the type of its literal. -/
def literalTyped (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .lit literal =>
      match literalRow? literal with
      | some row => ScalarRow.ofImpureType? declaration.type == some row
      | none => true
  | _ => true

/-- The type of a literal `let` that passes `literalTyped` is ready for its literal
(`LiteralTypeReady`). -/
theorem literalTypeReady_of_literalTyped {declaration : LetDecl .impure} {literal : LitValue}
    (value : declaration.value = .lit literal) (typed : literalTyped declaration = true) :
    LiteralTypeReady declaration.type literal := by
  unfold literalTyped at typed
  rw [value] at typed
  simp only at typed
  cases literal <;> simp only [literalRow?, beq_iff_eq] at typed <;>
    first
      | trivial
      | exact ScalarRow.eq_of_ofImpureType? typed

mutual

/-- The constructors named by the explicit alternatives of the `cases` blocks of a body. -/
def constructors : Code .impure → List CtorInfo
  | .let _ next | .inc _ _ _ _ next _ => constructors next
  | .cases (.mk _ _ _ alternatives) => alternativeArrayConstructors alternatives
  | _ => []

/-- The constructors named by alternatives and by the `cases` blocks of their arms. -/
def alternativeArrayConstructors : Array (Alt .impure) → List CtorInfo
  | ⟨alternatives⟩ => alternativeListConstructors alternatives

/-- The constructors named by alternatives and by the `cases` blocks of their arms. -/
def alternativeListConstructors : List (Alt .impure) → List CtorInfo
  | [] => []
  | alternative :: alternatives =>
      alternativeConstructors alternative ++ alternativeListConstructors alternatives

/-- The constructor an alternative names, if any, and those of the `cases` blocks of its arm. -/
def alternativeConstructors : Alt .impure → List CtorInfo
  | .alt _ _ code _ => constructors code
  | .ctorAlt info code _ => info :: constructors code
  | .default code => constructors code

end

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/-- Remove the constructor component of a name. The auxiliary constructor
`c._impl` of a type with computed fields takes the same key as `c`. -/
def constructorBaseKey : Name → Name
  | .anonymous => .anonymous
  | .str constructor last =>
      if decide (Utf8.bytes last = utf8_bytes% "_impl") then constructor.getPrefix else constructor
  | .num constructor _ => constructor

/-- The type key used by the lexical checks. For a hygienic name the
constructor component precedes the scope suffix. Replace only the base
so that constructors created together share a key and distinct macro
expansions keep their distinct scopes. -/
def constructorTypeKey (name : Name) : Name :=
  if Utf8.Name.bytesHasMacroScopes name then
    let base := name.eraseMacroScopes
    name.replacePrefix base (constructorBaseKey base)
  else
    constructorBaseKey name

/--
The tags of the type of the constructor `name` for a body: the tags of the
constructors of its `cases` blocks whose names have the type key of `name` (`constructorTypeKey`).
The keys are compared by the UTF-8 bytes of their components (`Utf8.Name.bytesBEq`).
-/
def constructorTags (code : Code .impure) (name : Name) : List Nat :=
  ((constructors code).filter fun info =>
    constructorTypeKey info.name == constructorTypeKey name).map (·.cidx)

end ByteComparisons

/-- The global information of a body: the function arities `functionArity` (by default none),
and the tags `constructorTags`. -/
def bodyGlobals (code : Code .impure) (functionArity : Name → Option Nat := fun _ => none) :
    GlobalInfo where
  functionArity
  constructorTags := constructorTags code

/-- Whether a constructor is within the limits `RuntimeLimits.lean64` (`CtorReady`). -/
def ctorCheck (info : CtorInfo) : Bool :=
  decide (info.cidx ≤ RuntimeLimits.lean64.maxCtorTag ∧
    info.size < RuntimeLimits.lean64.maxCtorFields ∧
    RuntimeLimits.lean64.wordBytes * info.usize + info.ssize <
      RuntimeLimits.lean64.maxCtorScalarBytes)

/-- A constructor that passes `ctorCheck` is `CtorReady` for `RuntimeLimits.lean64`. -/
theorem ctorReady_of_ctorCheck {info : CtorInfo} (checked : ctorCheck info = true) :
    CtorReady RuntimeLimits.lean64 info := by
  have ready := of_decide_eq_true checked
  exact ready

/-- `Every` holds of a list whose members pass a test that implies the predicate. -/
theorem every_of_all {α : Type} {test : α → Bool} {predicate : α → Prop}
    (sound : ∀ value, test value = true → predicate value) :
    ∀ {values : List α}, values.all test = true → Every predicate values
  | [], _ => trivial
  | value :: _, passed => by
      simp only [List.all_cons, Bool.and_eq_true] at passed
      exact ⟨sound value passed.1, every_of_all sound passed.2⟩

/-- Whether a `cases` block meets the tag conditions `CasesReady` in `globals`. -/
def casesCheck (globals : GlobalInfo) (cases : Cases .impure) : Bool :=
  decide (cases.alts.size > 0) &&
    decide ((explicitTags cases.alts).Pairwise (· ≠ ·)) &&
    (explicitConstructors cases.alts).all (fun info =>
      decide (globals.tagsAt cases.alts info.name = caseTags globals cases.alts) &&
        (caseTags globals cases.alts).contains info.cidx) &&
    decide (defaultCount cases.alts ≤ 1) &&
    (decide (defaultCount cases.alts = 1) ||
      (caseTags globals cases.alts).all fun tag => (explicitTags cases.alts).contains tag)

/-- A `cases` block that passes `casesCheck globals` meets `CasesReady globals`. -/
theorem casesReady_of_casesCheck {globals : GlobalInfo} {cases : Cases .impure}
    (checked : casesCheck globals cases = true) : CasesReady globals cases := by
  simp only [casesCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨nonempty, unique⟩, legal⟩, defaults⟩, certified⟩ := checked
  refine ⟨nonempty, unique, every_of_all ?_ legal, defaults, certified.imp id (every_of_all ?_)⟩
  · intro info passed
    simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
    exact ⟨passed.1, List.contains_iff_mem.mp passed.2⟩
  · intro tag passed
    exact List.contains_iff_mem.mp passed

section ByteComparisons

attribute [local instance high] Utf8.FVarId.bytesBEq

/-- Whether every variable an argument list reads is in `bound`. The variables are compared by
the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def argumentsCheck (bound : List FVarId) (arguments : Array (Arg .impure)) : Bool :=
  arguments.toList.all fun
    | .erased => true
    | .fvar fvarId => bound.contains fvarId

end ByteComparisons

/-- `argumentsCheck` with the default boolean equality of free variable identifiers. -/
theorem argumentsCheck_eq (bound : List FVarId) (arguments : Array (Arg .impure)) :
    argumentsCheck bound arguments =
      arguments.toList.all fun
        | .erased => true
        | .fvar fvarId => bound.contains fvarId := by
  rw [argumentsCheck, Utf8.FVarId.bytesBEq_eq]

/-- An argument list that passes `argumentsCheck bound` is `ArgsReady` in every scope that has
every variable of `bound`. -/
theorem argsReady_of_argumentsCheck {scope : Scope} {bound : List FVarId}
    (variables : ∀ fvarId ∈ bound, scope.variables fvarId) {arguments : Array (Arg .impure)}
    (checked : argumentsCheck bound arguments = true) : ArgsReady scope arguments :=
  every_of_all (fun argument passed => by
    match argument, passed with
    | .erased, _ => trivial
    | .fvar _, passed => exact variables _ (List.contains_iff_mem.mp passed))
    (argumentsCheck_eq bound arguments ▸ checked)

section ByteComparisons

attribute [local instance high] Utf8.FVarId.bytesBEq

/--
Whether the local that a field projection `oproj` or an `unbox` reads, and the variables that the
arguments of a partial application `pap` or of a constructor `ctor` read (`argumentsCheck`), are
in `bound`; `true` for every other value.
-/
def valueBound (bound : List FVarId) : LetValue .impure → Bool
  | .oproj _ objectId => bound.contains objectId
  | .unbox valueId => bound.contains valueId
  | .pap _ arguments => argumentsCheck bound arguments
  | .ctor _ arguments => argumentsCheck bound arguments
  | _ => true

end ByteComparisons

/-- `valueBound` with the default boolean equality of free variable identifiers. -/
theorem valueBound_eq (bound : List FVarId) (value : LetValue .impure) :
    valueBound bound value =
      match value with
      | .oproj _ objectId => bound.contains objectId
      | .unbox valueId => bound.contains valueId
      | .pap _ arguments => argumentsCheck bound arguments
      | .ctor _ arguments => argumentsCheck bound arguments
      | _ => true := by
  cases value <;> simp only [valueBound, Utf8.FVarId.contains_bytesBEq]

mutual

/--
Whether, starting from the bound variables `bound`, a body is made of `return`,
`let`, `inc` and `cases` only (any other code fails), every `let` of it binds
a variable not bound before, has the type of its literal when it binds a
fixed-width scalar literal (`literalTyped`; natural and string literals are not
checked) and reads only bound variables (`valueBound`), every `inc` increments a
bound variable, every `cases` block inspects a bound variable and meets the tag
conditions in `globals` (`casesCheck`), every constructor of an alternative is
within the limits `RuntimeLimits.lean64`, and every returned variable is bound.
-/
def lexicalCheck (globals : GlobalInfo) : List FVarId → Code .impure → Bool
  | bound, .return fvarId => bound.contains fvarId
  | bound, .let declaration next =>
      !bound.contains declaration.fvarId && literalTyped declaration &&
        valueBound bound declaration.value &&
        lexicalCheck globals (declaration.fvarId :: bound) next
  | bound, .inc fvarId _ _ _ next _ => bound.contains fvarId && lexicalCheck globals bound next
  | bound, .cases (.mk typeName resultType discriminant alternatives) =>
      bound.contains discriminant &&
        casesCheck globals (.mk typeName resultType discriminant alternatives) &&
        lexicalCheckAlternatives globals bound alternatives
  | _, _ => false

/-- Whether every alternative passes `lexicalCheckAlternative`. -/
def lexicalCheckAlternatives (globals : GlobalInfo) (bound : List FVarId) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => lexicalCheckAlternativeList globals bound alternatives

/-- Whether every alternative of a list passes `lexicalCheckAlternative`. -/
def lexicalCheckAlternativeList (globals : GlobalInfo) (bound : List FVarId) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      lexicalCheckAlternative globals bound alternative &&
        lexicalCheckAlternativeList globals bound alternatives

/--
Whether an alternative names a constructor within the limits (`ctorCheck`), or
is a default, and its arm passes `lexicalCheck`.
-/
def lexicalCheckAlternative (globals : GlobalInfo) (bound : List FVarId) :
    Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ => ctorCheck info && lexicalCheck globals bound code
  | .default code => lexicalCheck globals bound code

end

/-- Every member of an alternative list that passes `lexicalCheckAlternativeList` passes
`lexicalCheckAlternative`. -/
theorem lexicalCheckAlternativeList_of_mem {globals : GlobalInfo} {bound : List FVarId} :
    ∀ {alternatives : List (Alt .impure)},
      lexicalCheckAlternativeList globals bound alternatives = true →
        ∀ alternative ∈ alternatives, lexicalCheckAlternative globals bound alternative = true
  | [], _, _, member => nomatch member
  | _ :: _, checked, _, member => by
      simp only [lexicalCheckAlternativeList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checked.1
      · exact lexicalCheckAlternativeList_of_mem checked.2 _ member

/-- A `let` is ready when its value is and its continuation is ready in every scope whose used
variables are the variable of the `let` or in `bound`, and that has these variables. -/
theorem codeReady_let_of_next {globals : GlobalInfo} {scope : Scope} {bound : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure}
    (valueReady :
      LetReady globals RuntimeLimits.lean64 scope declaration.type declaration.value)
    (used : ∀ fvarId, scope.used fvarId → fvarId ∈ bound)
    (variables : ∀ fvarId ∈ bound, scope.variables fvarId)
    (fresh : bound.contains declaration.fvarId = false)
    (nextReady : ∀ {scope : Scope},
      (∀ fvarId, scope.used fvarId → fvarId ∈ declaration.fvarId :: bound) →
      (∀ fvarId ∈ declaration.fvarId :: bound, scope.variables fvarId) →
      CodeReady globals RuntimeLimits.lean64 scope next) :
    CodeReady globals RuntimeLimits.lean64 scope (.let declaration next) := by
  refine .letDecl valueReady ?_ ?_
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

/-- A `let` is ready when its value is and its continuation passes `lexicalCheck` soundly. -/
theorem codeReady_let {globals : GlobalInfo} {scope : Scope} {bound : List FVarId}
    {declaration : LetDecl .impure} {next : Code .impure}
    (valueReady :
      LetReady globals RuntimeLimits.lean64 scope declaration.type declaration.value)
    (used : ∀ fvarId, scope.used fvarId → fvarId ∈ bound)
    (variables : ∀ fvarId ∈ bound, scope.variables fvarId)
    (fresh : bound.contains declaration.fvarId = false)
    (nextReady : ∀ {scope : Scope} {bound : List FVarId},
      (∀ fvarId, scope.used fvarId → fvarId ∈ bound) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      lexicalCheck globals bound next = true →
      CodeReady globals RuntimeLimits.lean64 scope next)
    (nextChecked : lexicalCheck globals (declaration.fvarId :: bound) next = true) :
    CodeReady globals RuntimeLimits.lean64 scope (.let declaration next) :=
  codeReady_let_of_next valueReady used variables fresh fun used variables =>
    nextReady used variables nextChecked

/-- `lexicalCheck` is sound for bodies certified by `CasesLineReady`. -/
theorem codeReady_of_lexicalCheck {globals : GlobalInfo} {directContext : Direct.Context}
    {code : Code .impure} (ready : CasesLineReady directContext code) :
    ∀ {scope : Scope} {bound : List FVarId},
      (∀ fvarId, scope.used fvarId → fvarId ∈ bound) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      lexicalCheck globals bound code = true →
      CodeReady globals RuntimeLimits.lean64 scope code := by
  induction ready with
  | «return» =>
      intro scope bound used variables checked
      exact .return (variables _ (List.contains_iff_mem.mp checked))
  | erased value _ _ next | natural value _ _ _ next =>
      intro scope bound used variables checked
      simp only [lexicalCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
      exact codeReady_let (by rw [value]; trivial) used variables checked.1.1.1 next checked.2
  | scalar value _ _ next =>
      intro scope bound used variables checked
      simp only [lexicalCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
      exact codeReady_let
        (by rw [value]; exact literalTypeReady_of_literalTyped value checked.1.1.2)
        used variables checked.1.1.1 next checked.2
  | scalarIf _ _ _ arms | scalarSwitch _ _ _ arms =>
      intro scope bound used variables checked
      simp only [lexicalCheck, lexicalCheckAlternatives, Bool.and_eq_true] at checked
      obtain ⟨⟨discriminant, casesChecked⟩, alternativesChecked⟩ := checked
      refine .cases (variables _ (List.contains_iff_mem.mp discriminant))
        (casesReady_of_casesCheck casesChecked) ?_
      intro alternative member
      have alternativeChecked := lexicalCheckAlternativeList_of_mem alternativesChecked _ member
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt info code =>
          simp only [lexicalCheckAlternative, Bool.and_eq_true] at alternativeChecked
          exact .constructor (ctorReady_of_ctorCheck alternativeChecked.1)
            (arms _ member used variables alternativeChecked.2)
      | default code =>
          simp only [lexicalCheckAlternative] at alternativeChecked
          exact .default (arms _ member used variables alternativeChecked)

/--
A body certified by `CasesLineReady` that passes `lexicalCheck` from its
parameters is ready from the scope of its parameters.
-/
theorem codeReady_of_lexicalCheck_parameters {globals : GlobalInfo}
    {directContext : Direct.Context} {code : Code .impure}
    (ready : CasesLineReady directContext code) {parameters : List (Param .impure)}
    (checked : lexicalCheck globals (parameters.map (·.fvarId)) code = true) :
    CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams parameters) code :=
  codeReady_of_lexicalCheck ready
    (fun _ used => (Scope.addParams_used used).resolve_right id)
    (fun _ member => Scope.addParams_variables (.inl member))
    checked

/-! ## Running a body -/

mutual

/--
The run of a body made of scalar literal `let`s, `let`s that project an object
field of a constructor object (`oproj`), `let`s of type `UInt32` that unbox a
tagged value (`unbox`), `cases` blocks and `return`s from the source state
`state`: the returned value and the final state, or `none` for any other body
or when a projection or unbox finds no such object or value. A `cases` block
runs the arm `selectAlt?` selects.
-/
def run (state : CertiLean.Runtime.State) : Code .impure →
    Option (CertiLean.Runtime.Value × CertiLean.Runtime.State)
  | .return fvarId => (state.read fvarId).map fun value => (value, state)
  | .let declaration next =>
      match declaration.value with
      | .lit (.uint8 value) => run (state.write declaration.fvarId (.scalar (.uint8 value))) next
      | .lit (.uint16 value) => run (state.write declaration.fvarId (.scalar (.uint16 value))) next
      | .lit (.uint32 value) => run (state.write declaration.fvarId (.scalar (.uint32 value))) next
      | .lit (.uint64 value) => run (state.write declaration.fvarId (.scalar (.uint64 value))) next
      | .lit (.usize value) => run (state.write declaration.fvarId (.scalar (.usize value))) next
      | .oproj index object =>
          match state.read object with
          | some (.heap address) =>
              match state.heap address with
              | some heapObject =>
                  match heapObject.payload with
                  | .constructor objectFields _ _ =>
                      match objectFields[index]? with
                      | some field => run (state.write declaration.fvarId field) next
                      | none => none
                  | _ => none
              | none => none
          | _ => none
      | .unbox boxed =>
          match ScalarRow.ofImpureType? declaration.type, state.read boxed with
          | some .uint32, some (.tagged payload) =>
              run (state.write declaration.fvarId (.scalar (.uint32 payload.toUInt32))) next
          | _, _ => none
      | _ => none
  | .cases (.mk _ _ discriminant alternatives) =>
      match state.read discriminant with
      | some value =>
          match CertiLean.Runtime.Value.caseTag? value state with
          | some tag => runAlternatives state tag alternatives
          | none => none
      | none => none
  | _ => none

/-- The run of the arm the tag `tag` selects. -/
def runAlternatives (state : CertiLean.Runtime.State) (tag : Nat) :
    Array (Alt .impure) → Option (CertiLean.Runtime.Value × CertiLean.Runtime.State)
  | ⟨alternatives⟩ =>
      match runConstructor state tag alternatives with
      | some result => result
      | none => runDefault state alternatives

/-- The run of the arm of the first alternative with the tag `tag`, if there is one. -/
def runConstructor (state : CertiLean.Runtime.State) (tag : Nat) :
    List (Alt .impure) → Option (Option (CertiLean.Runtime.Value × CertiLean.Runtime.State))
  | [] => none
  | alternative :: alternatives =>
      match runConstructorAlternative state tag alternative with
      | some result => some result
      | none => runConstructor state tag alternatives

/-- The run of the arm of an alternative with the tag `tag`, if it has that tag. -/
def runConstructorAlternative (state : CertiLean.Runtime.State) (tag : Nat) :
    Alt .impure → Option (Option (CertiLean.Runtime.Value × CertiLean.Runtime.State))
  | .ctorAlt info code _ => if info.cidx = tag then some (run state code) else none
  | _ => none

/-- The run of the arm of the first default alternative. -/
def runDefault (state : CertiLean.Runtime.State) :
    List (Alt .impure) → Option (CertiLean.Runtime.Value × CertiLean.Runtime.State)
  | [] => none
  | alternative :: alternatives =>
      match runDefaultAlternative state alternative with
      | some result => result
      | none => runDefault state alternatives

/-- The run of the arm of a default alternative, if it is one. -/
def runDefaultAlternative (state : CertiLean.Runtime.State) :
    Alt .impure → Option (Option (CertiLean.Runtime.Value × CertiLean.Runtime.State))
  | .default code => some (run state code)
  | _ => none

end

/-- Without an alternative with the tag `tag`, `findCtorBody?` finds none either. -/
theorem runConstructor_none {state : CertiLean.Runtime.State} {tag : Nat} :
    ∀ {alternatives : List (Alt .impure)},
      runConstructor state tag alternatives = none → findCtorBody? tag alternatives = none
  | [], _ => rfl
  | alternative :: _, ran => by
      simp only [runConstructor] at ran
      split at ran
      · cases ran
      · next missing =>
          have rest := runConstructor_none ran
          cases alternative with
          | alt _ _ _ pure => cases pure
          | ctorAlt info code =>
              simp only [runConstructorAlternative] at missing
              split at missing
              · cases missing
              · next different => simp only [findCtorBody?, different, ↓reduceIte, rest]
          | default code => simp only [findCtorBody?, rest]

mutual

/-- A result of `run` is the result of a source execution under `literalPrimitives`. -/
theorem run_sound :
    ∀ {state : CertiLean.Runtime.State} {code : Code .impure}
      {value : CertiLean.Runtime.Value} {finalState : CertiLean.Runtime.State},
      run state code = some (value, finalState) →
        Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty state code
          (.returned value finalState)
  | state, .return fvarId, value, finalState, ran => by
      simp only [run, Option.map_eq_some_iff, Prod.mk.injEq] at ran
      obtain ⟨read, readValue, rfl, rfl⟩ := ran
      exact .return readValue
  | state, .let declaration next, value, finalState, ran => by
      simp only [run] at ran
      split at ran
      · next literal declarationValue =>
          exact .letStep (by rw [declarationValue]; exact .literal .uint8) (run_sound ran)
      · next literal declarationValue =>
          exact .letStep (by rw [declarationValue]; exact .literal .uint16) (run_sound ran)
      · next literal declarationValue =>
          exact .letStep (by rw [declarationValue]; exact .literal .uint32) (run_sound ran)
      · next literal declarationValue =>
          exact .letStep (by rw [declarationValue]; exact .literal .uint64) (run_sound ran)
      · next literal declarationValue =>
          exact .letStep (by rw [declarationValue]; exact .literal .usize) (run_sound ran)
      · next index object declarationValue =>
          split at ran
          · next address read =>
              split at ran
              · next heapObject lookup =>
                  split at ran
                  · next objectFields _ _ payload =>
                      split at ran
                      · next field projected =>
                          exact .letStep
                            (by
                              rw [declarationValue]
                              exact .objectProjection read (.constructor lookup payload projected))
                            (run_sound ran)
                      · cases ran
                  · cases ran
              · cases ran
          · cases ran
      · next boxed declarationValue =>
          split at ran
          · next payload row read =>
              exact .letStep
                (by
                  rw [declarationValue, ScalarRow.eq_of_ofImpureType? row]
                  exact .unbox read .uint32)
                (run_sound ran)
          · cases ran
      · cases ran
  | state, .cases (.mk typeName resultType discriminant ⟨alternatives⟩), value, finalState,
      ran => by
      simp only [run, runAlternatives] at ran
      split at ran
      · next discriminantValue read =>
          split at ran
          · next tag tagged =>
              split at ran
              · next result found =>
                  subst ran
                  obtain ⟨body, selected, executed⟩ := runConstructor_sound found
                  exact .cases read tagged
                    (by
                      show selectAlt? tag alternatives = some body
                      unfold selectAlt?
                      rw [selected])
                    executed
              · next missing =>
                  obtain ⟨body, selected, executed⟩ := runDefault_sound ran
                  exact .cases read tagged
                    (by
                      show selectAlt? tag alternatives = some body
                      unfold selectAlt?
                      rw [runConstructor_none missing, selected])
                    executed
          · cases ran
      · cases ran
  | _, .fun .., _, _, ran | _, .jp .., _, _, ran | _, .jmp .., _, _, ran
  | _, .unreach .., _, _, ran | _, .oset .., _, _, ran
  | _, .uset .., _, _, ran | _, .sset .., _, _, ran | _, .setTag .., _, _, ran
  | _, .inc .., _, _, ran | _, .dec .., _, _, ran | _, .del .., _, _, ran => by
      simp [run] at ran

/-- A run of the arm of the first alternative with a tag is an execution of the arm it selects. -/
theorem runConstructor_sound :
    ∀ {state : CertiLean.Runtime.State} {tag : Nat} {alternatives : List (Alt .impure)}
      {value : CertiLean.Runtime.Value} {finalState : CertiLean.Runtime.State},
      runConstructor state tag alternatives = some (some (value, finalState)) →
        ∃ body, findCtorBody? tag alternatives = some body ∧
          Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty state body
            (.returned value finalState)
  | _, _, [], _, _, ran => by cases ran
  | state, tag, alternative :: alternatives, value, finalState, ran => by
      simp only [runConstructor] at ran
      split at ran
      · next result found =>
          simp only [Option.some.injEq] at ran
          subst ran
          obtain ⟨selected, executed⟩ := runConstructorAlternative_sound found
          exact ⟨_, selected alternatives, executed⟩
      · next missing =>
          obtain ⟨body, selected, executed⟩ := runConstructor_sound ran
          refine ⟨body, ?_, executed⟩
          cases alternative with
          | alt _ _ _ pure => cases pure
          | ctorAlt info code =>
              simp only [runConstructorAlternative] at missing
              split at missing
              · cases missing
              · next different => simp only [findCtorBody?, different, ↓reduceIte, selected]
          | default code => simp only [findCtorBody?, selected]

/-- A run of the arm of an alternative with a tag is an execution of that arm. -/
theorem runConstructorAlternative_sound :
    ∀ {state : CertiLean.Runtime.State} {tag : Nat} {alternative : Alt .impure}
      {value : CertiLean.Runtime.Value} {finalState : CertiLean.Runtime.State},
      runConstructorAlternative state tag alternative = some (some (value, finalState)) →
        (∀ alternatives,
          findCtorBody? tag (alternative :: alternatives) = some alternative.getCode) ∧
        Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty state
          alternative.getCode (.returned value finalState)
  | state, tag, .ctorAlt info code _, value, finalState, ran => by
      simp only [runConstructorAlternative] at ran
      split at ran
      · next equal =>
          simp only [Option.some.injEq] at ran
          exact ⟨fun _ => by simp only [findCtorBody?, equal, ↓reduceIte, Alt.getCode],
            run_sound ran⟩
      · cases ran
  | _, _, .alt .., _, _, ran | _, _, .default _, _, _, ran => by
      simp [runConstructorAlternative] at ran

/-- A run of the arm of the first default alternative is an execution of that arm. -/
theorem runDefault_sound :
    ∀ {state : CertiLean.Runtime.State} {alternatives : List (Alt .impure)}
      {value : CertiLean.Runtime.Value} {finalState : CertiLean.Runtime.State},
      runDefault state alternatives = some (value, finalState) →
        ∃ body, findDefaultBody? alternatives = some body ∧
          Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty state body
            (.returned value finalState)
  | _, [], _, _, ran => by cases ran
  | state, alternative :: alternatives, value, finalState, ran => by
      simp only [runDefault] at ran
      split at ran
      · next result found =>
          subst ran
          exact runDefaultAlternative_sound found
      · next missing =>
          obtain ⟨body, selected, executed⟩ := runDefault_sound ran
          refine ⟨body, ?_, executed⟩
          cases alternative with
          | alt _ _ _ pure => cases pure
          | ctorAlt info code => simp only [findDefaultBody?, selected]
          | default code => simp [runDefaultAlternative] at missing

/-- A run of the arm of a default alternative is an execution of that arm. -/
theorem runDefaultAlternative_sound :
    ∀ {state : CertiLean.Runtime.State} {alternative : Alt .impure}
      {alternatives : List (Alt .impure)}
      {value : CertiLean.Runtime.Value} {finalState : CertiLean.Runtime.State},
      runDefaultAlternative state alternative = some (some (value, finalState)) →
        ∃ body, findDefaultBody? (alternative :: alternatives) = some body ∧
          Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty state body
            (.returned value finalState)
  | state, .default code, _, value, finalState, ran => by
      simp only [runDefaultAlternative, Option.some.injEq] at ran
      exact ⟨code, rfl, run_sound ran⟩
  | _, .alt .., _, _, _, ran | _, .ctorAlt .., _, _, _, ran => by
      simp [runDefaultAlternative] at ran

end

/-! ## The lexical check of a whole body

`lexicalCheck (bodyGlobals root)` asks, for each constructor of a `cases` block, for the tags
`constructorTags root` of its name: one pass over the constructors of the whole body for each
constructor, quadratic for a `cases` block with many alternatives. `lexicalCheckBody root` checks
instead that the constructors of a block share the type key of the first and asks for the tags of
the first only; it implies `lexicalCheck (bodyGlobals root)` (`lexicalCheck_of_lexicalCheckBody`).
-/

/-- The tags `constructorTags` depend only on the type key of the name (`constructorTypeKey`). -/
theorem constructorTags_eq_of_typeKey_eq {root : Code .impure} {name name' : Name}
    (same : constructorTypeKey name = constructorTypeKey name') :
    constructorTags root name = constructorTags root name' := by
  simp only [constructorTags, same]

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesDecEq

/--
Whether every constructor of `infos` has the type key of `first` (`constructorTypeKey`) and a tag in
`tags`. The keys are compared by the UTF-8 bytes of their components (`Utf8.Name.bytesDecEq`).
-/
def tagsLegalCheckWith (tags : List Nat) (first : CtorInfo) (infos : List CtorInfo) : Bool :=
  infos.all fun info =>
    decide (constructorTypeKey info.name = constructorTypeKey first.name) && tags.contains info.cidx

end ByteComparisons

/--
Whether the constructors `infos` have the type key of the first and their tags are among the
tags `constructorTags root` of the first.
-/
def tagsLegalCheck (root : Code .impure) : List CtorInfo → Bool
  | [] => true
  | first :: rest => tagsLegalCheckWith (constructorTags root first.name) first (first :: rest)

/-- `casesCheck (bodyGlobals root)`, with the tag conditions checked by `tagsLegalCheck`. -/
def casesCheckBody (root : Code .impure) (cases : Cases .impure) : Bool :=
  decide (cases.alts.size > 0) &&
    decide ((explicitTags cases.alts).Pairwise (· ≠ ·)) &&
    tagsLegalCheck root (explicitConstructors cases.alts) &&
    decide (defaultCount cases.alts ≤ 1) &&
    (decide (defaultCount cases.alts = 1) ||
      (caseTags (bodyGlobals root) cases.alts).all fun tag =>
        (explicitTags cases.alts).contains tag)

/-- A `cases` block that passes `casesCheckBody root` passes `casesCheck (bodyGlobals root
functionArity)`, for every `functionArity`. -/
theorem casesCheck_of_casesCheckBody {root : Code .impure} {cases : Cases .impure}
    {functionArity : Name → Option Nat} (checked : casesCheckBody root cases = true) :
    casesCheck (bodyGlobals root functionArity) cases = true := by
  simp only [casesCheckBody, casesCheck, Bool.and_eq_true] at checked ⊢
  refine ⟨⟨⟨checked.1.1.1, ?_⟩, checked.1.2⟩, checked.2⟩
  have legal := checked.1.1.2
  unfold caseTags
  revert legal
  generalize explicitConstructors cases.alts = infos
  cases infos with
  | nil => intro _; rfl
  | cons first rest =>
      intro legal
      simp only [tagsLegalCheck, tagsLegalCheckWith, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at legal ⊢
      intro info member
      obtain ⟨same, contained⟩ := legal info member
      exact ⟨constructorTags_eq_of_typeKey_eq same, contained⟩

section ByteComparisons

attribute [local instance high] Utf8.FVarId.bytesBEq

mutual

/--
`lexicalCheck (bodyGlobals root)` with the tag conditions of each `cases` block checked by
`casesCheckBody root`.
-/
def lexicalCheckBody (root : Code .impure) : List FVarId → Code .impure → Bool
  | bound, .return fvarId => bound.contains fvarId
  | bound, .let declaration next =>
      !bound.contains declaration.fvarId && literalTyped declaration &&
        valueBound bound declaration.value &&
        lexicalCheckBody root (declaration.fvarId :: bound) next
  | bound, .inc fvarId _ _ _ next _ => bound.contains fvarId && lexicalCheckBody root bound next
  | bound, .cases (.mk typeName resultType discriminant alternatives) =>
      bound.contains discriminant &&
        casesCheckBody root (.mk typeName resultType discriminant alternatives) &&
        lexicalCheckBodyAlternatives root bound alternatives
  | _, _ => false

/-- Whether every alternative passes `lexicalCheckBodyAlternative`. -/
def lexicalCheckBodyAlternatives (root : Code .impure) (bound : List FVarId) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => lexicalCheckBodyAlternativeList root bound alternatives

/-- Whether every alternative of a list passes `lexicalCheckBodyAlternative`. -/
def lexicalCheckBodyAlternativeList (root : Code .impure) (bound : List FVarId) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      lexicalCheckBodyAlternative root bound alternative &&
        lexicalCheckBodyAlternativeList root bound alternatives

/-- `lexicalCheckAlternative (bodyGlobals root)` with `lexicalCheckBody root` for the arm. -/
def lexicalCheckBodyAlternative (root : Code .impure) (bound : List FVarId) :
    Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ => ctorCheck info && lexicalCheckBody root bound code
  | .default code => lexicalCheckBody root bound code

end

end ByteComparisons

mutual

/-- `lexicalCheckBody root` implies `lexicalCheck (bodyGlobals root functionArity)`, for every
`functionArity`: `casesCheck` reads the tags of the globals only. -/
theorem lexicalCheck_of_lexicalCheckBody {root : Code .impure}
    {functionArity : Name → Option Nat} :
    ∀ {bound : List FVarId} {code : Code .impure},
      lexicalCheckBody root bound code = true →
        lexicalCheck (bodyGlobals root functionArity) bound code = true
  | bound, .return fvarId, checked => by
      simpa only [lexicalCheckBody, lexicalCheck, Utf8.FVarId.contains_bytesBEq] using checked
  | bound, .let declaration next, checked => by
      simp only [lexicalCheckBody, lexicalCheck, Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true]
        at checked ⊢
      exact ⟨checked.1, lexicalCheck_of_lexicalCheckBody checked.2⟩
  | bound, .inc _ _ _ _ next _, checked => by
      simp only [lexicalCheckBody, lexicalCheck, Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true]
        at checked ⊢
      exact ⟨checked.1, lexicalCheck_of_lexicalCheckBody checked.2⟩
  | bound, .cases (.mk typeName resultType discriminant ⟨alternatives⟩), checked => by
      simp only [lexicalCheckBody, lexicalCheck, lexicalCheckBodyAlternatives,
        lexicalCheckAlternatives, Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked ⊢
      exact ⟨⟨checked.1.1, casesCheck_of_casesCheckBody checked.1.2⟩,
        lexicalCheckAlternativeList_of_lexicalCheckBodyAlternativeList checked.2⟩
  | _, .fun .., checked | _, .jp .., checked | _, .jmp .., checked
  | _, .unreach .., checked | _, .oset .., checked
  | _, .uset .., checked | _, .sset .., checked | _, .setTag .., checked
  | _, .dec .., checked | _, .del .., checked => by
      simp [lexicalCheckBody] at checked

/--
`lexicalCheckBodyAlternativeList root` implies `lexicalCheckAlternativeList (bodyGlobals root)`.
-/
theorem lexicalCheckAlternativeList_of_lexicalCheckBodyAlternativeList {root : Code .impure}
    {functionArity : Name → Option Nat} {bound : List FVarId} :
    ∀ {alternatives : List (Alt .impure)},
      lexicalCheckBodyAlternativeList root bound alternatives = true →
        lexicalCheckAlternativeList (bodyGlobals root functionArity) bound alternatives = true
  | [], _ => rfl
  | alternative :: alternatives, checked => by
      simp only [lexicalCheckBodyAlternativeList, lexicalCheckAlternativeList,
        Bool.and_eq_true] at checked ⊢
      exact ⟨lexicalCheckAlternative_of_lexicalCheckBodyAlternative checked.1,
        lexicalCheckAlternativeList_of_lexicalCheckBodyAlternativeList checked.2⟩

/-- `lexicalCheckBodyAlternative root` implies `lexicalCheckAlternative (bodyGlobals root)`. -/
theorem lexicalCheckAlternative_of_lexicalCheckBodyAlternative {root : Code .impure}
    {functionArity : Name → Option Nat} {bound : List FVarId} :
    ∀ {alternative : Alt .impure},
      lexicalCheckBodyAlternative root bound alternative = true →
        lexicalCheckAlternative (bodyGlobals root functionArity) bound alternative = true
  | .alt .., checked => by simp [lexicalCheckBodyAlternative] at checked
  | .ctorAlt info code _, checked => by
      simp only [lexicalCheckBodyAlternative, lexicalCheckAlternative, Bool.and_eq_true]
        at checked ⊢
      exact ⟨checked.1, lexicalCheck_of_lexicalCheckBody checked.2⟩
  | .default code, checked => by
      simp only [lexicalCheckBodyAlternative, lexicalCheckAlternative] at checked ⊢
      exact lexicalCheck_of_lexicalCheckBody checked

end

end CertiLean.EndToEnd
