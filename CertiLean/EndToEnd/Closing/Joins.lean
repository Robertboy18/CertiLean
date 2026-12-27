/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing
public import CertiLean.Simulation.Concrete.Jump.Nested
public import CertiLean.Simulation.Concrete.Jump.Steps
public import CertiLean.Simulation.Concrete.Root.Section

import all Lean.Compiler.LCNF.Basic

/-!
# The closing theorem for bodies with join points

The closing theorem `Closing.Input.refines` takes the bodies of a fragment (`Fragment.accepts`),
which declare no join point. This file closes the bodies with join points that
`JoinBodyReady.check` accepts with no leaf: join declarations, jumps, `if`s on a byte, scalar
and small natural literal `let`s and returns, with the joins declared anywhere in the body.

`joinLexicalCheck` is the lexical check of such a body (`CodeReady` from the scope of the
parameters): it follows the variables a body binds, the variables it may read and the join points
with their arities, and checks the tags of its `cases` blocks against the constructors of all its
join bodies and continuations (`joinTagRoot`). `Closing.joinsBodyCheck` is the conjunction of the
two checks.

`Closing.Input.joinsCheck` is the readiness check of an input whose body passes
`joinsBodyCheck`, with the checks of the declaration, the entry and the names of `Input.check`,
and `Closing.Input.of_joinsCheck` turns it into `Closing.Input.JoinsReady`. Under `JoinsReady`,
`Closing.Input.JoinsReady.refines` states `Refines` for the contract of the fragment `casesLine`,
from the framed simulation `JoinBodyReady.framedOn_of_check` with the structural jump environment
of every certified function (`JumpStructuralEnvironment.ofCertified`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- Adding parameters to a scope keeps its join points. -/
theorem _root_.CertiLean.Scope.addParams_joins :
    ∀ {scope : Scope} {parameters : List (Param .impure)},
      (scope.addParams parameters).joins = scope.joins
  | _, [] => rfl
  | scope, parameter :: parameters =>
      Scope.addParams_joins (scope := scope.addParam parameter) (parameters := parameters)

namespace Closing

section Readiness

variable {invariant : CertiLean.Runtime.State → Prop}
  {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
  {returnType : Expr}

/-- A body certified by `JoinBodyReady` with no leaf whose `let` steps are steps of `JoinLetStep`,
full applications of functions other than `currentFunction`, object projections (`oproj`),
unboxings (`unbox`) or scalar and `usize` field reads (`sproj`, `uproj`) makes no self call. -/
theorem selfCallsReady_of_joinBodyReady {currentFunction : Name}
    {currentParameters : List (Param .impure)} {env : JoinEnv} {code : Code .impure}
    {letStep : LetDecl .impure → Prop}
    (ready :
      JoinBodyReady invariant primitives directContext returnType (fun _ => False) letStep env
        code)
    (steps : ∀ declaration, letStep declaration → JoinLetStep declaration ∨
      (∃ name arguments, declaration.value = .fap name arguments ∧ name ≠ currentFunction) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId) :
    Readiness.CodeSelfCallsReady currentFunction currentParameters code := by
  induction ready with
  | leaf impossible => exact impossible.elim
  | «return» => exact .return
  | persistentInc _ next => exact .increment next
  | jmp => exact .jump
  | jp _ _ _ _ body next => exact .joinPoint body next
  | scalarLiteralLet valueShape _ _ _ next | naturalLet valueShape _ _ _ _ next =>
      exact .letDecl (by rw [valueShape]; trivial) next
  | scalarIf _ _ _ _ arms | objectCases _ _ _ _ _ arms =>
      exact .cases fun alternative member =>
        CasesLineReady.altSelfCallsReady (arms alternative member)
  | stepLet step _ _ next =>
      refine .letDecl ?_ next
      rcases steps _ step with step | ⟨_, _, valueShape, different⟩ | ⟨_, _, valueShape⟩ |
          ⟨_, valueShape⟩ | ⟨_, _, _, valueShape⟩ | ⟨_, _, valueShape⟩
      · cases step with
        | box valueShape | constructor valueShape _ => rw [valueShape]; trivial
        | boxedScalar valueShape _ _ =>
            rcases valueShape.erased_or_ctor with valueShape | ⟨_, _, valueShape⟩ <;>
              (rw [valueShape]; trivial)
      · rw [valueShape]
        exact fun same => absurd same different
      all_goals (rw [valueShape]; trivial)

/-- A body certified by `JoinBodyReady` with no leaf whose `let` steps are steps of `JoinLetStep`,
full applications, object projections (`oproj`), unboxings (`unbox`) or scalar and `usize` field
reads (`sproj`, `uproj`) creates no partial
application and has no function-local partial-application obligation. -/
theorem partialApplicationsReady_of_joinBodyReady {env : JoinEnv} {code : Code .impure}
    {letStep : LetDecl .impure → Prop}
    (ready :
      JoinBodyReady invariant primitives directContext returnType (fun _ => False) letStep env
        code)
    (steps : ∀ declaration, letStep declaration → JoinLetStep declaration ∨
      (∃ name arguments, declaration.value = .fap name arguments) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId) :
    (∀ {model : ClightSemantics.Model} {context : Direct.Context}
        {clightContext : ToClight.Context},
        Nonempty (PartialApplicationReadiness.CodeReady model context clightContext code)) ∧
      ∀ {context : Direct.Context} {clightContext : ToClight.Context}
        {function : Clight.Function},
        Nonempty
          (PartialApplicationLocalReadiness.CodeReady context clightContext function code) := by
  induction ready with
  | leaf impossible => exact impossible.elim
  | «return» => exact ⟨⟨.return⟩, ⟨.return⟩⟩
  | persistentInc _ next =>
      exact ⟨Nonempty.elim next.1 fun rest => ⟨.increment rest⟩,
        Nonempty.elim next.2 fun rest => ⟨.increment rest⟩⟩
  | jmp => exact ⟨⟨.jump⟩, ⟨.jump⟩⟩
  | jp _ _ _ _ body next =>
      exact ⟨Nonempty.elim body.1 fun body =>
          Nonempty.elim next.1 fun next => ⟨.joinPoint body next⟩,
        Nonempty.elim body.2 fun body =>
          Nonempty.elim next.2 fun next => ⟨.joinPoint body next⟩⟩
  | scalarLiteralLet valueShape _ _ _ next | naturalLet valueShape _ _ _ _ next =>
      exact ⟨Nonempty.elim next.1 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩,
        Nonempty.elim next.2 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩⟩
  | scalarIf _ _ _ _ arms | objectCases _ _ _ _ _ arms =>
      exact ⟨Nonempty.elim (CasesLineReady.altsPartialApplicationsReady fun alternative member =>
            (arms alternative member).1) fun alternatives => ⟨.cases alternatives⟩,
        Nonempty.elim (CasesLineReady.altsLocalPartialApplicationsReady fun alternative member =>
            (arms alternative member).2) fun alternatives => ⟨.cases alternatives⟩⟩
  | stepLet step _ _ next =>
      rcases steps _ step with step | ⟨_, _, valueShape⟩ | ⟨_, _, valueShape⟩ | ⟨_, valueShape⟩ |
          ⟨_, _, _, valueShape⟩ | ⟨_, _, valueShape⟩
      · cases step with
        | box valueShape | constructor valueShape _ =>
          exact ⟨Nonempty.elim next.1 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩,
            Nonempty.elim next.2 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩⟩
        | boxedScalar valueShape _ _ =>
          rcases valueShape.erased_or_ctor with valueShape | ⟨_, _, valueShape⟩ <;>
          exact ⟨Nonempty.elim next.1 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩,
            Nonempty.elim next.2 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩⟩
      all_goals
        exact ⟨Nonempty.elim next.1 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩,
          Nonempty.elim next.2 fun rest => ⟨.letDecl (by rw [valueShape]; exact ()) rest⟩⟩

end Readiness

/-! ## The lexical check of a body with join points -/

/-- The segments of a body that its join declarations and `let`s split: the segments of each
join body and of the continuation after a join declaration, the segments of the continuation of
a `let`, and the body itself otherwise. -/
def joinSegments : Code .impure → List (Code .impure)
  | .jp ⟨_, _, _, _, value⟩ next => joinSegments value ++ joinSegments next
  | .let _ next => joinSegments next
  | code => [code]
termination_by structural code => code

/-- A `cases` block whose default alternatives are the segments of `code` (`joinSegments`): its
constructors (`constructors`) are those of the `cases` blocks of all the segments, so that
`bodyGlobals (joinTagRoot code)` has the tags of every `cases` block of the join bodies and
continuations of `code`. -/
def joinTagRoot (code : Code .impure) : Code .impure :=
  .cases ⟨default, default, default, ⟨(joinSegments code).map fun segment => .default segment⟩⟩

section ByteComparisons

attribute [local instance high] Utf8.FVarId.bytesBEq

/-- Whether the join point `fvarId` with `arity` parameters is one of `joins`. The variables are
compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def joinDeclared (fvarId : FVarId) (arity : Nat) : List (FVarId × Nat) → Bool
  | [] => false
  | join :: joins => (join.1 == fvarId && join.2 == arity) || joinDeclared fvarId arity joins

/-- Whether the parameters of a join point bind distinct variables, none of them in `seen`. -/
def joinParamsCheck : List FVarId → List (Param .impure) → Bool
  | _, [] => true
  | seen, parameter :: parameters =>
      !seen.contains parameter.fvarId && joinParamsCheck (parameter.fvarId :: seen) parameters

/-- Whether a `box` value boxes a bound variable of a boxing scalar type, a constructor value
is within the limits `RuntimeLimits.lean64`, has as many arguments as fields and reads bound
variables, a full application has the arity `functionArity` gives its function and reads bound
variables, a projection (`oproj`) reads a bound variable, an unboxing reads a bound variable
into the boxing scalar type `type` of the `let`, a scalar field read (`sproj`) reads a bound
variable into the stored scalar type `type`, and a `usize` field read (`uproj`) reads a bound
variable; every other value passes. -/
def joinStepValueCheck (functionArity : Name → Option Nat) (bound : List FVarId) (type : Expr) :
    LetValue .impure → Bool
  | .box boxedType valueId => bound.contains valueId && boxingScalarType? boxedType
  | .ctor info arguments =>
      ctorCheck info && decide (arguments.size = info.size) && argumentsCheck bound arguments
  | .fap name arguments =>
      decide (functionArity name = some arguments.size) && argumentsCheck bound arguments
  | .oproj _ objectId => bound.contains objectId
  | .unbox valueId => bound.contains valueId && boxingScalarType? type
  | .sproj _ _ objectId => bound.contains objectId && storedScalarType? type
  | .uproj _ objectId => bound.contains objectId
  | _ => true

mutual

/--
Whether, starting from the variables `seen` the body may not bind, the variables `bound` it may
read and the join points `joins` with their arities it may jump to, every `let` of a body binds
a variable not seen before and has the type of its literal, every `box`, constructor, full
application, projection, unboxing and field read value passes `joinStepValueCheck` over
`functionArity`, `bound` and the type of the `let`, every join declaration binds a join point
and parameters not seen before, its body passes the check with its parameters bound and its
continuation with the join point added, every jump goes to one of
`joins` with as many arguments as parameters and reads bound variables, every `cases` block
inspects a bound variable and meets the tag conditions with the tags of `root`
(`casesCheckBody`), every constructor of an alternative is within the limits
`RuntimeLimits.lean64`, every returned variable is bound, and every increment reads a bound
variable before a body that passes the check.
-/
def joinLexicalCheck (root : Code .impure) (functionArity : Name → Option Nat) :
    List FVarId → List FVarId → List (FVarId × Nat) → Code .impure → Bool
  | _, bound, _, .return fvarId => bound.contains fvarId
  | seen, bound, joins, .let declaration next =>
      !seen.contains declaration.fvarId && literalTyped declaration &&
        joinStepValueCheck functionArity bound declaration.type declaration.value &&
        joinLexicalCheck root functionArity (declaration.fvarId :: seen)
          (declaration.fvarId :: bound) joins next
  | seen, bound, joins, .jp ⟨fvarId, _, params, _, value⟩ next =>
      !seen.contains fvarId && joinParamsCheck (fvarId :: seen) params.toList &&
        joinLexicalCheck root functionArity (params.toList.map (·.fvarId) ++ seen)
          (params.toList.map (·.fvarId) ++ bound) joins value &&
        joinLexicalCheck root functionArity (fvarId :: seen) bound
          ((fvarId, params.size) :: joins) next
  | _, bound, joins, .jmp fvarId arguments =>
      joinDeclared fvarId arguments.size joins && argumentsCheck bound arguments
  | seen, bound, joins, .cases (.mk typeName resultType discriminant alternatives) =>
      bound.contains discriminant &&
        casesCheckBody root (.mk typeName resultType discriminant alternatives) &&
        joinLexicalCheckAlternatives root functionArity seen bound joins alternatives
  | seen, bound, joins, .inc fvarId _ _ _ next _ =>
      bound.contains fvarId && joinLexicalCheck root functionArity seen bound joins next
  | _, _, _, _ => false

/-- Whether every alternative passes `joinLexicalCheckAlternative`. -/
def joinLexicalCheckAlternatives (root : Code .impure)
    (functionArity : Name → Option Nat) (seen bound : List FVarId)
    (joins : List (FVarId × Nat)) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ =>
      joinLexicalCheckAlternativeList root functionArity seen bound joins alternatives

/-- Whether every alternative of a list passes `joinLexicalCheckAlternative`. -/
def joinLexicalCheckAlternativeList (root : Code .impure)
    (functionArity : Name → Option Nat) (seen bound : List FVarId)
    (joins : List (FVarId × Nat)) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      joinLexicalCheckAlternative root functionArity seen bound joins alternative &&
        joinLexicalCheckAlternativeList root functionArity seen bound joins alternatives

/-- Whether an alternative names a constructor within the limits (`ctorCheck`), or is a default,
and its arm passes `joinLexicalCheck`. -/
def joinLexicalCheckAlternative (root : Code .impure)
    (functionArity : Name → Option Nat) (seen bound : List FVarId)
    (joins : List (FVarId × Nat)) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ =>
      ctorCheck info && joinLexicalCheck root functionArity seen bound joins code
  | .default code => joinLexicalCheck root functionArity seen bound joins code

end

end ByteComparisons

/-- A join point that `joinDeclared` finds in `joins` has every property of the members of
`joins`. -/
theorem joins_of_joinDeclared {holds : FVarId → Nat → Prop} {fvarId : FVarId} {arity : Nat} :
    ∀ {joins : List (FVarId × Nat)}, (∀ join ∈ joins, holds join.1 join.2) →
      joinDeclared fvarId arity joins = true → holds fvarId arity
  | [], _, checked => by simp [joinDeclared] at checked
  | join :: joins, hold, checked => by
      simp only [joinDeclared, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with ⟨same, sameArity⟩ | checked
      · have same : join.1 = fvarId :=
          @LawfulBEq.eq_of_beq _ Utf8.FVarId.bytesBEq Utf8.FVarId.bytesLawfulBEq _ _ same
        have sameArity : join.2 = arity := beq_iff_eq.mp sameArity
        rw [← same, ← sameArity]
        exact hold join List.mem_cons_self
      · exact joins_of_joinDeclared (fun other member => hold other (List.mem_cons_of_mem _ member))
          checked

/-- The parameters of a join point that pass `joinParamsCheck` from `seen`, which contains the
used variables of `scope` and the join point `joinId`, are fresh in `scope`, distinct from
`joinId`, and none of them is in `seen`. -/
theorem paramsReady_of_joinParamsCheck {scope : Scope} {joinId : FVarId} :
    ∀ {seen : List FVarId} {parameters : List (Param .impure)},
      (∀ fvarId, scope.used fvarId → fvarId ∈ seen) → joinId ∈ seen →
      joinParamsCheck seen parameters = true →
        ParamsFresh scope parameters ∧ ParamsDistinctFrom joinId parameters ∧
          ∀ parameter ∈ parameters, parameter.fvarId ∉ seen
  | _, [], _, _, _ => ⟨⟨List.Pairwise.nil, trivial⟩, trivial, fun _ member => nomatch member⟩
  | seen, parameter :: parameters, used, joinSeen, checked => by
      simp only [joinParamsCheck, Bool.and_eq_true, Bool.not_eq_true',
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨fresh, rest⟩ := checked
      have unseen : parameter.fvarId ∉ seen := fun member =>
        Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr member)
      obtain ⟨⟨pairwise, freshRest⟩, distinctRest, unseenRest⟩ :=
        paramsReady_of_joinParamsCheck (scope := scope) (joinId := joinId)
          (seen := parameter.fvarId :: seen)
          (fun fvarId usedVariable => List.mem_cons_of_mem _ (used fvarId usedVariable))
          (List.mem_cons_of_mem _ joinSeen) rest
      refine ⟨⟨List.pairwise_cons.mpr ⟨fun other member same => ?_, pairwise⟩,
          fun usedVariable => unseen (used _ usedVariable), freshRest⟩,
        ⟨fun same => unseen (same ▸ joinSeen), distinctRest⟩, ?_⟩
      · exact unseenRest other member (same ▸ List.mem_cons_self ..)
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact unseen
        · exact fun inSeen => unseenRest other member (List.mem_cons_of_mem _ inSeen)

/-- Every alternative of a list that passes `joinLexicalCheckAlternativeList` passes
`joinLexicalCheckAlternative` with the same root, arities, `seen`, `bound` and `joins`. -/
theorem joinLexicalCheckAlternativeList_of_mem {root : Code .impure}
    {functionArity : Name → Option Nat} {seen bound : List FVarId} {joins : List (FVarId × Nat)} :
    ∀ {alternatives : List (Alt .impure)},
      joinLexicalCheckAlternativeList root functionArity seen bound joins alternatives = true →
        ∀ alternative ∈ alternatives,
          joinLexicalCheckAlternative root functionArity seen bound joins alternative = true
  | [], _, _, member => nomatch member
  | _ :: _, checked, _, member => by
      simp only [joinLexicalCheckAlternativeList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checked.1
      · exact joinLexicalCheckAlternativeList_of_mem checked.2 _ member

section Lexical

variable {invariant : CertiLean.Runtime.State → Prop}
  {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
  {returnType : Expr}

/-- `joinLexicalCheck` is sound for bodies certified by `JoinBodyReady` with no leaf whose `let`
steps are steps of `JoinLetStep`, full applications, object projections (`oproj`), unboxings
(`unbox`) or scalar and `usize` field reads (`sproj`, `uproj`): from a scope whose used variables
are in `seen`, which binds the variables of `bound` and declares the join points of `joins` with
their arities, a body that passes the check over `functionArity` is ready (`CodeReady`) with the
tags of `root` and the arities `functionArity`. -/
theorem codeReady_of_joinLexicalCheck {root : Code .impure} {functionArity : Name → Option Nat}
    {env : JoinEnv} {code : Code .impure} {letStep : LetDecl .impure → Prop}
    (ready :
      JoinBodyReady invariant primitives directContext returnType (fun _ => False) letStep env
        code)
    (steps : ∀ declaration, letStep declaration → JoinLetStep declaration ∨
      (∃ name arguments, declaration.value = .fap name arguments) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId) :
    ∀ {scope : Scope} {seen bound : List FVarId} {joins : List (FVarId × Nat)},
      (∀ fvarId, scope.used fvarId → fvarId ∈ seen) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      (∀ join ∈ joins, scope.joins join.1 join.2) →
      joinLexicalCheck root functionArity seen bound joins code = true →
      CodeReady (bodyGlobals root functionArity) RuntimeLimits.lean64 scope code := by
  induction ready with
  | leaf impossible => exact impossible.elim
  | «return» fvarId =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [joinLexicalCheck, Utf8.FVarId.contains_bytesBEq] at checked
      exact .return (variables _ (List.contains_iff_mem.mp checked))
  | @jmp env fvarId declaration arguments =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [joinLexicalCheck, Bool.and_eq_true] at checked
      exact .jump (joins_of_joinDeclared (holds := scope.joins) joinsHold checked.1)
        (argsReady_of_argumentsCheck variables checked.2)
  | @jp env declaration next _ _ _ _ bodyIH nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      obtain ⟨fvarId, binderName, parameters, type, value⟩ := declaration
      simp only [joinLexicalCheck, Bool.and_eq_true, Bool.not_eq_true',
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨⟨fresh, parametersChecked⟩, bodyChecked⟩, nextChecked⟩ := checked
      obtain ⟨parametersFresh, parametersDistinct, -⟩ :=
        paramsReady_of_joinParamsCheck (scope := scope) (joinId := fvarId)
          (seen := fvarId :: seen)
          (fun other usedVariable => List.mem_cons_of_mem _ (used other usedVariable))
          List.mem_cons_self parametersChecked
      refine .joinPoint
        (fun usedJoin => Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedJoin)))
        parametersFresh parametersDistinct ?_ ?_
      · refine bodyIH ?_ ?_ ?_ bodyChecked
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
      · refine nextIH ?_ variables ?_ nextChecked
        · intro other usedVariable
          rcases usedVariable with rfl | usedBefore
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (used _ usedBefore)
        · intro join member
          rcases List.mem_cons.mp member with rfl | member
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (joinsHold join member)
  | scalarLiteralLet valueShape _ _ _ nextIH | naturalLet valueShape _ _ _ _ nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [joinLexicalCheck, Bool.and_eq_true, Bool.not_eq_true',
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨⟨fresh, typed⟩, -⟩, nextChecked⟩ := checked
      refine .letDecl (by rw [valueShape]; exact literalTypeReady_of_literalTyped valueShape typed)
        (fun usedFresh =>
          Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedFresh))) ?_
      refine nextIH ?_ ?_ joinsHold nextChecked
      · intro other usedVariable
        rcases usedVariable with rfl | usedBefore
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (used _ usedBefore)
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact .inl rfl
        · exact .inr (variables _ member)
  | scalarIf _ _ _ _ armsIH | objectCases _ _ _ _ _ armsIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [joinLexicalCheck, joinLexicalCheckAlternatives, Bool.and_eq_true,
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨discriminantBound, casesChecked⟩, alternativesChecked⟩ := checked
      refine .cases (variables _ (List.contains_iff_mem.mp discriminantBound))
        (casesReady_of_casesCheck (casesCheck_of_casesCheckBody casesChecked)) ?_
      intro alternative member
      have alternativeChecked :=
        joinLexicalCheckAlternativeList_of_mem alternativesChecked _ member
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt info code =>
          simp only [joinLexicalCheckAlternative, Bool.and_eq_true] at alternativeChecked
          exact .constructor (ctorReady_of_ctorCheck alternativeChecked.1)
            (armsIH _ member used variables joinsHold alternativeChecked.2)
      | default code =>
          simp only [joinLexicalCheckAlternative] at alternativeChecked
          exact .default (armsIH _ member used variables joinsHold alternativeChecked)
  | persistentInc _ nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [joinLexicalCheck, Bool.and_eq_true, Utf8.FVarId.contains_bytesBEq] at checked
      exact .increment (variables _ (List.contains_iff_mem.mp checked.1))
        (nextIH used variables joinsHold checked.2)
  | @stepLet env declaration next step _ _ nextIH =>
      intro scope seen bound joins used variables joinsHold checked
      simp only [joinLexicalCheck, Bool.and_eq_true, Bool.not_eq_true',
        Utf8.FVarId.contains_bytesBEq] at checked
      obtain ⟨⟨⟨fresh, -⟩, valueChecked⟩, nextChecked⟩ := checked
      have value : LetReady (bodyGlobals root functionArity) RuntimeLimits.lean64 scope
          declaration.type declaration.value := by
        rcases steps _ step with step | ⟨_, _, valueShape⟩ | ⟨_, _, valueShape⟩ | ⟨_, valueShape⟩ |
            ⟨_, _, _, valueShape⟩ | ⟨_, _, valueShape⟩
        rotate_left
        · rw [valueShape] at valueChecked ⊢
          simp only [joinStepValueCheck, Bool.and_eq_true, decide_eq_true_eq] at valueChecked
          exact ⟨valueChecked.1, argsReady_of_argumentsCheck variables valueChecked.2⟩
        · rw [valueShape] at valueChecked ⊢
          simp only [joinStepValueCheck, Utf8.FVarId.contains_bytesBEq] at valueChecked
          exact variables _ (List.contains_iff_mem.mp valueChecked)
        · rw [valueShape] at valueChecked ⊢
          simp only [joinStepValueCheck, Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true]
            at valueChecked
          exact ⟨variables _ (List.contains_iff_mem.mp valueChecked.1), valueChecked.2⟩
        · rw [valueShape] at valueChecked ⊢
          simp only [joinStepValueCheck, Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true]
            at valueChecked
          exact ⟨variables _ (List.contains_iff_mem.mp valueChecked.1),
            (storedScalarType?_eq_true_iff _).mp valueChecked.2⟩
        · rw [valueShape] at valueChecked ⊢
          simp only [joinStepValueCheck, Utf8.FVarId.contains_bytesBEq] at valueChecked
          exact variables _ (List.contains_iff_mem.mp valueChecked)
        cases step with
        | box valueShape =>
            rw [valueShape] at valueChecked ⊢
            simp only [joinStepValueCheck, Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true]
              at valueChecked
            exact ⟨variables _ (List.contains_iff_mem.mp valueChecked.1), valueChecked.2⟩
        | constructor valueShape _ =>
            rw [valueShape] at valueChecked ⊢
            simp only [joinStepValueCheck, Bool.and_eq_true, decide_eq_true_eq] at valueChecked
            exact ⟨ctorReady_of_ctorCheck valueChecked.1.1, valueChecked.1.2,
              argsReady_of_argumentsCheck variables valueChecked.2⟩
        | boxedScalar valueShape _ _ =>
            rcases valueShape.erased_or_ctor with valueShape | ⟨_, _, valueShape⟩
            · rw [valueShape]
              trivial
            · rw [valueShape] at valueChecked ⊢
              simp only [joinStepValueCheck, Bool.and_eq_true, decide_eq_true_eq] at valueChecked
              exact ⟨ctorReady_of_ctorCheck valueChecked.1.1, valueChecked.1.2,
                argsReady_of_argumentsCheck variables valueChecked.2⟩
      refine .letDecl value
        (fun usedFresh =>
          Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (used _ usedFresh))) ?_
      refine nextIH ?_ ?_ joinsHold nextChecked
      · intro other usedVariable
        rcases usedVariable with rfl | usedBefore
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (used _ usedBefore)
      · intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact .inl rfl
        · exact .inr (variables _ member)

/-- A body certified by `JoinBodyReady` with no leaf, whose `let` steps are steps of
`JoinLetStep`, full applications, object projections (`oproj`), unboxings (`unbox`) or scalar and
`usize` field reads (`sproj`, `uproj`), that passes `joinLexicalCheck` over `functionArity` from
its parameters is ready from the scope of its parameters. -/
theorem codeReady_of_joinLexicalCheck_parameters {root : Code .impure}
    {functionArity : Name → Option Nat} {env : JoinEnv} {code : Code .impure}
    {letStep : LetDecl .impure → Prop}
    (ready :
      JoinBodyReady invariant primitives directContext returnType (fun _ => False) letStep env
        code)
    (steps : ∀ declaration, letStep declaration → JoinLetStep declaration ∨
      (∃ name arguments, declaration.value = .fap name arguments) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId)
    {parameters : List (Param .impure)}
    (checked :
      joinLexicalCheck root functionArity (parameters.map (·.fvarId))
        (parameters.map (·.fvarId)) [] code = true) :
    CodeReady (bodyGlobals root functionArity) RuntimeLimits.lean64
      (Scope.empty.addParams parameters) code :=
  codeReady_of_joinLexicalCheck ready steps (seen := parameters.map (·.fvarId))
    (bound := parameters.map (·.fvarId)) (joins := [])
    (fun _ used => (Scope.addParams_used used).resolve_right id)
    (fun _ member => Scope.addParams_variables (.inl member))
    (fun _ member => nomatch member)
    checked

end Lexical

/-- The check of a body with join points: `JoinBodyReady.check` with no leaf and
`joinLexicalCheck` from the parameters with the tags of `joinTagRoot code`. -/
def joinsBodyCheck (directContext : Direct.Context) (returnType : Expr)
    (parameters : List (Param .impure)) (code : Code .impure) : Bool :=
  JoinBodyReady.check directContext returnType (fun _ => false) (fun _ => false) [] code &&
    joinLexicalCheck (joinTagRoot code) (fun _ => none) (parameters.map (·.fvarId))
      (parameters.map (·.fvarId)) [] code

namespace Input

variable (input : Input)

/-- `joinsBodyCheck` on the body of the input. -/
def joinsBody : Bool :=
  joinsBodyCheck input.directContext input.declaration.type input.parameters input.code

/-- Whether the declaration has at most `closureMaxArgs` parameters, so that its C definition
is not boxed. -/
def unboxedCheck : Bool :=
  decide (input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs)

/-- The readiness check of the closing theorem for a body with join points: `joinsBody`,
`unboxedCheck`, `nonvoidCheck` and the checks of the declaration, the entry and the names of
`check`. -/
def joinsCheck : Bool :=
  input.isCode && input.joinsBody && input.unboxedCheck && input.nonvoidCheck &&
    input.functionCheck && input.entryCheck && input.namesCheck && input.localNamesCheck

/--
The facts `JoinsReady.refines` needs about the emitted function: the declaration has the body
`input.code`, which `JoinBodyReady.check` accepts with no leaf and which passes
`joinLexicalCheck` from the parameters with the tags of
`joinTagRoot input.code`; the declaration has at most `closureMaxArgs` parameters, none of them
of the void type; and the facts of `Ready` about the function, the entry and the names.
-/
structure JoinsReady : Prop where
  value : input.declaration.value = .code input.code
  joinBody :
    JoinBodyReady.check input.directContext input.declaration.type (fun _ => false)
      (fun _ => false) [] input.code = true
  lexical :
    joinLexicalCheck (joinTagRoot input.code) (fun _ => none)
      (input.parameters.map (·.fvarId))
      (input.parameters.map (·.fvarId)) [] input.code = true
  unboxed : input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs
  nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false
  function :
    ∃ info,
      Direct.requireFunction (input.resolved.context input.runtime) input.declaration.name =
          .ok info ∧
        ¬(info.hasInitAttribute || info.declarationMode = .simpleGround) ∧
        ConstructorCorrespondence.emitDefinitionUnpack input.directContext
            (input.declaration.params.size > input.directContext.closureMaxArgs &&
              info.boxedName)
            input.declaration =
          .ok []
  entry :
    ∃ parameters parameterState,
      (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
          { stringTable := input.stringTable } =
        .ok (parameters, parameterState) ∧
      List.Forall₂ (ParameterReady input.directContext parameterState.locals)
        input.parameters input.function.parameters ∧
      parameterState.SourceIdentifiersAgree LP64ClightContext.context ∧
      ∃ body, Direct.emitCode input.directContext input.code = .ok body ∧
        ∃ statements finalState,
          (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState =
            .ok (statements, finalState)
  namesNodup : ((input.function.parameters ++ input.function.variables).map Prod.fst).Nodup
  localNamesNodup : ((localCNames input.resolved.internalized.locals).map Prod.snd).Nodup

/-- `joinsCheck` is sound. -/
theorem of_joinsCheck (checked : input.joinsCheck = true) : input.JoinsReady := by
  simp only [joinsCheck, joinsBody, joinsBodyCheck, unboxedCheck, nonvoidCheck,
    Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨isCode, joinBody, lexical⟩, unboxed⟩, nonvoid⟩, function⟩, entry⟩,
    names⟩, localNames⟩ := checked
  exact {
    value := input.value_of_isCode isCode
    joinBody
    lexical
    unboxed := of_decide_eq_true unboxed
    nonvoid := fun parameter member => by
      have passed := List.all_eq_true.mp nonvoid parameter member
      rw [Utf8.Expr.bytesIsVoid_eq] at passed
      simpa using passed
    function := input.of_functionCheck function
    entry := input.of_entryCheck entry
    namesNodup := nodup_of_natNodupCheck_map _ names
    localNamesNodup := nodup_of_natNodupCheck_map _ localNames }

/-- `of_joinsCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`). -/
theorem of_joinsCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).joinsCheck = true) :
    input.JoinsReady := by
  have ready := of_joinsCheck _ checked
  rwa [withEvaluation_eq] at ready

/-! ## The closing theorem for bodies with join points -/

/--
**The Clight function of a declaration whose body declares join points refines its body.**

For an input whose body passes `joinsBodyCheck` with the facts of `JoinsReady`, the Clight
function `input.function` of the assembled program `input.program` refines the body `input.code`
with parameters `input.parameters` under the contract of `casesLine` (`Refines`), as in
`Closing.Input.refines`: the root runtime invariant at the function entry is anchored at the
parameters and the body (`AllocationRootRuntimeInvariant.ofFunctionEntryAt`), the jumps have
their structural setup from the certificate (`JumpStructuralEnvironment.ofCertified`), and
the body certificate is `LocatedRoot.body_of_framedLocatedRecursiveOnAt` at the framed simulation
`JoinBodyReady.framedOn_of_check`, with no reserved block.
-/
theorem JoinsReady.refines {input : Input} (ready : input.JoinsReady) :
    Refines input.program input.function input.parameters input.code
      (Fragment.Contract .casesLine) := by
  intro runtime primitives contract projectionIds arguments typed initialMemory continuation
    sourceResult sourceExecution
  obtain ⟨info, functionInfo, active, unpacked⟩ := ready.function
  obtain ⟨parameters, parameterState, parametersLowering, parametersReady, identifiersAgree,
    body, bodyEmission, statements, finalState, bodyLowering⟩ := ready.entry
  have bodyReady :=
    JoinBodyReady.check_sound (primitives := primitives)
      (leaf := fun _ => False) (letStep := fun _ => False)
      (fun _ rejected => absurd rejected Bool.false_ne_true)
      (fun _ rejected => absurd rejected Bool.false_ne_true) [] _
      ready.joinBody
  obtain ⟨unpack, codeStatement, unpack_eq, code_eq, definitionBody⟩ :=
    emitFunctionDefinition_body functionInfo active ready.value input.definition_eq
  have unpack_nil : unpack = [] := Except.ok.inj (unpacked.symm.trans unpack_eq) |>.symm
  have codeStatement_eq : codeStatement = body :=
    Except.ok.inj (code_eq.symm.trans bodyEmission)
  have length_eq : input.function.parameters.length = (arguments.map scalarValue).length := by
    rw [List.length_map, ← forall₂_length parametersReady, ← List.length_map (f := (·.type)),
      ← typed, List.length_map]
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty input.program runtime input.function
      (arguments.map scalarValue) initialMemory ready.namesNodup
      (byValueType_of_parametersReady parametersReady) length_eq
  have injective : entryLocals.BlocksInjective :=
    Laws.functionEntryLocalBlocksInjective input.program runtime entry
  have stored :
      List.Forall₂
        (fun target value =>
          ∃ block, entryLocals target.1 = some (block, target.2) ∧
            Memory.dereference target.2 entryMemory block Offset.zero .full value)
        input.function.parameters (arguments.map scalarValue) := by
    cases entry with
    | intro allocatedMemory namesNodup allocation binding temporaries =>
        rw [List.map_append] at namesNodup
        exact BindParameters.readback injective binding (List.nodup_append.mp namesNodup).1
          (canonical_of_parametersReady parametersReady typed)
  have entries := argumentEntries parametersReady typed stored
  obtain ⟨origins⟩ := entryOrigins (loweringState := parameterState) parametersReady
  let placement :
      EmittedFunctionStartPlacement input.directContext input.code LP64ClightContext.context
        input.lowered continuation := {
    definition := input.definition
    stringTable := input.stringTable
    parameters := parameters
    parameterState := parameterState
    bodyInitialLoweringState := parameterState
    bodyFinalLoweringState := finalState
    surfaceOuterBefore := []
    body := body
    entryName := "_start"
    entryLabel := LP64ClightContext.sourceIdentifier "_start"
    clightOuterBefore := []
    bodyStatements := statements
    bodyEmission := bodyEmission
    definitionBody := by rw [definitionBody, unpack_nil, codeStatement_eq]
    parametersLowering := parametersLowering
    entryIdentifier := rfl
    outerBeforeLowering := by
      rw [ToClight.lowerStatements]
      rfl
    bodyLowering := bodyLowering
    functionLowering := input.lowered_eq
    outerLabelsAbsent := by
      intro statement member
      simp at member }
  have rootInvariant :
      AllocationRootRuntimeInvariant input.program runtime projectionIds
        input.directContext input.function parameterState entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
        (entryState input.parameters arguments) input.code
        (some ⟨input.parameters, input.code⟩) :=
    AllocationRootRuntimeInvariant.ofFunctionEntryAt ⟨input.parameters, input.code⟩
      (GeneratedFunctionStateRelation.ofEmptyHeap (entryState_heap _ _)
        (entryState_next _ _) (Memory.functionEntry_localAllocationInvariant _ _ entry))
      (bodyGlobals (joinTagRoot input.code))
      (Readiness.ContextCoversGlobals.ofConstructorTags _ _)
      (codeReady_of_joinLexicalCheck_parameters bodyReady (fun _ => False.elim) ready.lexical)
      origins (entryReads entries)
      { loweringIdentifiers := identifiersAgree
        localNamesInjective := localNamesInjective_forDeclaration ready.localNamesNodup
        localBlocksInjective := injective
        functionAllocation :=
          ⟨allocator input.program runtime, arguments.map scalarValue, initialMemory,
            entryTemps, entryMemory, entry⟩ }
  have rootEnvironment :
      RootEnvironment input.program runtime projectionIds input.directContext
        input.lowered continuation entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) JoinEnv.empty
        (entryState input.parameters arguments) input.code placement
        (fun memory => memory = entryMemory) (some ⟨input.parameters, input.code⟩) := {
    entryInvariant := fun _ atEntry => by
      subst atEntry
      exact rootInvariant }
  have functionSection := input.valid.translationUnit.envelope.functionSection
  have member := input.declaration_mem
  obtain ⟨root⟩ :=
    rootEnvironment.toLocatedSection
        (outerMemory := entryMemory) rfl functionSection member
        rfl functionInfo active ready.value input.definition_eq
        (selfCallsReady_of_joinBodyReady bodyReady fun _ => False.elim)
        (partialApplicationsReady_of_joinBodyReady bodyReady fun _ => False.elim).1
        (PartialApplicationLocalReadiness.Environment.empty
        (partialApplicationsReady_of_joinBodyReady bodyReady fun _ => False.elim).2)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program runtime)
        (clightContext := LP64ClightContext.context) input.directContext input.function := {
    code := input.code
    lowered := input.lowered
    continuation := continuation
    placement := placement
    function_eq := rfl
    baseContext := input.resolved.context input.runtime
    declaration := input.declaration
    info := info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := functionInfo
    active := active
    value_eq := ready.value
    emission := input.definition_eq }
  let sectionMember :
      EmittedFunctionSectionMember input.resolved input.runtime input.declaration placement :=
    ⟨input.declaration_mem, info, rfl, functionInfo, active, ready.value, input.definition_eq⟩
  have structural :
      JumpStructuralEnvironment input.program runtime projectionIds input.directContext
        input.lowered continuation (some ⟨input.parameters, input.code⟩) :=
    JumpStructuralEnvironment.ofCertified (root := ⟨input.parameters, input.code⟩)
      functionSection sectionMember (fun boxed => Nat.not_lt.mpr ready.unboxed boxed.1) rfl
      ready.nonvoid
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility input.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl
  obtain ⟨⟨box⟩, ⟨literalHeader⟩⟩ := input.headerCertificates
  obtain ⟨certificate⟩ :=
    root.body_of_framedLocatedRecursiveOnAt (reserved := fun _ => False)
      (rootMemory := entryMemory) (rootAllocation := BlockAllocation.entry entryMemory.nextBlock)
      (JoinBodyReady.framedOn_of_check (certified := input.programCertificate)
        (functionDeclaration := input.declaration) ⟨rfl, rfl, functionNames⟩ box literalHeader
        structural
        compatibility ⟨rfl⟩ contract (leaf := fun _ => False) (letStep := fun _ => False)
        (fun _ rejected => absurd rejected Bool.false_ne_true)
        (fun _ rejected => absurd rejected Bool.false_ne_true)
        (fun _ impossible => impossible.elim) (fun _ impossible => impossible.elim)
        ready.joinBody _ _ _ _)
      (fun _ impossible => impossible.elim) (fun _ _ impossible => impossible) (Nat.le_refl _)
      (fun _ impossible => impossible) (entryState_typed entries) trivial
      (BlockAllocation.Extends.refl _) (Memory.State.PreservesReservedBlocks.refl _ _)
      sourceExecution
  obtain ⟨traces, steps⟩ := certificate.internalExecution rfl entry
  exact ⟨entryLocals, _, traces, _, steps, certificate.resultRelated.1⟩

end Input

end Closing

end CertiLean.EndToEnd
