/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Shape

import all Lean.Compiler.LCNF.Basic

/-!
# Shape soundness of bodies with join points

`codeShapeOk` (`Simulation/Concrete/Heap/Shape.lean`) rejects join points (`jp`) and jumps
(`jmp`). This module extends it to them: `joinShapeOk` checks a body under a list of the join
points in scope, each with the shape witness at its declaration, and a jump against the witness of
its target. `HeapInvariant.execJoins` is the soundness theorem: every run of a checked body from a
state with the invariant, under a join environment whose join points are checked
(`FramesShaped`) with witnesses implied by the current one (`ShapesBelow`), keeps the shapes of the
heap and returns a value of the result shape. `closedCall_callsShapedJoins` closes the call knot
over a module whose bodies pass `joinShapeOk` (`ModuleJoinsShaped`). `shapedCalls P signature calls`
is the relation of the calls of `calls` on arguments with the parameter shapes of the callee, and
`HeapInvariant.execJoins_withShapedCalls` adds to `HeapInvariant.execJoins` that the same run is a
run under `shapedCalls`. Every result holds for every module, body and shape witness.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-! ## The checker -/

/-- `jumpShapeOk shapes fvarId arguments frames`: the first join point of `frames` bound to
`fvarId` takes arguments that fit the shapes its witness claims for its parameters. -/
def jumpShapeOk (shapes : ShapeContext) (fvarId : FVarId) (arguments : List (Arg .impure)) :
    List (FunDecl .impure × ShapeContext) → Bool
  | [] => false
  | frame :: frames =>
      if frame.1.fvarId == fvarId then argumentsFit shapes frame.2 frame.1.params.toList arguments
      else jumpShapeOk shapes fvarId arguments frames

mutual
/-- The checker of a body with join points under the witness `shapes`, with result shape `result`
and the join points `frames` in scope, each with the witness at its declaration. As `codeShapeOk`,
and: a join point `jp` is fresh in `frames`, its body is checked under `frames` and the current
witness, and the rest under the join point added with the current witness; a jump `jmp` passes
`jumpShapeOk`; under join points, the code of a constructor alternative is checked only when the
narrowed claim for the discriminant implies the claim before narrowing (so the witness of every
join point in scope stays implied). -/
def joinShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (frames : List (FunDecl .impure × ShapeContext)) (shapes : ShapeContext)
    (result : Option ObjectShape) : Code .impure → Bool
  | .let declaration next =>
      letShapeOk P signature shapes declaration.fvarId declaration.value &&
        joinShapeOk P signature frames shapes result next
  | .jp ⟨fvarId, binderName, params, type, value⟩ next =>
      frames.all (fun frame => frame.1.fvarId != fvarId) &&
        joinShapeOk P signature frames shapes result value &&
        joinShapeOk P signature ((⟨fvarId, binderName, params, type, value⟩, shapes) :: frames)
          shapes result next
  | .jmp fvarId arguments => jumpShapeOk shapes fvarId arguments.toList frames
  | .cases ⟨_, _, discriminant, alternatives⟩ =>
      joinAltsShapeOk P signature frames shapes discriminant result alternatives
  | .return localId => ShapeImplies (shapes localId) result
  | .unreach .. => true
  | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .inc _ _ _ _ next _ => joinShapeOk P signature frames shapes result next
  | .oset .. | .fun .. | .setTag .. | .dec .. | .del .. => false
  termination_by structural code => code

/-- Every alternative of a `cases` on `discriminant` is checked by `joinShapeOk`. -/
def joinAltsShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (frames : List (FunDecl .impure × ShapeContext)) (shapes : ShapeContext)
    (discriminant : FVarId) (result : Option ObjectShape) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => joinAltListShapeOk P signature frames shapes discriminant result alternatives
  termination_by structural alternatives => alternatives

/-- Every alternative of the list of a `cases` on `discriminant` is checked by `joinShapeOk`. -/
def joinAltListShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (frames : List (FunDecl .impure × ShapeContext)) (shapes : ShapeContext)
    (discriminant : FVarId) (result : Option ObjectShape) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      joinAltShapeOk P signature frames shapes discriminant result alternative &&
        joinAltListShapeOk P signature frames shapes discriminant result alternatives
  termination_by structural alternatives => alternatives

/-- The code of an alternative of a `cases` on `discriminant` is checked by `joinShapeOk`, a
constructor alternative `ctorAlt info` under `narrowAt shapes discriminant info.cidx`, which,
under join points, must imply the claim for the discriminant before narrowing. -/
def joinAltShapeOk (P : List (Decl .impure)) (signature : ShapeSignature)
    (frames : List (FunDecl .impure × ShapeContext)) (shapes : ShapeContext)
    (discriminant : FVarId) (result : Option ObjectShape) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ =>
      (frames.isEmpty ||
          ShapeImplies (narrowAt shapes discriminant info.cidx discriminant)
            (shapes discriminant)) &&
        joinShapeOk P signature frames (narrowAt shapes discriminant info.cidx) result code
  | .default code => joinShapeOk P signature frames shapes result code
  termination_by structural alternative => alternative
end

/-- The checker of a module: the body of every declaration passes `joinShapeOk` with no join
point in scope, under the witness and the result shape of its name. -/
def checkModuleJoins (P : List (Decl .impure)) (signature : ShapeSignature) : Bool :=
  P.all fun d => match d.value with
    | .code body =>
        joinShapeOk P signature [] (signature.locals d.name) (signature.result d.name) body
    | .extern _ => true

/-- The bodies of the module `P` pass `joinShapeOk` under `signature`. -/
def ModuleJoinsShaped (P : List (Decl .impure)) (signature : ShapeSignature) : Prop :=
  ∀ d ∈ P, ∀ body, d.value = .code body →
    joinShapeOk P signature [] (signature.locals d.name) (signature.result d.name) body = true

/-- If `checkModuleJoins P signature` succeeds, `ModuleJoinsShaped P signature` holds. -/
theorem checkModuleJoins_sound {P : List (Decl .impure)} {signature : ShapeSignature}
    (checked : checkModuleJoins P signature = true) : ModuleJoinsShaped P signature := by
  intro d member body value
  have := List.all_eq_true.mp checked d member
  simp only [value] at this
  exact this

mutual
/-- `codeShapeOk` is `joinShapeOk` with no join point in scope on the bodies it accepts. -/
theorem joinShapeOk_of_codeShapeOk {P : List (Decl .impure)} {signature : ShapeSignature}
    {result : Option ObjectShape} :
    ∀ {shapes : ShapeContext} (code : Code .impure),
      codeShapeOk P signature shapes result code = true →
        joinShapeOk P signature [] shapes result code = true
  | _, .let _ next, checked => by
      simp only [codeShapeOk, joinShapeOk, Bool.and_eq_true] at checked ⊢
      exact ⟨checked.1, joinShapeOk_of_codeShapeOk next checked.2⟩
  | _, .cases ⟨_, _, _, alternatives⟩, checked => by
      simp only [codeShapeOk, joinShapeOk] at checked ⊢
      exact joinAltsShapeOk_of_altsShapeOk alternatives checked
  | _, .return _, checked => by simpa only [codeShapeOk, joinShapeOk] using checked
  | _, .unreach _, _ => by simp only [joinShapeOk]
  | _, .uset _ _ _ next _, checked | _, .sset _ _ _ _ _ next _, checked
  | _, .inc _ _ _ _ next _, checked => by
      simp only [codeShapeOk, joinShapeOk] at checked ⊢
      exact joinShapeOk_of_codeShapeOk next checked
  | _, .oset .., checked | _, .jp .., checked | _, .jmp .., checked | _, .fun .., checked
  | _, .setTag .., checked | _, .dec .., checked | _, .del .., checked => by
      simp [codeShapeOk] at checked
  termination_by structural _ code => code

/-- `altsShapeOk` gives `joinAltsShapeOk` with no join point in scope. -/
theorem joinAltsShapeOk_of_altsShapeOk {P : List (Decl .impure)} {signature : ShapeSignature}
    {result : Option ObjectShape} :
    ∀ {shapes : ShapeContext} {discriminant : FVarId} (alternatives : Array (Alt .impure)),
      altsShapeOk P signature shapes discriminant result alternatives = true →
        joinAltsShapeOk P signature [] shapes discriminant result alternatives = true
  | _, _, ⟨alternatives⟩, checked => by
      simp only [altsShapeOk, joinAltsShapeOk] at checked ⊢
      exact joinAltListShapeOk_of_altListShapeOk alternatives checked
  termination_by structural _ _ alternatives => alternatives

/-- `altListShapeOk` gives `joinAltListShapeOk` with no join point in scope. -/
theorem joinAltListShapeOk_of_altListShapeOk {P : List (Decl .impure)}
    {signature : ShapeSignature} {result : Option ObjectShape} :
    ∀ {shapes : ShapeContext} {discriminant : FVarId} (alternatives : List (Alt .impure)),
      altListShapeOk P signature shapes discriminant result alternatives = true →
        joinAltListShapeOk P signature [] shapes discriminant result alternatives = true
  | _, _, [], _ => by simp only [joinAltListShapeOk]
  | _, _, alternative :: alternatives, checked => by
      simp only [altListShapeOk, joinAltListShapeOk, Bool.and_eq_true] at checked ⊢
      exact ⟨joinAltShapeOk_of_altShapeOk alternative checked.1,
        joinAltListShapeOk_of_altListShapeOk alternatives checked.2⟩
  termination_by structural _ _ alternatives => alternatives

/-- `altShapeOk` gives `joinAltShapeOk` with no join point in scope. -/
theorem joinAltShapeOk_of_altShapeOk {P : List (Decl .impure)} {signature : ShapeSignature}
    {result : Option ObjectShape} :
    ∀ {shapes : ShapeContext} {discriminant : FVarId} (alternative : Alt .impure),
      altShapeOk P signature shapes discriminant result alternative = true →
        joinAltShapeOk P signature [] shapes discriminant result alternative = true
  | _, _, .alt .., checked => by simp [altShapeOk] at checked
  | _, _, .ctorAlt _ code _, checked => by
      simp only [altShapeOk, joinAltShapeOk, List.isEmpty_nil, Bool.true_or, Bool.true_and]
        at checked ⊢
      exact joinShapeOk_of_codeShapeOk code checked
  | _, _, .default code, checked => by
      simp only [altShapeOk, joinAltShapeOk] at checked ⊢
      exact joinShapeOk_of_codeShapeOk code checked
  termination_by structural _ _ alternative => alternative
end

/-- Every module whose bodies pass `codeShapeOk` passes `joinShapeOk`. -/
theorem ModuleShaped.joins {P : List (Decl .impure)} {signature : ShapeSignature}
    (module : ModuleShaped P signature) : ModuleJoinsShaped P signature :=
  fun d member body value => joinShapeOk_of_codeShapeOk body (module d member body value)

/-! ## The invariants of the join points in scope -/

/-- `ShapesBelow shapes context`: every value with the claim of `shapes` for a local has the claim
of `context` for it, in every heap. -/
def ShapesBelow (shapes context : ShapeContext) : Prop :=
  ∀ localId heap value, Shaped heap (shapes localId) value → Shaped heap (context localId) value

/-- `ShapesBelow` is reflexive. -/
theorem ShapesBelow.refl (shapes : ShapeContext) : ShapesBelow shapes shapes :=
  fun _ _ _ shaped => shaped

/-- `ShapesBelow` is transitive. -/
theorem ShapesBelow.trans {first second third : ShapeContext} (below : ShapesBelow first second)
    (below' : ShapesBelow second third) : ShapesBelow first third :=
  fun localId heap value shaped => below' localId heap value (below localId heap value shaped)

/-- `narrowAt` changes only the claim for the discriminant. -/
theorem narrowAt_of_ne {shapes : ShapeContext} {discriminant localId : FVarId} {tag : Nat}
    (other : localId ≠ discriminant) : narrowAt shapes discriminant tag localId = shapes localId := by
  unfold narrowAt
  split
  · next same _ => exact absurd (LawfulBEq.eq_of_beq same) other
  · rfl

/-- If the narrowed claim for the discriminant implies the claim before narrowing, the narrowed
witness is below the witness. -/
theorem ShapesBelow.narrowAt {shapes : ShapeContext} {discriminant : FVarId} {tag : Nat}
    (implies : ShapeImplies (narrowAt shapes discriminant tag discriminant)
      (shapes discriminant) = true) :
    ShapesBelow (narrowAt shapes discriminant tag) shapes := by
  intro localId heap value shaped
  by_cases same : localId = discriminant
  · subst same
    exact Shaped.implies implies shaped
  · rw [narrowAt_of_ne same] at shaped
    exact shaped

/-- `FramesShaped P signature result env frames`: every join point of `frames` is bound in `env`
to itself, its body passes `joinShapeOk` under the join points after it and its witness, and its
witness is below the witness of every join point after it. -/
def FramesShaped (P : List (Decl .impure)) (signature : ShapeSignature)
    (result : Option ObjectShape) (env : JoinEnv) :
    List (FunDecl .impure × ShapeContext) → Prop
  | [] => True
  | frame :: frames =>
      env frame.1.fvarId = some frame.1 ∧
        joinShapeOk P signature frames frame.2 result frame.1.value = true ∧
        (∀ other ∈ frames, ShapesBelow frame.2 other.2) ∧ FramesShaped P signature result env frames

/-- Binding a join point whose variable is fresh in `frames` keeps `FramesShaped` of `frames`. -/
theorem FramesShaped.insert {P : List (Decl .impure)} {signature : ShapeSignature}
    {result : Option ObjectShape} {env : JoinEnv} {decl : FunDecl .impure} :
    ∀ {frames : List (FunDecl .impure × ShapeContext)},
      frames.all (fun frame => frame.1.fvarId != decl.fvarId) = true →
      FramesShaped P signature result env frames →
      FramesShaped P signature result (env.insert decl) frames
  | [], _, _ => trivial
  | frame :: frames, fresh, joined => by
      simp only [List.all_cons, Bool.and_eq_true] at fresh
      simp only [FramesShaped] at joined ⊢
      obtain ⟨found, body, below, rest⟩ := joined
      refine ⟨?_, body, below, FramesShaped.insert fresh.2 rest⟩
      have other : (frame.1.fvarId == decl.fvarId) = false := by
        simpa only [bne, Bool.not_eq_true'] using fresh.1
      simp only [JoinEnv.insert, other, Bool.false_eq_true, ↓reduceIte]
      exact found

/-- If `jumpShapeOk` accepts a jump to `fvarId` under `frames` with `FramesShaped`, the target is
bound in `env` to a join point of `frames` whose witness is implied by `shapes` and claims for its
parameters shapes the arguments fit, whose body passes `joinShapeOk` under the join points after it,
which satisfy `FramesShaped` and have witnesses implied by its witness. -/
theorem jumpShapeOk_sound {P : List (Decl .impure)} {signature : ShapeSignature}
    {result : Option ObjectShape} {env : JoinEnv} {shapes : ShapeContext} {fvarId : FVarId}
    {arguments : List (Arg .impure)} :
    ∀ {frames : List (FunDecl .impure × ShapeContext)},
      jumpShapeOk shapes fvarId arguments frames = true →
      FramesShaped P signature result env frames →
      (∀ frame ∈ frames, ShapesBelow shapes frame.2) →
      ∃ (frame : FunDecl .impure × ShapeContext) (rest : List (FunDecl .impure × ShapeContext)),
        env fvarId = some frame.1 ∧
        argumentsFit shapes frame.2 frame.1.params.toList arguments = true ∧
        joinShapeOk P signature rest frame.2 result frame.1.value = true ∧
        FramesShaped P signature result env rest ∧ (∀ other ∈ rest, ShapesBelow frame.2 other.2) ∧
        ShapesBelow shapes frame.2
  | [], checked, _, _ => by simp [jumpShapeOk] at checked
  | frame :: frames, checked, joined, below => by
      simp only [FramesShaped] at joined
      obtain ⟨found, body, frameBelow, rest⟩ := joined
      simp only [jumpShapeOk] at checked
      split at checked
      · next same =>
          refine ⟨frame, frames, ?_, checked, body, rest, frameBelow,
            below frame (List.mem_cons.mpr (Or.inl rfl))⟩
          rw [← LawfulBEq.eq_of_beq same]
          exact found
      · exact jumpShapeOk_sound checked rest
          (fun other member => below other (List.mem_cons_of_mem _ member))

/-- If `joinAltListShapeOk` accepts a list of alternatives of a `cases` on `discriminant`, the code
of each passes `joinShapeOk` under its witness (`altShapes`), and, when join points are in scope,
that witness is below `shapes`. -/
theorem joinAltListShapeOk_mem {P : List (Decl .impure)} {signature : ShapeSignature}
    {frames : List (FunDecl .impure × ShapeContext)} {shapes : ShapeContext}
    {discriminant : FVarId} {result : Option ObjectShape} :
    ∀ {alternatives : List (Alt .impure)},
      joinAltListShapeOk P signature frames shapes discriminant result alternatives = true →
        ∀ alternative ∈ alternatives,
          joinShapeOk P signature frames (altShapes shapes discriminant alternative) result
              alternative.getCode = true ∧
            (frames = [] ∨ ShapesBelow (altShapes shapes discriminant alternative) shapes)
  | [], _, _, member => nomatch member
  | head :: tail, checked, alternative, member => by
      simp only [joinAltListShapeOk, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · cases alternative with
        | alt _ _ _ impure => cases impure
        | ctorAlt info code _ =>
            simp only [joinAltShapeOk, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff]
              at checked
            obtain ⟨⟨narrow, body⟩, _⟩ := checked
            refine ⟨by simpa only [altShapes, Alt.getCode] using body, ?_⟩
            rcases narrow with empty | narrow
            · exact Or.inl empty
            · exact Or.inr (ShapesBelow.narrowAt narrow)
        | default code =>
            exact ⟨by simpa only [joinAltShapeOk, altShapes, Alt.getCode] using checked.1,
              Or.inr (ShapesBelow.refl _)⟩
      · exact joinAltListShapeOk_mem checked.2 alternative member

/-- If `joinShapeOk` accepts a `cases`, the code of each alternative passes `joinShapeOk` under its
witness, which, when join points are in scope, is below `shapes`. -/
theorem joinShapeOk_cases {P : List (Decl .impure)} {signature : ShapeSignature}
    {frames : List (FunDecl .impure × ShapeContext)} {shapes : ShapeContext}
    {result : Option ObjectShape} {casesValue : Cases .impure}
    (checked : joinShapeOk P signature frames shapes result (.cases casesValue) = true) :
    ∀ alternative ∈ casesValue.alts.toList,
      joinShapeOk P signature frames (altShapes shapes casesValue.discr alternative) result
          alternative.getCode = true ∧
        (frames = [] ∨ ShapesBelow (altShapes shapes casesValue.discr alternative) shapes) := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := casesValue
  simp only [joinShapeOk, joinAltsShapeOk] at checked
  exact joinAltListShapeOk_mem checked

/-- If `joinShapeOk` accepts a join point `jp decl next`, its variable is fresh in `frames`, its
body passes under `frames` and `next` passes under it added with the current witness. -/
theorem joinShapeOk_jp {P : List (Decl .impure)} {signature : ShapeSignature}
    {frames : List (FunDecl .impure × ShapeContext)} {shapes : ShapeContext}
    {result : Option ObjectShape} {decl : FunDecl .impure} {next : Code .impure}
    (checked : joinShapeOk P signature frames shapes result (.jp decl next) = true) :
    frames.all (fun frame => frame.1.fvarId != decl.fvarId) = true ∧
      joinShapeOk P signature frames shapes result decl.value = true ∧
      joinShapeOk P signature ((decl, shapes) :: frames) shapes result next = true := by
  obtain ⟨fvarId, binderName, params, type, value⟩ := decl
  simp only [joinShapeOk, Bool.and_eq_true] at checked
  exact ⟨checked.1.1, checked.1.2, checked.2⟩

/-! ## Soundness -/

/-- `shapedCalls P signature calls`: the calls of `calls` whose arguments have the parameter
shapes of every declaration of `P` with the called name (`ArgumentsShaped`), from a state whose
objects lie below `next`. -/
def shapedCalls (P : List (Decl .impure)) (signature : ShapeSignature)
    (calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop :=
  fun name arguments state state' result =>
    calls name arguments state state' result ∧
      ArgumentsShaped P signature name state.heap arguments ∧ state.HeapBelowNext

/-- A `let` value accepted by `letShapeOk`, evaluated from a state with the invariant, evaluates
the same way under `shapedCalls P signature` of the call relation: its call, if any, is on
arguments that fit the parameter shapes of the callee. -/
theorem evalLet_shapedCalls {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {state state' : (CertiLean.Runtime.model primitives).State} {type : Expr}
    {destination : FVarId} {letValue : LetValue .impure}
    {value : (CertiLean.Runtime.model primitives).Value}
    (ready : letShapeOk P signature shapes destination letValue = true)
    (invariant : HeapInvariant shapes state)
    (evaluation : EvalLet (CertiLean.Runtime.model primitives) state type letValue state' value) :
    EvalLet
      (Source.withCall (CertiLean.Runtime.model primitives)
        (shapedCalls P signature primitives.call))
      state type letValue state' value := by
  cases evaluation with
  | literal step => exact .literal step
  | erased => exact .erased
  | closureApply first second third =>
      exact .closureApply first (Source.evalArgs_withCall second) third
  | constructor arguments allocation =>
      exact .constructor (Source.evalArgs_withCall arguments) allocation
  | objectProjection first second => exact .objectProjection first second
  | usizeProjection first second => exact .usizeProjection first second
  | scalarProjection first second => exact .scalarProjection first second
  | fullApply evaluated called =>
      simp only [letShapeOk, Bool.and_eq_true] at ready
      exact .fullApply (Source.evalArgs_withCall evaluated)
        ⟨called, callArgumentsFit_sound invariant ready.1 evaluated, invariant.heapBelowNext⟩
  | partialApply first second =>
      exact .partialApply (Source.evalArgs_withCall first) second
  | reset first second => exact .reset first second
  | reuse first second third =>
      exact .reuse first (Source.evalArgs_withCall second) third
  | box first second => exact .box first second
  | unbox first second => exact .unbox first second
  | isShared first second => exact .isShared first second

/-- **A checked body with join points keeps the invariant and calls on shaped arguments.** Every
run of a body accepted by `joinShapeOk` under the join points `frames`, from a state with the
invariant under `shapes`, under a join environment `env` where the join points of `frames` are
checked (`FramesShaped`) with witnesses implied by `shapes` (`ShapesBelow`), with the concrete
literal and boxing relations and shaped calls, keeps the shapes of the heap and returns a value of
the result shape (`ReturnShaped`), and it is a run under `shapedCalls P signature primitives.call`
with the same result. `HeapInvariant.execJoins` and `HeapInvariant.execJoins_shapedCalls` are its
two halves. -/
theorem HeapInvariant.execJoins_withShapedCalls {P : List (Decl .impure)}
    {signature : ShapeSignature} {primitives : CertiLean.Runtime.Primitives}
    {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {env : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) env state code outcome) :
    ∀ {frames : List (FunDecl .impure × ShapeContext)} {shapes : ShapeContext},
      joinShapeOk P signature frames shapes result code = true →
      FramesShaped P signature result env frames →
      (∀ frame ∈ frames, ShapesBelow shapes frame.2) →
      HeapInvariant shapes state →
      ReturnShaped result state outcome ∧
        Exec
          (Source.withCall (CertiLean.Runtime.model primitives)
            (shapedCalls P signature primitives.call))
          env state code
          (Source.ExecResult.withCall (CertiLean.Runtime.model primitives)
            (shapedCalls P signature primitives.call) outcome) := by
  induction execution with
  | letStep evaluation _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk, Bool.and_eq_true] at ready
      obtain ⟨step, shaped⟩ := letStep_shaped literal boxing calls ready.1 invariant evaluation
      have rest := next ready.2 joined below ((invariant.step step).write shaped)
      exact ⟨ReturnShaped.prepend step.kept rest.1,
        .letStep (evalLet_shapedCalls ready.1 invariant evaluation) rest.2⟩
  | joinPoint _ next =>
      intro _ shapes ready joined below invariant
      obtain ⟨fresh, body, rest⟩ := joinShapeOk_jp ready
      have inner :=
        next rest ⟨by simp [JoinEnv.insert], body, below, FramesShaped.insert fresh joined⟩
          (fun frame member => by
            rcases List.mem_cons.mp member with rfl | member
            · exact ShapesBelow.refl _
            · exact below frame member)
          invariant
      exact ⟨inner.1, .joinPoint inner.2⟩
  | jump found evaluation bound _ body =>
      intro _ _ ready joined below invariant
      obtain ⟨frame, rest, frameFound, fit, checked, restJoined, restBelow, frameBelow⟩ :=
        jumpShapeOk_sound ready joined below
      obtain rfl := Option.some.inj (found.symm.trans frameFound)
      obtain ⟨heapEq, nextEq, locals⟩ :=
        bindParams_shaped bound (argumentsFit_sound invariant fit evaluation)
          (fun localId _ read => frameBelow localId _ _ (invariant.localsShaped read))
      have inner :=
        body checked restJoined restBelow ⟨fun address object lookup => by
          rw [heapEq] at lookup
          rw [nextEq]
          exact invariant.heapBelowNext address object lookup, locals⟩
      exact ⟨ReturnShaped.prepend (by rw [heapEq]; exact ShapesKept.refl _) inner.1,
        .jump found (Source.evalArgs_withCall evaluation)
          ((Source.bindParams_withCall _ _ _ _).trans bound) inner.2⟩
  | cases discriminant tag selection _ body =>
      intro _ _ ready joined below invariant
      obtain ⟨alternative, member, rfl, selected⟩ :=
        invariant.selected discriminant (Runtime.Value.caseTag?_of_readTag? tag) selection
      obtain ⟨checked, narrowed⟩ := joinShapeOk_cases ready alternative member
      rcases narrowed with rfl | narrowed
      · exact (body checked joined (fun _ member => nomatch member) selected).imp id
          fun run => .cases discriminant tag selection run
      · exact (body checked joined (fun frame member => narrowed.trans (below frame member))
          selected).imp id fun run => .cases discriminant tag selection run
  | «return» read =>
      intro _ _ ready _ _ invariant
      simp only [joinShapeOk] at ready
      exact ⟨⟨ShapesKept.refl _, invariant.heapBelowNext,
        Shaped.implies ready (invariant.localsShaped read)⟩, .return read⟩
  | unreachable => intro _ _ _ _ _ _; exact ⟨trivial, .unreachable⟩
  | objectSet => intro _ _ ready; simp [joinShapeOk] at ready
  | usizeSet first second set _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk] at ready
      have step := ShapeStep.usizeSet set
      have rest := next ready joined below (invariant.step step)
      exact ⟨ReturnShaped.prepend step.kept rest.1, .usizeSet first second set rest.2⟩
  | scalarSet first second set _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk] at ready
      have step := ShapeStep.scalarSet set
      have rest := next ready joined below (invariant.step step)
      exact ⟨ReturnShaped.prepend step.kept rest.1, .scalarSet first second set rest.2⟩
  | setTag => intro _ _ ready; simp [joinShapeOk] at ready
  | increment first increment _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk] at ready
      have step := ShapeStep.increment increment
      have rest := next ready joined below (invariant.step step)
      exact ⟨ReturnShaped.prepend step.kept rest.1, .increment first increment rest.2⟩
  | decrement => intro _ _ ready; simp [joinShapeOk] at ready
  | delete => intro _ _ ready; simp [joinShapeOk] at ready

/-- **A checked body with join points keeps the invariant.** Every run of a body accepted by
`joinShapeOk` under the join points `frames`, from a state with the invariant under `shapes`, under
a join environment `env` where the join points of `frames` are checked (`FramesShaped`) with
witnesses implied by `shapes` (`ShapesBelow`), with the concrete literal and boxing relations and
shaped calls, keeps the shapes of the heap and, when it returns, ends with its objects below `next`
and returns a value of the result shape. -/
theorem HeapInvariant.execJoins {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives} {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {env : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) env state code outcome) :
    ∀ {frames : List (FunDecl .impure × ShapeContext)} {shapes : ShapeContext},
      joinShapeOk P signature frames shapes result code = true →
      FramesShaped P signature result env frames →
      (∀ frame ∈ frames, ShapesBelow shapes frame.2) →
      HeapInvariant shapes state → ReturnShaped result state outcome :=
  fun ready joined below invariant =>
    (HeapInvariant.execJoins_withShapedCalls literal boxing calls execution ready joined below
      invariant).1

/-- **The call knot for bodies with join points.** If the literal and boxing primitives are the
concrete relations, the primitive calls `prim` are shaped and every body of `P` passes
`joinShapeOk` (`ModuleJoinsShaped`), every closed call of `P` over `prim` is shaped: from a state
whose objects lie below `next`, on arguments with the parameter shapes of the callee, it is a
`ShapeStep` and returns a value of the callee's result shape. -/
theorem closedCall_callsShapedJoins {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives}
    {prim : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature prim)
    (module : ModuleJoinsShaped P signature) :
    CallsShaped P signature
      (CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P prim
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave) := by
  intro name arguments state state' result call
  refine CertiLean.Source.closedCall_induction (rt := CertiLean.Runtime.model primitives)
    (P := P) (prim := prim) (enter := CertiLean.Source.Model.enter)
    (leave := CertiLean.Source.Model.leave)
    (T := fun (name : Name) (arguments : List CertiLean.Runtime.Value)
      (state state' : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) =>
      ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
        ShapeStep state state' ∧ Shaped state'.heap (signature.result name) result)
    (fun name arguments state state' result primitive =>
      primitiveCalls name arguments state state' result primitive) ?_ call
  intro R _ refined d member body value arguments state entryState result bodyState bound
    execution shaped below
  have run : ReturnShaped (primitives := { primitives with call := R })
      (signature.result d.name) entryState (.returned result bodyState) :=
    HeapInvariant.execJoins (primitives := { primitives with call := R }) literal
      ⟨boxing.box, boxing.unbox⟩ refined execution (module d member body value) trivial
      (fun _ member => nomatch member)
      (HeapInvariant.bindParams_enter (shaped d member rfl) below bound)
  exact ⟨ShapeStep.leave bound run, run.2.2⟩

end CertiLean.Simulation.Concrete.Heap
