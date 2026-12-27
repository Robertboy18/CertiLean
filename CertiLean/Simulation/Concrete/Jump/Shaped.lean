/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Jump.Check
public import CertiLean.Simulation.Concrete.Jump.Framed

/-!
# Join points, `let`s and object `cases` on the states of the heap-shape invariant

The facts that `JoinBodyReady` (`Jump/Ready.lean`) takes about its invariant, for the heap-shape
invariant `HeapInvariant shapes` (`Heap/Shape.lean`), for every shape context, program and
primitive set:

* `ParametersShaped.unclaimed`: every argument list has the parameter shapes of a context that
  claims no shape for the parameters, in every heap.
* `heapInvariant_jumpPreserves`: binding the parameters of a join, none of which `shapes`
  claims a shape for, keeps the invariant (`JumpPreserves`).
* `letShapedWith P signature shapes calls`: `letShapeOk`, and at `calls = false` no full
  application. `evalLet_noCall`: a `let` that is no full application evaluates the same way under
  every call relation.
* `heapInvariant_letPreserves`: a `let` that `letShapedWith` accepts keeps the invariant
  (`LetPreserves`), when the literal and boxing steps of the primitives are the concrete ones and,
  at `calls = true`, their calls are shaped (`CallsShaped`); at `calls = false` the calls of the
  primitives are arbitrary.
* `constructorShaped shapes discriminant`: a Boolean test that `shapes` claims a constructor,
  tree, `treeAt` or typed shape for `discriminant` that implies a constructor shape.
  `constructorShaped_sound`: then every state with the invariant reads an
  `ObjectTagDiscriminant` value from `discriminant`, the premise of the object `cases` step
  `JoinBodyReady.objectCases` (`HeapInvariant.discriminantShape`).
* `JoinBodyReady.checkShaped_sound`: a body that `JoinBodyReady.checkWith` accepts with these
  three tests (joins whose parameters `shapes` does not claim, `let`s that `letShapedWith`
  accepts, object `cases` on locals that `constructorShaped` accepts) is certified by
  `JoinBodyReady` at `HeapInvariant shapes`, for every call relation when `calls = false`.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF

/-- Every argument list has the parameter shapes of a shape context that claims no shape for any
of the parameters (`unclaimed`), in every heap: `Shaped.none` at each position. -/
theorem ParametersShaped.unclaimed {context : ShapeContext} (heap : CertiLean.Runtime.Heap) :
    ∀ (parameters : List (Param .impure)) (arguments : List CertiLean.Runtime.Value),
      (∀ parameter ∈ parameters, context parameter.fvarId = none) →
        ParametersShaped context heap parameters arguments
  | parameter :: parameters, _ :: arguments, unclaimed =>
      ⟨by rw [unclaimed parameter (List.mem_cons.mpr (.inl rfl))]; exact Shaped.none heap _,
        ParametersShaped.unclaimed heap parameters arguments fun other member =>
          unclaimed other (List.mem_cons.mpr (.inr member))⟩
  | [], _, _ | _ :: _, [], _ => trivial

/-- `constructorShaped shapes discriminant`: `shapes` claims for `discriminant` a constructor
shape, or a tree, `treeAt` or typed shape that implies the constructor shape of its layouts (of
the layouts of its type for a typed shape). -/
def constructorShaped (shapes : ShapeContext) (discriminant : FVarId) : Bool :=
  match shapes discriminant with
  | some (.constructor _) => true
  | some (.tree layouts recursive) =>
      ShapeImplies (some (.tree layouts recursive)) (some (.constructor layouts))
  | some (.treeAt entries tag) =>
      ShapeImplies (some (.treeAt entries tag)) (some (.constructor (entries.map (·.1))))
  | some (.typed table type) =>
      ShapeImplies (some (.typed table type))
        (some (.constructor ((table[type]?.getD []).map (·.1))))
  | _ => false

/-- **The discriminant premise of object `cases` from the shape test.** When
`constructorShaped shapes discriminant` holds, every state with the heap-shape invariant that
reads a value from `discriminant` satisfies `ObjectTagDiscriminant` for it. -/
theorem constructorShaped_sound {shapes : ShapeContext} {discriminant : FVarId}
    (shaped : constructorShaped shapes discriminant = true) :
    ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
      HeapInvariant shapes sourceState → sourceState.read discriminant = some value →
        CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant sourceState value := by
  unfold constructorShaped at shaped
  split at shaped
  · rename_i layouts claimed
    exact HeapInvariant.discriminantShape (layouts := layouts)
      (by rw [claimed]; exact ShapeImplies.refl _)
  · rename_i layouts recursive claimed
    exact HeapInvariant.discriminantShape (layouts := layouts) (by rw [claimed]; exact shaped)
  · rename_i entries tag claimed
    exact HeapInvariant.discriminantShape (layouts := entries.map (·.1))
      (by rw [claimed]; exact shaped)
  · rename_i table type claimed
    exact HeapInvariant.discriminantShape (layouts := (table[type]?.getD []).map (·.1))
      (by rw [claimed]; exact shaped)
  · cases shaped

/-- `letShapedWith P signature shapes calls destination value`: `letShapeOk` accepts `value` for
`destination`, and `value` is a full application only if `calls` holds. At `calls = true` it
reduces to `letShapeOk`. -/
def letShapedWith (P : List (Decl .impure)) (signature : ShapeSignature) (shapes : ShapeContext)
    (calls : Bool) (destination : FVarId) (value : LetValue .impure) : Bool :=
  (calls || !(value matches .fap ..)) && letShapeOk P signature shapes destination value

/-- A `let` value that is no full application evaluates the same way under every call relation
`calls`: no step of its evaluation calls. -/
theorem evalLet_noCall {rt : RuntimeModel} {calls : Source.CallRel rt} {state state' : rt.State}
    {type : Expr} {value : LetValue .impure} {result : rt.Value}
    (noCall : (value matches .fap ..) = false)
    (evaluated : EvalLet rt state type value state' result) :
    EvalLet (Source.withCall rt calls) state type value state' result := by
  cases evaluated
  case fullApply => cases noCall
  all_goals constructor <;> first | assumption | exact Source.evalArgs_withCall ‹_›

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

/-- **Join parameters keep the heap-shape invariant.** Binding the parameters of the join
`declaration`, none of which `shapes` claims a shape for (`unclaimed`), to any values keeps
`HeapInvariant shapes`: the binding writes only unclaimed locals and keeps the heap and `next`
(`bindParams_shaped`). -/
theorem heapInvariant_jumpPreserves {primitives : Runtime.Primitives} {shapes : ShapeContext}
    {declaration : FunDecl .impure}
    (unclaimed : ∀ parameter ∈ declaration.params.toList, shapes parameter.fvarId = none) :
    JumpPreserves (HeapInvariant shapes) primitives declaration := by
  intro state boundState values holds bound
  obtain ⟨heap_eq, next_eq, shaped⟩ := bindParams_shaped bound
    (ParametersShaped.unclaimed state.heap _ values unclaimed) holds.localsShaped
  refine ⟨?_, shaped⟩
  intro address object lookup
  rw [heap_eq] at lookup
  rw [next_eq]
  exact holds.heapBelowNext address object lookup

/-- **Shape-checked `let`s keep the heap-shape invariant.** A `let` that
`letShapedWith P signature shapes calls` accepts (`ready`) keeps `HeapInvariant shapes`, when the
literal steps of `primitives` are those of the concrete literal relation (`literal`), its boxing
steps those of the concrete boxing relation (`boxing`) and, at `calls = true`, its calls are
shaped under `signature` (`callsShaped`). At `calls = false` the `let` is no full application,
so its step is one of `primitives` with no calls: `HeapInvariant.evalLet` there. -/
theorem heapInvariant_letPreserves {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {declaration : LetDecl .impure}
    {calls : Bool}
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (callsShaped : calls = true → CallsShaped P signature primitives.call)
    (ready : letShapedWith P signature shapes calls declaration.fvarId declaration.value = true) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro _ _ _ holds evaluation
  unfold letShapedWith at ready
  rw [Bool.and_eq_true] at ready
  obtain ⟨allowed, ready⟩ := ready
  cases calls with
  | true => exact holds.evalLet literal boxing (callsShaped rfl) ready evaluation
  | false =>
      exact holds.evalLet (primitives := { primitives with call := fun _ _ _ _ _ => False })
        literal ⟨boxing.box, boxing.unbox⟩ (fun _ _ _ _ _ called => called.elim) ready
        (evalLet_noCall (by simpa using allowed) evaluation)

/-- **The join-body check at the heap-shape invariant.** A body that `JoinBodyReady.checkWith`
accepts under `joins`, with the joins whose parameters `shapes` claims no shape for, the `let`s
that `letShapedWith P signature shapes calls` accepts and the object `cases` on locals that
`constructorShaped` accepts, is certified by `JoinBodyReady` at `HeapInvariant shapes`, when the
literal and boxing steps of `primitives` are the concrete ones (`literal`, `boxing`), at
`calls = true` its calls are shaped (`callsShaped`), the bodies that `leafCheck` accepts have
`leaf` and the `let`s that `letCheck` accepts have `letStep`: `checkWith_sound` with
`heapInvariant_jumpPreserves`, `heapInvariant_letPreserves` and `constructorShaped_sound`. -/
theorem JoinBodyReady.checkShaped_sound {P : List (Decl .impure)}
    {signature : ShapeSignature} {shapes : ShapeContext} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {leafCheck : Code .impure → Bool}
    {letCheck : LetDecl .impure → Bool} {leaf : Code .impure → Prop}
    {letStep : LetDecl .impure → Prop} {calls : Bool}
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (callsShaped : calls = true → CallsShaped P signature primitives.call)
    (leafSound : ∀ code, leafCheck code = true → leaf code)
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration) :
    ∀ (joins : List (FunDecl .impure)) (code : Code .impure),
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P signature shapes calls declaration.fvarId declaration.value)
          (constructorShaped shapes) directContext returnType leafCheck letCheck joins code =
        true →
        JoinBodyReady (HeapInvariant shapes) primitives directContext returnType leaf letStep
          (JoinEnv.ofList joins) code :=
  JoinBodyReady.checkWith_sound
    (fun _ unclaimed => heapInvariant_jumpPreserves fun parameter member =>
      Option.isNone_iff_eq_none.mp (List.all_eq_true.mp unclaimed parameter member))
    (fun _ ready => heapInvariant_letPreserves literal boxing callsShaped ready)
    (fun _ shaped => constructorShaped_sound shaped) leafSound letSound

/-- The join premise holds for every join at the shape context without shapes. -/
example {primitives : Runtime.Primitives} {declaration : FunDecl .impure} :
    JumpPreserves (HeapInvariant fun _ => none) primitives declaration :=
  heapInvariant_jumpPreserves fun _ _ => rfl

/-- The object `cases` premise at a context that claims the constructor shape of `layouts` for
every local. -/
example {discriminant : FVarId} {layouts : List ConstructorLayout} :
    ∀ (sourceState : Runtime.State) (value : Runtime.Value),
      HeapInvariant (fun _ => some (.constructor layouts)) sourceState →
        sourceState.read discriminant = some value → ObjectTagDiscriminant sourceState value :=
  constructorShaped_sound rfl

end CertiLean.CompCert.V318.Concrete.Runtime
