/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.Shape
import LeanCodegen.EndToEnd.Recording

/-!
# Concrete instances of the heap-shape invariant

`LeanCodegen.Simulation.Concrete.Heap.Shape` states the heap-shape invariant `HeapInvariant` and
proves it is kept by every run of a checked module. This file instantiates its hypotheses in the
concrete source semantics of the top half (`Source.Model.prims`, the modeled externs
`Source.Model.prim`, frames `Source.Model.enter` / `Source.Model.leave`) for a two-declaration
module:

```
def wrap (x : tobj) : tobj := let y := ctor Option.some [x]; return y
def isSomeWrap (@& x : tobj) : UInt32 :=
  let w := wrap x
  cases w | Option.none => let r := 0; return r | Option.some => let r := 1; return r
```

* `module_checked`: the shape witness `signature` is accepted (kernel evaluation of
  `checkModule`).
* `literal`, `boxing`, `primitiveCalls`: the literal, boxing and extern hypotheses of the knot
  for the concrete primitives.
* `calls`: every closed call of the module in the top-half semantics keeps the shapes and
  returns a value of its result shape (`closedCall_callsShaped`).
* `entry_invariant`: the invariant at the entry of `isSomeWrap` on the address of an
  `Option.some` object (`HeapInvariant.bindParams_enter`), and `isSomeWrap_leave`: every
  returning run of its body makes the call a shape step (`ShapeStep.leave`).
* `discriminant_objectTag`: the discriminant `w` of the `cases` satisfies `ObjectTagDiscriminant`
  in every state with the invariant (`HeapInvariant.discriminantShape`), and
  `wrap_result_objectTag`: so does the value every closed call of `wrap` returns.
-/

namespace LeanCodegenTest.Heap.Shape

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Simulation.Concrete.Heap
open LeanCodegen.EndToEnd

/-- The object parameter `x` of `wrap`. -/
def wrapParameter : Param .impure where
  fvarId := uniqFVarId 1
  binderName := `x
  type := tobj
  borrow := false

/-- `let y := ctor Option.some [x]`. -/
def wrapLet : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := `y
  type := tobj
  value := .ctor someInfo #[.fvar (uniqFVarId 1)]

/-- `wrap x` returns `Option.some x`. -/
def wrap : Decl .impure where
  name := `wrap
  levelParams := []
  type := tobj
  params := #[wrapParameter]
  value := .code (.let wrapLet (.return (uniqFVarId 2)))
  inlineAttr? := none

/-- The borrowed object parameter `x` of `isSomeWrap`. -/
def testParameter : Param .impure where
  fvarId := uniqFVarId 3
  binderName := `x
  type := tobj
  borrow := true

/-- `let w := wrap x`. -/
def testCall : LetDecl .impure where
  fvarId := uniqFVarId 4
  binderName := `w
  type := tobj
  value := .fap `wrap #[.fvar (uniqFVarId 3)]

/-- `let r := 0` in the `none` arm. -/
def noneResult : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := `r
  type := uint32
  value := .lit (.uint32 0)

/-- `let r := 1` in the `some` arm. -/
def someResult : LetDecl .impure where
  fvarId := uniqFVarId 6
  binderName := `r
  type := uint32
  value := .lit (.uint32 1)

/-- `isSomeWrap x` cases on `wrap x`. -/
def isSomeWrap : Decl .impure where
  name := `isSomeWrap
  levelParams := []
  type := uint32
  params := #[testParameter]
  value := .code (.let testCall (.cases (.mk ``Option uint32 (uniqFVarId 4) #[
    .ctorAlt noneInfo (.let noneResult (.return (uniqFVarId 5))),
    .ctorAlt someInfo (.let someResult (.return (uniqFVarId 6)))])))
  inlineAttr? := none

/-- The module. -/
def program : List (Decl .impure) := [wrap, isSomeWrap]

/-- The shape of an `Option` value: a tagged payload or an object of the layout of `none` or
`some`. -/
def optionShape : ObjectShape :=
  .constructor [.ofInfo noneInfo, .ofInfo someInfo]

/-- The shape witness: the parameters are live objects, `y` an `Option.some` object, `w` and the
result of `wrap` `Option` values; the scalar locals carry no claim. -/
def signature : ShapeSignature where
  locals name localId :=
    if name == `wrap then
      if localId == uniqFVarId 1 then some .live
      else if localId == uniqFVarId 2 then some (.constructor [.ofInfo someInfo]) else none
    else if localId == uniqFVarId 3 then some .live
    else if localId == uniqFVarId 4 then some optionShape else none
  result name := if name == `wrap then some optionShape else none

/-- The witness is accepted. -/
theorem module_checked : checkModule program signature = true := by decide +kernel

/-- The literal primitive of the top half is the concrete relation. -/
theorem literal :
    LeanCodegen.Runtime.LiteralRefinement Source.Model.prims RuntimeLimits.lean64 :=
  fun _ _ _ _ evaluation => evaluation

/-- The boxing primitives of the top half are the concrete relations. -/
theorem boxing : LeanCodegen.Runtime.BoxingRefinement Source.Model.prims :=
  ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩

/-- The signature claims no result shape for the modeled externs. -/
theorem primNames_unclaimed :
    (Source.primNames.all fun name => (signature.result name).isNone) = true := by
  decide +kernel

/-- The modeled externs of the top half have shaped calls. -/
theorem primitiveCalls : CallsShaped program signature Source.Model.prim :=
  CallsShaped.prim fun name member =>
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp primNames_unclaimed name member)

/-- Every closed call of the module in the top-half semantics is shaped. -/
theorem calls :
    CallsShaped program signature
      (Source.closedCall (rt := Source.Model.rt) program Source.Model.prim Source.Model.enter
        Source.Model.leave) :=
  closedCall_callsShaped literal boxing primitiveCalls (checkModule_sound module_checked)

/-- A state with one `Option.some` object at address `0`. -/
def someState : LeanCodegen.Runtime.State :=
  (LeanCodegen.Runtime.State.empty.allocate
    (LeanCodegen.Runtime.HeapObject.initialConstructor someInfo [.tagged 7])).1

theorem someState_heapBelowNext : someState.HeapBelowNext :=
  LeanCodegen.Runtime.State.allocate_heapBelowNext _ _ Source.Model.inv_empty

/-- The argument `.heap 0` has the parameter shapes of `isSomeWrap`. -/
theorem arguments_shaped :
    ArgumentsShaped program signature `isSomeWrap someState.heap [.heap 0] := by
  intro d member named
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · simp [wrap] at named
  · exact ⟨Shaped.of_holds (.liveHeap 0 _ (LeanCodegen.Runtime.State.allocate_lookup _ _)),
      trivial⟩

/-- **The invariant at a typed entry.** The entry state of `isSomeWrap` on the address of an
`Option.some` object has the invariant. -/
theorem entry_invariant :
    HeapInvariant (signature.locals `isSomeWrap)
      ((Source.Model.enter someState).write (uniqFVarId 3) (.heap 0)) :=
  HeapInvariant.bindParams_enter (primitives := Source.Model.prims)
    (arguments_shaped isSomeWrap (by simp [program]) rfl) someState_heapBelowNext rfl

/-- The discriminant `w` of the `cases` of `isSomeWrap` is claimed an `Option` value. -/
theorem discriminant_claimed :
    signature.locals `isSomeWrap (uniqFVarId 4) = some optionShape := by decide +kernel

/-- **`discriminantShape` discharged.** In every state with the invariant, the discriminant `w`
satisfies `ObjectTagDiscriminant`. -/
theorem discriminant_objectTag :
    ∀ (sourceState : LeanCodegen.Runtime.State) (value : LeanCodegen.Runtime.Value),
      HeapInvariant (signature.locals `isSomeWrap) sourceState →
        sourceState.read (uniqFVarId 4) = some value →
          LeanCodegen.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant
            sourceState value :=
  HeapInvariant.discriminantShape discriminant_claimed

/-- The value every closed call of `wrap` on a live argument returns satisfies
`ObjectTagDiscriminant` in the state it returns. -/
theorem wrap_result_objectTag {state state' : LeanCodegen.Runtime.State}
    {argument result : LeanCodegen.Runtime.Value}
    (call : Source.closedCall (rt := Source.Model.rt) program Source.Model.prim
      Source.Model.enter Source.Model.leave `wrap [argument] state state' result)
    (live : ObjectShape.live.Holds state.heap argument) (below : state.HeapBelowNext) :
    LeanCodegen.CompCert.V318.Concrete.Runtime.ObjectTagDiscriminant state' result := by
  have shaped : ArgumentsShaped program signature `wrap state.heap [argument] := by
    intro d member named
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨Shaped.of_holds live, trivial⟩
    · simp [isSomeWrap] at named
  exact ((calls _ _ _ _ _ call shaped below).2 _ rfl).objectTagDiscriminant

/-- **The return of a call of `isSomeWrap`.** Every run of the body of `isSomeWrap` in the model
of the closed calls of the module that returns from its entry state on the address of an
`Option.some` object keeps the shapes of the heap (`HeapInvariant.exec`), so the call is a shape
step from `someState` to the caller state after the return (`ShapeStep.leave`). -/
theorem isSomeWrap_leave {body : Code .impure} {value : LeanCodegen.Runtime.Value}
    {bodyState : LeanCodegen.Runtime.State} (code : isSomeWrap.value = .code body)
    (execution :
      Exec (LeanCodegen.Runtime.model
          { Source.Model.prims with
            call := Source.closedCall (rt := Source.Model.rt) program Source.Model.prim
              Source.Model.enter Source.Model.leave })
        .empty ((Source.Model.enter someState).write (uniqFVarId 3) (.heap 0)) body
        (.returned value bodyState)) :
    ShapeStep someState (Source.Model.leave someState bodyState) :=
  ShapeStep.leave (primitives := Source.Model.prims) (parameters := isSomeWrap.params.toList)
    (arguments := [.heap 0]) rfl
    (HeapInvariant.exec
      (primitives :=
        { Source.Model.prims with
          call := Source.closedCall (rt := Source.Model.rt) program Source.Model.prim
            Source.Model.enter Source.Model.leave })
      literal ⟨boxing.box, boxing.unbox⟩ calls execution
      (checkModule_sound module_checked isSomeWrap (by simp [program]) body code)
      entry_invariant)

end LeanCodegenTest.Heap.Shape
