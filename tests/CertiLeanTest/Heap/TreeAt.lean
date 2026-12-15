/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.FieldShapedCalls

/-!
# Tree values whose recursive fields depend on the constructor

`SExp` stands for an inductive type with the constructors `lit (text : String)` and
`app (function argument : SExp)`: `lit` has one object field that is a string, `app` two object
fields that are `SExp` values again. No tree shape (`ObjectShape.tree`) describes its values: its
recursive positions are those of every constructor, and position `0` of `lit` holds a string. The
shape `treeAt entries none`, with the entries `(lit, [])` and `(app, [0, 1])`, does. `headOf` is
the impure body

```
def headOf (@& e : tobj) : tobj :=
  cases e | lit => return e | app => let f := proj[0] e; return f
```

* `module_checked`: `checkModule` accepts it with `e`, `f` and the result at `treeAt entries none`
  (kernel evaluation): in the `app` arm the tag of `e` is known (`narrowAt`), so the read
  `proj[0] e` has the shape `treeAt entries none` (`fieldShape`, `recursiveAt`).
* `outside_rejected`, `lit_rejected`: the same read before the `cases`, or in the `lit` arm, is
  rejected: position `0` is not recursive for `lit`.
* `app_holds`: a heap with a `lit` object at address `0` and an `app` object at address `1` whose
  fields are both the `lit` object has a value of `treeAt entries none` at address `1`
  (`TreeAtHolds`); `narrowed_invariant`: in the state where `e` reads it, the invariant holds
  under the witness of the `app` arm (`HeapInvariant.narrowed`), and `selected_app`: the
  alternative that `selectAlt?` selects for the tag `1` is the `app` arm, with the invariant under
  its witness (`HeapInvariant.selected`).
* `calls`: every closed call of the module in the top-half semantics keeps the shapes and returns
  a value of its result shape (`closedCall_callsShaped`).
-/

namespace CertiLeanTest.Heap.TreeAt

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Simulation.Concrete.Heap

/-- The type of every local. -/
def ty : Expr := .const `obj []

/-- The constructor `lit`: one object field. -/
def litInfo : CtorInfo := { name := `SExp.lit, cidx := 0, size := 1, usize := 0, ssize := 0 }

/-- The constructor `app`: two object fields. -/
def appInfo : CtorInfo := { name := `SExp.app, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The layouts of `SExp` with the recursive positions of each: none for `lit`, both fields of
`app`. -/
def entries : List (ConstructorLayout × List Nat) :=
  [(.ofInfo litInfo, []), (.ofInfo appInfo, [0, 1])]

/-- The parameter `e`. -/
def e : FVarId := uniqFVarId 1

/-- The head `f`. -/
def f : FVarId := uniqFVarId 2

/-- `let f := proj[0] e; return f`. -/
def headRead : Code .impure :=
  .let { fvarId := f, binderName := `f, type := ty, value := .oproj 0 e } (.return f)

/-- The `cases` on `e` with the alternatives `lit` and `app`. -/
def casesE (lit app : Code .impure) : Code .impure :=
  .cases ⟨`SExp, ty, e, #[.ctorAlt litInfo lit, .ctorAlt appInfo app]⟩

/-- The declaration with the body `body`. -/
def declaration (body : Code .impure) : Decl .impure :=
  { name := `headOf, levelParams := [], type := ty,
    params := #[{ fvarId := e, binderName := `e, type := ty, borrow := true }],
    value := .code body, inlineAttr? := none }

/-- `headOf`. -/
def headOf : Decl .impure := declaration (casesE (.return e) headRead)

/-- The shape witness: `e`, `f` and the result of `headOf` are `SExp` values. -/
def signature : ShapeSignature where
  locals _ localId :=
    if localId == e || localId == f then some (.treeAt entries none) else none
  result name := if name == `headOf then some (.treeAt entries none) else none

/-- The witness is accepted. -/
theorem module_checked : checkModule [headOf] signature = true := by decide +kernel

/-- The read `proj[0] e` before the `cases` is rejected. -/
theorem outside_rejected : checkModule [declaration headRead] signature = false := by
  decide +kernel

/-- The read `proj[0] e` in the `lit` arm is rejected. -/
theorem lit_rejected :
    checkModule [declaration (casesE headRead (.return e))] signature = false := by
  decide +kernel

/-- A `lit` object (its string field stands as a tagged payload). -/
def litObject : CertiLean.Runtime.HeapObject :=
  .initialConstructor litInfo [.tagged 0]

/-- An `app` object whose fields are both the object at address `0`. -/
def appObject : CertiLean.Runtime.HeapObject :=
  .initialConstructor appInfo [.heap 0, .heap 0]

/-- The `lit` object at address `0` and the `app` object at address `1`. -/
def treeState : CertiLean.Runtime.State :=
  ((CertiLean.Runtime.State.empty.allocate litObject).1.allocate appObject).1

theorem treeState_heapBelowNext : treeState.HeapBelowNext :=
  CertiLean.Runtime.State.allocate_heapBelowNext _ _
    (CertiLean.Runtime.State.allocate_heapBelowNext _ _ Source.Model.inv_empty)

/-- The `lit` object is a value of `treeAt entries none`: it has no recursive position. -/
theorem lit_holds : TreeAtHolds treeState.heap entries none (.heap 0) :=
  .heap none 0 litObject rfl (.ofInfo litInfo) [] (List.mem_cons_self ..)
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩ (fun _ absent => nomatch absent)
    fun _ _ _ _ _ _ member _ => nomatch member

/-- The `app` object is a value of `treeAt entries none`: both its fields are the `lit` object. -/
theorem app_holds : TreeAtHolds treeState.heap entries none (.heap 1) := by
  refine .heap none 1 appObject rfl (.ofInfo appInfo) [0, 1] (by simp [entries])
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩ (fun _ absent => nomatch absent) ?_
  intro objectFields _ _ payload index field _ found
  simp only [appObject, CertiLean.Runtime.HeapObject.initialConstructor,
    CertiLean.Runtime.Payload.constructor.injEq] at payload
  obtain ⟨rfl, -, -⟩ := payload
  have : field = .heap 0 := by
    rcases index with _ | _ | index <;> simp at found <;> exact found.symm
  subst this
  exact lit_holds

/-- The entry state: `e` reads the `app` object. -/
def entryState : CertiLean.Runtime.State := treeState.write e (.heap 1)

/-- The invariant holds at the entry state under the witness of `headOf`. -/
theorem entry_invariant : HeapInvariant (signature.locals `headOf) entryState :=
  HeapInvariant.write (state := treeState) ⟨treeState_heapBelowNext, fun _ _ read => nomatch read⟩
    (Shaped.of_holds (.treeAt _ _ _ app_holds))

/-- **The witness of the `app` arm.** The tag read of `e` is `1`, so the invariant holds under the
witness that knows it. -/
theorem narrowed_invariant :
    HeapInvariant (narrowAt (signature.locals `headOf) e 1) entryState :=
  entry_invariant.narrowed (value := .heap 1) rfl rfl

/-- **The selected alternative.** For the tag `1`, `selectAlt?` selects the `app` arm, and the
invariant holds under its witness. -/
theorem selected_app :
    ∃ alternative ∈ [.ctorAlt litInfo (.return e), .ctorAlt appInfo headRead],
      alternative.getCode = headRead ∧
        HeapInvariant (altShapes (signature.locals `headOf) e alternative) entryState :=
  entry_invariant.selected (value := .heap 1) rfl rfl rfl

/-- The literal primitive of the top half is the concrete relation. -/
theorem literal :
    CertiLean.Runtime.LiteralRefinement Source.Model.prims RuntimeLimits.lean64 :=
  fun _ _ _ _ evaluation => evaluation

/-- The boxing primitives of the top half are the concrete relations. -/
theorem boxing : CertiLean.Runtime.BoxingRefinement Source.Model.prims :=
  ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩

/-- The signature claims no result shape for the modeled externs. -/
theorem primNames_unclaimed :
    (Source.primNames.all fun name => (signature.result name).isNone) = true := by
  decide +kernel

/-- **Shaped calls.** Every closed call of the module in the top-half semantics keeps the shapes
and returns a value of its result shape. -/
theorem calls :
    CallsShaped [headOf] signature
      (Source.closedCall (rt := Source.Model.rt) [headOf] Source.Model.prim Source.Model.enter
        Source.Model.leave) :=
  closedCall_callsShaped literal boxing
    (CallsShaped.prim fun name member =>
      Option.isNone_iff_eq_none.mp (List.all_eq_true.mp primNames_unclaimed name member))
    (checkModule_sound module_checked)

end CertiLeanTest.Heap.TreeAt
