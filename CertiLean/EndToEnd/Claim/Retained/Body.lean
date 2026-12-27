/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.Retained.Binding

/-!
# Source runs of bodies that return a projection of an argument

`retainedResult? params images code` computes the image that `code` returns when the parameters
`params` hold the images `images`, for one shape of body: zero or more `let y := oproj[index] x`,
the first one projecting a parameter and each later one the local bound just before, each from a
constructor image that has a field `index`, then `inc y; return y` of the last local, or of a
parameter when there is no projection. It is `none` for any other body, and when the `inc` is
neither checked nor persistent and the image is tagged.

`exec_retainedResult`: when `retainedResult? params images code = some (encoding.image b)`, the
images are buildable at `depth`, the values `args` are an `EndToEnd.InitialLayout` of their trees
in `state`, and `bindParams` binds `params` to `args` in `Model.enter state` with the result
`entry`, then `code` has a run from `entry` under `model primitives` with no joins that returns a
value representing `b` (`Represent.image encoding`) in `Model.leave state bodyState`.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF CertiLean.Runtime

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Compare the underlying names with the same byte-based equality used by local writes. -/
private instance : DecidableEq FVarId := fun ⟨a⟩ ⟨b⟩ =>
  if eq : a = b then isTrue (by cases eq; rfl) else isFalse (by intro h; cases h; exact eq rfl)

/-- An unchecked retain on a tagged value has no runtime step. -/
private def retain? (check persistent : Bool) (i : Image) : Option Image :=
  if check || persistent then some i else
    match i with
    | .tagged _ => none
    | .ctor .. => some i

/-- A successful retain returns the same encoding and justifies its reference check. -/
private theorem retain_ok {check persistent : Bool} {i j : Image}
    (eq : retain? check persistent i = some j) :
    i = j ∧ (check = true ∨ persistent = true ∨ ∃ tag fields, j = .ctor tag fields) := by
  unfold retain? at eq
  split at eq
  · next test =>
    cases eq
    exact ⟨rfl, (Bool.or_eq_true_iff.mp test).imp_right Or.inl⟩
  · cases i with
    | tagged => contradiction
    | ctor tag fields => cases eq; exact ⟨rfl, .inr (.inr ⟨tag, fields, rfl⟩)⟩

/-- A projection chain needs only the last selected field. Discarding earlier
locals also prevents a shadowed parameter from being read accidentally. -/
private def latest (x : FVarId) (i : Image) (y : FVarId) : Option Image :=
  if y = x then some i else none

/-- Follow object projections ending in a retain and return of the same local. -/
private def follow (get : FVarId → Option Image) : Code .impure → Option Image
  | .inc x _ check persistent (.return y) => do
    if x ≠ y then none else retain? check persistent (← get x)
  | .let decl tail => do
    let .oproj index arg := decl.value | none
    let .ctor _ fields ← get arg | none
    follow (latest decl.fvarId (← fields[index]?)) tail
  | _ => none

/-- At each step the selected local reads back the image computed by the
checker. A projection strictly shortens the remaining LCNF body. -/
private theorem follow_exec {primitives : Primitives} {state entry : State}
    {B : Type} {encoding : Encoding B} {b : B} {get : FVarId → Option Image}
    {code : Code .impure}
    (reads : ∀ x i, get x = some i →
      ∃ v n, entry.read x = some v ∧ Image.read? n entry v = some i)
    (computed : follow get code = some (encoding.image b)) :
    ∃ result bodyState,
      Exec (model primitives) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  rw [follow.eq_def] at computed
  split at computed
  · rename_i x count check persistent y
    split at computed
    · contradiction
    · next same =>
      have eq : x = y := Decidable.byContradiction same
      subst y
      obtain ⟨i, found, ok⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨rfl, guard⟩ := retain_ok ok
      obtain ⟨v, depth, localRead, read⟩ := reads x _ found
      exact exec_retained localRead ⟨_, read⟩ guard
  · rename_i decl tail
    split at computed
    · rename_i index arg projection
      obtain ⟨i, found, ok⟩ := Option.bind_eq_some_iff.mp computed
      cases i with
      | tagged => contradiction
      | ctor tag fields =>
        obtain ⟨child, field, rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨v, depth, localRead, read⟩ := reads arg _ found
        cases depth with
        | zero => cases read
        | succ n =>
          obtain ⟨a, header, fs, value, rfl, obj, member, held⟩ := Image.read?_field read field
          have load : EvalLet (model primitives) entry decl.type decl.value entry value := by
            rw [projection]
            exact .objectProjection localRead (ObjectProjection.constructor obj rfl member)
          have next : ∀ x i, latest decl.fvarId child x = some i →
              ∃ v n, (entry.write decl.fvarId value).read x = some v ∧
                Image.read? n (entry.write decl.fvarId value) v = some i := by
            intro x i h
            unfold latest at h
            split at h
            · rename_i eq
              subst x
              cases h
              refine ⟨value, n, Model.read_write_same .., ?_⟩
              rw [Image.read?_heap_eq (s := entry) (t := entry.write decl.fvarId value) rfl, held]
            · contradiction
          obtain ⟨out, last, run, rep⟩ := follow_exec (state := state) (primitives := primitives)
            (code := tail) next rest
          exact ⟨out, last, .letStep load run, rep⟩
    · contradiction
  · contradiction
termination_by code

/-- Compute the returned image by starting from a bound parameter. -/
@[no_expose] def retainedResult? (params : List (Param .impure)) (images : List Image) :=
  follow fun x => do images[← parameterSlot x params]?

/-- A successful equation on input images proves source termination and result
readback for every legal layout and binding of the checked declaration. -/
theorem exec_retainedResult {program : CompCert.V318.Concrete.CheckedProgram}
    {primitives : Primitives} {params : List (Param .impure)}
    {state entry : State} {args : List Value} {images : List Image} {depth : Nat}
    {B : Type} {encoding : Encoding B} {b : B} {code : Code .impure}
    (fit : ∀ child ∈ images, child.Buildable depth)
    (computed : retainedResult? params images code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model primitives) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model primitives) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  refine follow_exec (code := code) (get := fun x => do images[← parameterSlot x params]?) ?_ computed
  intro x i found
  obtain ⟨idx, slot, selected⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v, localRead, read⟩ := Image.read_bound fit slot selected layout bound
  exact ⟨v, _, localRead, read⟩

end CertiLean.Source.Claim
