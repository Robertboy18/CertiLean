/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean
public import CertiLean.EndToEnd.Claim.Retained.Traversal
public import CertiLean.Tactic.Certify.Route.GeneratedTrees

import all CertiLean
import all CertiLean.EndToEnd.Claim.Retained.Traversal

/-!
# Dropping leading empty rows in compiled C

The C function for `dropEmptyRows` takes the original list by reference and
returns a suffix. It branches on both the row list and its head. The compiler
erases the element type and emits a recursive helper that walks the spine.
`dropEmptyRowsC` proves that this C function computes `List.dropWhile List.isEmpty`
for every list of rows with a buildable element encoding.
-/

@[expose] public section

namespace CertiLean.Examples.DropEmptyRows

/-- Remove the empty rows preceding the first row containing data. -/
def dropEmptyRows {α : Type} (rows : @& List (List α)) : List (List α) :=
  match rows with
  | [] => rows
  | [] :: rest => dropEmptyRows rest
  | (_ :: _) :: _ => rows

certilean dropEmptyRows

/-- Connect the recursive equations to the standard library operation. -/
theorem dropEmptyRows_eq {α : Type} :
    @dropEmptyRows α = (List.dropWhile List.isEmpty : List (List α) → List (List α)) := by
  funext rows
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | nil => exact ih
    | cons => rfl

open EndToEnd Source.Claim
open dropEmptyRows.certified.callee.CertiLean.Examples.DropEmptyRows.dropEmptyRows
open Source.Claim.Traversal

/-- Source execution uses both declarations of the compiler's module.
The polymorphic entry calls the recursive helper after dropping the type argument. -/
noncomputable abbrev prims := (Source.Model.routePrims Source.Model.Externs.none false).closeCalls
    ([dropEmptyRows.certified.input, _redArg.input].map Closing.Input.declaration)

/-- Every pass either keeps the current rows or recurses after discarding one empty row. -/
theorem helper {α : Type} (e : Encoding α) (rows : List (List α)) :
    Returns prims (e.list.list.image (dropEmptyRows rows)) (.call _redArg.input.declaration.name
      (e.list.list.image rows)) := by
  refine recursive (p := Source.Model.routePrims Source.Model.Externs.none false)
    (members := [dropEmptyRows.certified.input, _redArg.input].map Closing.Input.declaration)
    (d := _redArg.input.declaration) (code := _redArg.input.code)
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl 5 e.list.list.image
    (fun xs => e.list.list.image (dropEmptyRows xs)) List.length ?_ rows
  intro xs
  cases xs with
  | nil => exact .inl rfl
  | cons head tail =>
    cases head with
    | nil => exact .inr ⟨tail, Nat.lt_succ_self _, rfl, rfl⟩
    | cons => exact .inl rfl

/-- The public entry projects away the erased type argument and calls the same helper. -/
theorem entry {α : Type} (e : Encoding α) (rows : List (List α)) :
    ∃ exit, step? 1 dropEmptyRows.certified.declaration.params.toList
      [.tagged 0, e.list.list.image rows] dropEmptyRows.certified.code = some exit ∧
      Returns prims (e.list.list.image (dropEmptyRows rows)) exit :=
  ⟨_, rfl, helper e rows⟩

open CompCert.V318 Concrete Concrete.Runtime

/-- The compiler-generated call graph, including all tag and projection
helpers, is closed and uses only functional runtime operations. -/
theorem checked : Closing.Input.TreeCheck dropEmptyRows.certified.input := by
  constructor <;> kernel_rfl

/-- The counted argument certificate supplies genuine starting memories
for both the public wrapper and the recursive helper. -/
theorem runs : Closing.Input.TreeRuns dropEmptyRows.certified.input prims :=
  dropEmptyRows.certified.refines_reached _ (.least _ _ _)

variable {α : Type} (e : Encoding α) (fit : e.Buildable)

/-- The type parameter is erased. The row argument is an unbounded list
of unbounded lists whose elements have the selected representation. -/
def arguments (rows : List (List α)) : List Image := [.tagged 0, e.list.list.image rows]

/-- The compiler retained the erased parameter of the public entry. -/
theorem arity (rows : List (List α)) :
    (arguments e rows).length = dropEmptyRows.certified.input.declaration.params.toList.length := by
  change 2 = dropEmptyRows.certified.input.declaration.params.toList.length
  kernel_rfl

include fit in
/-- Every row list, including the empty list and lists of empty rows,
can be built in the initial memory at a suitable depth. -/
theorem valid (rows : List (List α)) :
    ∃ n, ∀ i ∈ arguments e rows, i.Buildable n := by
  apply Image.fits_all
  have zero : (Image.tagged 0).Fits := ⟨1, Nat.zero_lt_succ _⟩
  simp [arguments, zero, fit.list.list rows]

/-- The emitted C returns the suffix beginning with the first nonempty row
for every input, including inputs with no such row. -/
theorem dropEmptyRowsC :
    TotalCorrect (clightMemorySystem dropEmptyRows.certified.input.program
      dropEmptyRows.certified.input.treeRuntime dropEmptyRows.certified.input.function)
      (checked.inputs runs (arguments e) (arity e) (valid e fit))
      ((MemRep.image Program.GeneratedMainInlineHeader.identifiers.projection e.list.list).outputs
        dropEmptyRows.certified.input.program dropEmptyRows.certified.input.treeRuntime)
      (List.dropWhile List.isEmpty : List (List α) → List (List α)) := by
  rw [← dropEmptyRows_eq]
  refine checked.total runs (arguments e) (arity e) (valid e fit) e.list.list dropEmptyRows ?_
  intro rows state args start layout _ bound
  obtain ⟨_, computed, ok⟩ := entry e rows
  obtain ⟨n, build⟩ := valid e fit rows
  exact Traversal.exec_step build computed ok layout bound

#assert_axioms dropEmptyRows_eq helper entry checked runs arity valid dropEmptyRowsC

end CertiLean.Examples.DropEmptyRows
