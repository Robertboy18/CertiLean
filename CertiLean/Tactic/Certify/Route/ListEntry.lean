/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.GeneratedTrees
public import CertiLean.EndToEnd.Claim.TaggedList.Sweep
public import CertiLean.Source.Ownership.Frame

/-!
# Compiling a list transformation

A function that transforms a list of tagged values may reuse, drop or allocate
cells on its way to the answer. The input and output lists may have different
lengths. `ListEntry.total` turns a body execution proof on arbitrary owned
spines into a theorem about all executions of the generated Clight function.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF CertiLean.Runtime Source.Claim Source.Claim.TaggedList

/-- An actual execution of a function body, recording the observable heap
and allocation frontier independently of the caller's local variables. -/
def BodyRun (input : Input) (p : Primitives) (s : State) (args : List Value)
    (t : State) (result : Value) : Prop :=
  ∃ entry body,
    bindParams (model p) input.declaration.params.toList args (Source.Model.enter s) = some entry ∧
    Exec (model p) .empty entry input.code (.returned result body) ∧
    body.heap = t.heap ∧ body.next = t.next

/-- A body execution for a member of a closed module supplies an actual call
in any caller frame with the same heap and allocation frontier. -/
theorem BodyRun.call {input : Input} {s t : State} {args : List Value} {r : Value}
    {program : List (Decl .impure)} {p : Primitives}
    (run : input.BodyRun (p.closeCalls program) s args t r)
    (member : input.declaration ∈ program)
    (body : input.declaration.value = .code input.code) (caller : State)
    (heap : caller.heap = s.heap) (next : caller.next = s.next) :
    (p.closeCalls program).call input.declaration.name args caller (Source.Model.leave caller t) r := by
  obtain ⟨entry, last, bound, exec, final, endNext⟩ := run
  have eq : Source.Model.enter caller = Source.Model.enter s := by
    simp [Source.Model.enter, heap, next]
  have out : Source.Model.leave caller t = Source.Model.leave caller last := by
    simp [Source.Model.leave, final, endNext]
  rw [out]
  refine Source.closedCall_body
    (rt := model (p.withPartialApply (GlobalInfo.ofDecls program)))
    (prim := p.call) (enter := Source.Model.enter) (leave := Source.Model.leave)
    member body ?_ exec
  rw [eq]
  exact (Source.bindParams_withCall (rt := model (p.withPartialApply (GlobalInfo.ofDecls program)))
    (p.closeCalls program).call _ _ _).symm.trans bound

/-- A unary function over lists, including its checked call graph, reached
memory theorem and the representation of each element as an immediate. -/
structure ListEntry {α : Type} (input : Input) (p : Primitives) (index : α → Nat) : Prop where
  graph : input.TreeCheck
  runs : input.TreeRuns p
  arity : 1 = input.declaration.params.toList.length
  inj : ∀ x y, index x = index y → x = y
  fit : (Encoding.tagged index inj).Buildable

/-- The calling convention takes the input list and returns the output list. -/
def listRun (input : Input) (p : Primitives) : Transforms := fun s locs t out =>
  input.BodyRun p s [root locs] t (root out)

namespace ListEntry

variable {α : Type} {input : Input} {p : Primitives} {index : α → Nat}
  (ok : ListEntry input p index)

/-- Each list is passed as a single argument, including the empty list. -/
def images (xs : List α) : List Image :=
  [(Encoding.tagged index ok.inj).list.image xs]

/-- The tagged encoding and constructor layout cover every finite input list. -/
theorem valid (xs : List α) : ∃ n, ∀ i ∈ ok.images xs, i.Buildable n := by
  apply Image.fits_all
  simpa [images] using ok.fit.list xs

/-- Entry states are the memories obtained by constructing the list in
the initial program memory. -/
noncomputable def inputs := ok.graph.inputs ok.runs ok.images (fun _ => ok.arity) ok.valid

/-- Read the result from the final memory, allowing a different list footprint. -/
noncomputable def outputs :=
  (MemRep.image CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (Encoding.tagged index ok.inj).list).outputs input.program input.treeRuntime

/-- Decompose the concrete argument layout into distinct, exclusively
owned list cells, starting after any global allocations. -/
theorem initial {xs : List α} {state : State} {args : List Value}
    (layout : InitialLayout input.program ((ok.images xs).map Image.tree) state args) :
    ∃ locs, args = [root locs] ∧ Cells index state 1 xs locs := by
  obtain ⟨_, _, allocation, objects, _, _, laid⟩ := layout
  let start := CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf allocation.sourceNext objects
  let tree := ((Encoding.tagged index ok.inj).list.image xs).tree
  change ArgumentTree.layoutAll start [tree] = (state, args) at laid
  rw [ArgumentTree.layoutAll, ArgumentTree.layoutAll] at laid
  obtain ⟨locs, cells, value⟩ := cells_layout (index := index) (inj := ok.inj) start xs
  cases laid
  exact ⟨locs, congrArg (fun v => [v]) value, cells⟩

/-- Transfer a list routine proved on owned cells to the actual emitted C
function. It may produce a shorter, longer, rearranged or entirely new list. -/
theorem total (f : List α → List α)
    (exec : ∀ {s xs locs}, Cells index s 1 xs locs →
      ∃ t out, input.listRun p s locs t out ∧ Cells index t 1 (f xs) out) :
    TotalCorrect (clightMemorySystem input.program input.treeRuntime input.function)
      ok.inputs ok.outputs f := by
  refine ok.graph.total ok.runs ok.images (fun _ => ok.arity) ok.valid
    (Encoding.tagged index ok.inj).list f ?_
  intro xs state args entry layout _ bound
  obtain ⟨locs, rfl, cells⟩ := ok.initial layout
  obtain ⟨t, out, ⟨_, last, fixed, run, heap, _⟩, final⟩ := exec cells
  rw [fixed] at bound
  cases bound
  refine ⟨_, last, run, (f xs).length + 1, ?_⟩
  rw [Image.read?_heap_eq (s := t) (t := Source.Model.leave state last) heap]
  exact final.read (inj := ok.inj)

end ListEntry
end CertiLean.EndToEnd.Closing.Input
