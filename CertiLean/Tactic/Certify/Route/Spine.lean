/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Spine
public import CertiLean.Tactic.Certify.Route.Dispatch
import all CertiLean.Tactic.Certify.Route.Dispatch

/-! # Lift a checked recursive descent through its actual entry wrapper -/

@[expose] public section
namespace CertiLean.Source.Claim.Spine
open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Simulation.Concrete.Heap
open CertiLean.EndToEnd Closing CertiLean.CompCert.V318 CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime

universe u v w

/-- Readback of a recursively shaped image establishes the actual heap
invariant, including every sibling the validator classified as recursive. -/
theorem Tree.holds {shape : Shape} {i : Image} (ok : Tree shape i)
    {s : State} {n : Nat} {v : Value} (read : Image.read? n s v = some i) :
    TreeHolds s.heap shape.layouts shape.branches v := by
  induction ok generalizing n v with
  | tag small =>
    cases n with
    | zero => cases read
    | succ n =>
      cases v with
      | scalar => cases read
      | tagged => cases read; exact .tagged _ small
      | heap a =>
        rw [Image.read?.eq_3] at read
        split at read <;> try contradiction
        simp at read
  | @node tag fields valid children ih =>
    cases n with
    | zero => cases read
    | succ n =>
      cases v with
      | scalar | tagged => cases read
      | heap a =>
        rw [Image.read?.eq_3] at read
        split at read <;> try contradiction
        rename_i header words hit
        obtain ⟨is, values, eq⟩ := Option.map_eq_some_iff.mp read
        cases eq
        have len := Dispatch.arity values
        refine .heap a _ hit _ valid ⟨rfl, words, [], [], rfl, len, rfl, rfl⟩ ?_
        intro fs us bs payload j w member found
        cases payload
        have h : j < fields.length := by
          rw [← len]
          exact (List.getElem?_eq_some_iff.mp found).1
        have chosen := List.getElem?_eq_getElem h
        obtain ⟨w', hw, result⟩ := Image.readAll_getElem? values j _ chosen
        rw [found] at hw
        cases hw
        exact ih j _ member chosen result

/-- Only the spine root requires a recursive shape. The other arguments
are arbitrary images, even if they lie on different sides of the spine. -/
def ShapedRoots (ctx : ShapeContext) : List (Param .impure) → List Image → Prop
  | [], [] => True
  | p :: ps, x :: xs =>
    match ctx p.fvarId with
    | none => ShapedRoots ctx ps xs
    | some (.tree ls js) => Tree ⟨ls, js⟩ x ∧ ShapedRoots ctx ps xs
    | _ => False
  | _, _ => False

private theorem parameters {ctx : ShapeContext} {s : State} {n : Nat} {vs : List Value}
    {ps : List (Param .impure)} {images : List Image} (ok : ShapedRoots ctx ps images)
    (read : Image.readAll (Image.read? n s) vs = some images) :
    ParametersShaped ctx s.heap ps vs := by
  induction ps generalizing vs images with
  | nil => trivial
  | cons p ps ih =>
    cases vs with
    | nil => trivial
    | cons v vs =>
      rw [Image.readAll] at read
      split at read <;> try contradiction
      rename_i _ _ hv tail
      cases read
      rw [ShapedRoots] at ok
      split at ok <;> try contradiction
      · rename_i e
        refine ⟨?_, ih ok tail⟩
        rw [e]
        exact .none _ _
      · rename_i ls js e
        refine ⟨?_, ih ok.2 tail⟩
        rw [e]
        exact .of_holds (.tree _ _ _ (ok.1.holds hv))

/-- Transport a dependent selection from any representative of the input.
The nonemptiness proof is transported too. No choice of representation, or
assumption that equivalent representatives have the same layout, is needed. -/
theorem representative {T : Type u} {A : Type v} {P : T → Prop}
    (f : ∀ x, P x → A) {x y : T} (h : P x) (e : y = x) :
    f y (e.symm ▸ h) = f x h := by
  cases e
  rfl

/-- The wrapper must call the inspected declaration with the root followed
by the fallback, if any. All other parameters are present at the actual entry ABI.
The resulting total-correctness theorem covers every represented path. -/
theorem total (input : Input) (base : Primitives) (members : List (Decl .impure))
    (ctx : ShapeContext) (graph : Mixed.Closed input) (inline : input.inlineClosure = true)
    (runs : CountedReachedRuns (input.headerProgram inline)
      (fun _ _ => input.headerRuntime inline)
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection (base.closeCalls members)
      (nonvoidEntries input.declaration.params.toList)
      input.function input.declaration input.code
      (fun args s => ParametersShaped ctx s.heap input.declaration.params.toList args))
    (roots : List RootImage) (arity : roots.length = input.declaration.params.toList.length)
    (sig : Mixed.signature input (List.replicate roots.length none))
    (shapes : ShapedRoots ctx input.declaration.params.toList (rootImages roots))
    {A : Type u} {F : Type v} {T : Type w} {l : Layout} {s : Spec A F T} {t : T}
    {f : Fallback s} (path : Visit l s f t) (valid : s.valid t) (result : A)
    (agree : s.select t valid = result)
    (d : Decl .impure) (code : Code .impure) (fuel : Nat)
    (member : d ∈ members) (body : d.value = .code code)
    (params : d.params.toList.length = f.image.toList.length + 1)
    (check : Checks l d code fuel f.image f.base)
    (entry : Traversal.stepWith? l.format.allocates 1 input.declaration.params.toList
      (rootImages roots) input.code =
      some (.invoke d.name (path.root.object.val :: f.image.toList))) :
    let machine := clightMemorySystem input.program input.treeRuntime input.function
    let forest := Forest.images (rootImages roots) (rootImages_fit roots)
    let calls := (Mixed.inputs input Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      sig forest ((List.length_map ..).trans ((List.length_map ..).trans arity))).atCalls
      fun _ _ h => h
    Terminates machine calls ∧
      ∀ z, calls.Rep () z → ∀ y, machine.Run z y → ∀ b,
        (∃ n i, Image.Holds Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
          n y.2 i y.1 ∧ path.answer.2.rep b i) ↔ b = result := by
  refine Dispatch.totalOfExecution input (base.closeCalls members) ctx graph ?_ roots arity sig
    (parameters shapes) path.answer.2 result ((path.selected valid).trans agree) ?_
  · unfold Closing.Input.treeRuntime
    rw [input.program_eq_headerProgram inline]
    exact runs
  · obtain ⟨_, fit⟩ := Image.fits_all (rootImages_fit roots)
    intro state args entryState layout bound
    have run := path.run (p := base) member body params check
    exact Traversal.exec_stepWith fit entry run layout bound

end CertiLean.Source.Claim.Spine
