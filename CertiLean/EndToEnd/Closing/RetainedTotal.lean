/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.Retained.Body
public import CertiLean.EndToEnd.Closing.Counted.TreeTotal

/-! # Total correctness for retained parameters and fields

`CountedReachedRuns.totalCorrect_of_retained` specializes `totalCorrect_of_trees` to inputs given
as constructor images. Its source premise is the equation
`retainedResult? params (images a) code = some (encoding.image (f a))` for each input `a`, with
the arity and buildability of the images. It keeps the other premises of `totalCorrect_of_trees`:
the `CountedReachedRuns` receiver for the declaration and function, an initial memory with a
`GroundValueInitialWorld` (`found`), the `treeParameters` signature check and the premises about
the runtime and the external calls. The conclusion is `TotalCorrect` with the outputs of `MemRep.image ids encoding`.
-/

public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF CompCert.V318 Concrete Concrete.Runtime EmitC Source.Claim

/-- Constructor-only images need no code pointers, and every argument is buildable. -/
theorem imageTrees_build {A : Type} (images : A → List Image)
    (valid : ∀ a, ∃ n, ∀ i ∈ images a, i.Buildable n) :
    ∀ a, ∀ tree ∈ (images a).map Image.tree, tree.Builds (fun _ => .undefined) true := by
  intro a tree member
  obtain ⟨n, fit⟩ := valid a
  obtain ⟨i, mem, rfl⟩ := List.mem_map.mp member
  exact (fit i mem).builds _ _

/-- Total correctness for retaining a parameter or projected field. The kernel checks the
result image equation on the actual LCNF. Allocations, parameter binding, checked
and unchecked increments, and output readback are derived from the image bounds. -/
theorem CountedReachedRuns.totalCorrect_of_retained {A B : Type}
    {program : CheckedProgram}
    {base : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (runs : CountedReachedRuns program base ids primitives
      (nonvoidEntries declaration.params.toList) function declaration code)
    (runtime : Concrete.Runtime.Interface)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (signature : treeParameters declaration.params.toList (function.parameters.map Prod.snd) = true)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (included : ∀ allocation heap, (base allocation heap).IncludedOn E runtime)
    (closedAt : ∀ allocation heap, ClightSemantics.ExternalCallsClosed
      (clightModel program (base allocation heap))
      (Laws.Clight1FunctionEntry program (base allocation heap)) S E callee)
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Laws.Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (member : S function) (images : A → List Image) (encoding : Encoding B) (f : A → B)
    (arity : ∀ a, (images a).length = declaration.params.toList.length)
    (valid : ∀ a, ∃ n, ∀ i ∈ images a, i.Buildable n)
    (computed : ∀ a, retainedResult? declaration.params.toList (images a) code =
      some (encoding.image (f a))) :
    TotalCorrect (clightMemorySystem program runtime function)
      ((runs.treeInputs runtime found signature (fun _ => .undefined) (fun a => (images a).map Image.tree)
        (fun a => (List.length_map ..).trans (arity a)) (imageTrees_build images valid)).atCalls
        fun _ _ h => h)
      ((MemRep.image ids encoding).outputs program runtime) f := by
  refine runs.totalCorrect_of_trees runtime found signature _ _ _ _ included closedAt closed functional member
    (image_transports ids encoding) ?_
  intro a state args entry layout _ bound
  obtain ⟨depth, fit⟩ := valid a
  exact exec_retainedResult fit (computed a) layout bound

end CertiLean.EndToEnd
