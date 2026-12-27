/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Trees
public import CertiLean.EndToEnd.Runtime.IncludesOn
public import CertiLean.Source.Claim.Represent

/-! # Total correctness for counted bodies on argument trees

Given `CountedReachedRuns` for a counted body, an initial memory with a `GroundValueInitialWorld`
for empty tables, tree parameters and buildable argument trees, `CountedReachedRuns.treeInputs`
defines the Clight inputs that represent a source input: a reached memory with the initial layout
of its trees and related, cast arguments. `CountedReachedRuns.totalCorrect_of_trees` proves
`TotalCorrect` over these inputs at call continuations, with the outputs of a memory
representation `M`, from closed external calls, functional externals, a result representation
that transports to `M`, and the source premise that every laid-out input has a terminating
execution whose result represents `f a`. The runs may be at one runtime for each entry world and
heap, as those of the counted route are. The claim is at one runtime that has the calls of all of
them at the external functions that the function calls (`Runtime.Interface.IncludedOn`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CompCert.V318 Concrete Concrete.Runtime Concrete.Laws EmitC Source.Claim

variable {A B : Type} {program : CheckedProgram}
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
    (pointers : Name → Value) (trees : A → List CertiLean.Runtime.ArgumentTree)
    (arity : ∀ a, (trees a).length = declaration.params.toList.length)
    (builds : ∀ a, ∀ tree ∈ trees a, tree.Builds pointers true)

/-- All reached memories and cast argument lists for these trees. The counted tree
construction supplies an actual Clight input for every source input. -/
def CountedReachedRuns.treeInputs :
    Inputs A (ClightCall program runtime) where
  Rep a x := ∃ state args allocation,
    InitialLayout program (trees a) state args ∧
    ClosureRootsReached program pointers true allocation state x.memory args ∧
    ParametersTyped declaration.params.toList args ∧
    allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList args) x.arguments ∧
    ArgumentsCasted program runtime x.memory (function.parameters.map Prod.snd) x.arguments
  covers a := by
    obtain ⟨state, args, allocation, memory, targets, _, -, layout, reached, typed, related, casts,
      -⟩ := runs.treeRuns found signature pointers (trees a) (arity a) (builds a) .witness
    exact ⟨⟨targets, memory, .stop⟩, state, args, allocation, layout, reached, typed, related,
      casts.transfer⟩

/-- Total correctness for a counted body on buildable argument trees. A terminating source
execution with a transportable result suffices for every represented Clight call.
The reached entry supplies the counts, even when the returned value aliases an input. -/
theorem CountedReachedRuns.totalCorrect_of_trees
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop} {callee : Clight.Expr → Bool}
    (included : ∀ allocation heap, (base allocation heap).IncludedOn E runtime)
    (closedAt : ∀ allocation heap, ClightSemantics.ExternalCallsClosed
      (clightModel program (base allocation heap))
      (Clight1FunctionEntry program (base allocation heap)) S E callee)
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (member : S function) {R : Represent B} {M : MemRep B} (transport : R.Transports ids M)
    {f : A → B}
    (source : ∀ a state args entry,
      InitialLayout program (trees a) state args →
      ParametersTyped declaration.params.toList args →
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList args
        (Source.Model.enter state) = some entry →
      ∃ result bodyState,
        Exec (CertiLean.Runtime.model primitives) .empty entry code (.returned result bodyState) ∧
        R.holds (Source.Model.leave state bodyState) (f a) result) :
    TotalCorrect (clightMemorySystem program runtime function)
      ((runs.treeInputs runtime found signature pointers trees arity builds).atCalls fun _ _ h => h)
      (M.outputs program runtime) f := by
  refine ReturnsCorrectly.totalCorrect
    (fun _ _ hx => clightMemorySystem_deterministic_of_externalCallsClosed closed functional
      member hx.2) ?_
  rintro a x ⟨⟨state, args, allocation, layout, reached, typed, related, casts⟩, hk⟩
  obtain ⟨entry, bound⟩ := typed.bindParams_exists (primitives := primitives)
    (Source.Model.enter state)
  obtain ⟨result, bodyState, execution, holds⟩ := source a state args entry layout typed bound
  obtain ⟨target, final, extended, traces, steps, _, relation, value, _⟩ :=
    runs args state entry result bodyState typed trivial bound execution pointers allocation
      x.memory x.arguments reached.entry related casts.transfer function
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  obtain ⟨_, returned⟩ := (included allocation state.heap).steps (closedAt _ _) member returned
  exact ⟨(target, final),
    clightMemorySystem_ends_of_externalCallsSteps closed hk
      (.internal (.calling (continuation := .stop) member
        (ClightSemantics.Continuation.IsCall.callsWithinTo_self trivial))) returned,
    transport _ _ _ _ _ _ _ holds relation value⟩

end CertiLean.EndToEnd
