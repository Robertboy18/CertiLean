/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Reachable
public import CertiLean.Tactic.Certify.CheckedTable.AtGraph

/-!
# Checked external calls over a world of linked methods

The first conclusion uses the methods in the world. The second allows
arbitrary other implementations outside it when all reachable closure
names belong to the world. Neither conclusion assumes an execution of a
callback. Both use the same allocation, program and counted runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input} {member : Closing.Input}
  {value : Name → SourceValue} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {roots : SourceValue → Prop}
  {base : MpzGhost → Runtime.Interface} {w : HeaderWorld file.need input.program base}
  {depth : Nat} {runtime : Runtime.Interface} {state : CertiLean.Runtime.State}
  {allocation : BlockAllocation} {memory : Memory.State} {reserved : Block → Prop}

/-- The counted result with calls outside the world permitted. Only the
closures reached from the actual roots of this call need to be in the
world, independently of other objects in the caller's heap. -/
def FromRoots (file : File input) (member : Closing.Input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) (gives : Source.Model.ForeignAnswers) (roots : SourceValue → Prop)
    (w : HeaderWorld file.need input.program base) (depth : Nat) (runtime : Runtime.Interface)
    (reserved : Block → Prop) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  w.Closed → (∀ name ∈ modulePaps file.declarations, w.Names name) →
  ∀ foreign, w.Apart foreign →
  ∀ args entry result final, state.ClosuresOf (file.Roots value gives roots w args) w.Names →
    ParametersTyped member.declaration.params.toList args →
    Body member (file.applied T value gives (w.callsWith foreign depth)) args state entry result final →
    ∀ targets,
      allocation.ArgumentsRelation (nonvoidEntries member.declaration.params.toList args) targets →
      ArgumentsCasted input.program runtime memory (member.function.parameters.map Prod.snd) targets →
      ∀ caller locals temps continuation temporary,
        ClightCallReturns input.program runtime dispatcherIds reserved reserved member.function targets
          caller locals temps continuation temporary memory allocation
          (GeneratedValueType · member.declaration.type) (Source.Model.leave state final) result

/-- Transfer any terminating source execution at the enlarged set of
roots to the same execution with the world's methods. -/
theorem AtGraph.fromRoots
    (runs : AtGraph member input.program runtime (file.applied T value gives (w.calls depth))
      reserved allocation state memory)
    (access : ReadsFrom T roots) (bounded : state.HeapBelowNext)
    (declared : member.declaration ∈ file.declarations)
    (code : member.declaration.value = .code member.code) :
    file.FromRoots member T value gives roots w depth runtime reserved allocation state memory := by
  intro closed appliedNames foreign apart args entry result final known typed run
  have inside := bodyOfWorld access declared code closed appliedNames apart bounded known run
  exact runs args entry result final typed inside.1 inside.2

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
