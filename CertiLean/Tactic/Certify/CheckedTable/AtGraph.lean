/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Graphs

/-!
# A counted call at a constructed graph

For runtimes with external roots, the embedding determines the pointers
in those roots. This file gives the ordinary call conclusion of `GraphCalls`
at a single graph, so that the runtime can use those actual pointers.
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
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {base : MpzGhost → Runtime.Interface} {codes : Name → Value}
  {inline : input.inlineClosure = true}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State} {reserved : Block → Prop}

/-- The return claim of `GraphCalls` at the constructed allocation and memory,
for every typed, terminating source call from that same graph. -/
def AtGraph (member : Closing.Input) (program : CheckedProgram) (runtime : Runtime.Interface)
    (prims : CertiLean.Runtime.Primitives) (reserved : Block → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  ∀ args entry result final,
    ParametersTyped member.declaration.params.toList args →
    bindParams (CertiLean.Runtime.model prims) member.declaration.params.toList args
      (Source.Model.enter state) = some entry →
    Exec (CertiLean.Runtime.model prims) .empty entry member.code (.returned result final) →
    ∀ targets,
      allocation.ArgumentsRelation (nonvoidEntries member.declaration.params.toList args) targets →
      ArgumentsCasted program runtime memory (member.function.parameters.map Prod.snd) targets →
      ∀ caller locals temps continuation temporary,
        ClightCallReturns program runtime dispatcherIds reserved reserved member.function targets
          caller locals temps continuation temporary memory allocation
          (GeneratedValueType · member.declaration.type) (Source.Model.leave state final) result

/-- The graph gives the counts and ordinary tie. The byte allocation
proof can supply the extra two parts of a writer's tie. -/
theorem atGraphOn
    (held : HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved allocation state memory)
    (bytes : file.need.byteWrites = true → ByteStorage allocation state memory)
    (warm : file.warm value reserved allocation memory)
    (run : ∀ args entry result final,
      RouteWarmCallRefines codes file.globals file.need base (file.source T value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations member.function member.declaration member.code
        (RouteStrings input.program) allocation state.heap args state entry result final) :
    AtGraph member input.program (base (MpzGhost.withMalloc allocation state.heap).headed)
      ((file.source T value apply gives).closeCallsAt file.globals file.declarations)
      reserved allocation state memory := by
  intro args entry result final typed bound exec targets related casts caller locals temps k tmp
  have ready := held.tieHeld
      Program.GeneratedMainInlineHeader.identifiers.projection
  obtain ⟨v, m, w, traces, steps, extension, frame, after, _, word, type⟩ :=
    run args entry result final typed bound exec reserved allocation memory targets
      caller locals temps k tmp ready.relation
      ⟨ready.counts, { ready.tied with
        byteSpace := fun on => (bytes on).1
        byteOwner := fun on => (bytes on).2 }⟩
      held.reservedValid warm related casts
  exact ⟨v, m, w, traces, steps, extension, frame, after.withIds _, word, type⟩

/-- A caller with all layout facts can use the same proof at its
file's actual configuration. -/
theorem atGraph
    (held : HeapHeld .all codes True reserved allocation state memory)
    (bytes : file.need.byteWrites = true → ByteStorage allocation state memory)
    (warm : file.warm value reserved allocation memory)
    (run : ∀ args entry result final,
      RouteWarmCallRefines codes file.globals file.need base (file.source T value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations member.function member.declaration member.code
        (RouteStrings input.program) allocation state.heap args state entry result final) :
    AtGraph member input.program (base (MpzGhost.withMalloc allocation state.heap).headed)
      ((file.source T value apply gives).closeCallsAt file.globals file.declarations)
      reserved allocation state memory :=
  atGraphOn (file := file) (member := member) (T := T) (gives := gives) (apply := apply)
    (base := base) held.of_all bytes warm run

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
