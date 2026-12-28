/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Programs
public import CertiLean.Tactic.Certify.CheckedTable.WorldGraph

/-!
# Printing through independently certified methods

The caller can supply a world of checked methods instead of executions
of the callbacks. Its source calls are the executions of those methods'
bodies. In a closed world arbitrary other callbacks are allowed when the
reachable closures belong to that world. The roots include the thread's
streams, even though these are not arguments to the caller.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean CertiLean.EndToEnd CertiLean.EmitC.ToClight

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {value : Name → SourceValue} {codes : Name → Value}
  {reserved : Block → Prop} {start : CertiLean.Runtime.State} {digits : DigitTable}

/-- A getter reads one of the thread's three slots. An increment leaves
the object's children, including the code of every stored closure, intact. -/
theorem readsFrom (roots : StreamChannel → SourceAddress) :
    CheckedTable.ReadsFrom (StreamChannel.table roots) (StreamChannel.Root roots) := by
  intro S N op args state later result all step inside _
  refine StreamChannel.Step.stays (roots := roots) (channel := op) step inside ?_
  intro v member
  exact all v ⟨op, List.mem_singleton.mp member⟩

/-- A layout worked out before the bindings and callbacks are chosen.
For any compatible certified world of the program we have the counted
conclusion, both on calls of its bodies and on calls from which outside
implementations cannot be reached. -/
def Methods (file : CheckedTable.File input) (member : Closing.Input)
    (value : Name → SourceValue) (codes : Name → Value) (reserved : Block → Prop)
    (digits : DigitTable) (start : CertiLean.Runtime.State) : Prop :=
  ∀ state, HeapGraph.Extended codes start state →
    ∃ allocation memory, allocation.digits = digits ∧
      HeapHeld .all codes True reserved allocation state memory ∧
      ∀ roots : StreamChannel → SourceAddress, (∀ ch, (state.heap (roots ch)).isSome) →
      ∀ (gives : Source.Model.ForeignAnswers),
        let base := CheckedTable.canonical input.program gives (entries (blocks allocation roots))
        ∀ w : HeaderWorld file.need input.program base, w.Named codes →
          file.SharedTables value w → ∀ depth,
          let runtime := nestedRouteBase input.program base (depth + 1)
            (MpzGhost.withMalloc allocation state.heap).headed
          CheckedTable.File.AtGraph member input.program runtime
            (file.applied (StreamChannel.table roots) value gives (w.calls depth))
            reserved allocation state memory ∧
          file.FromRoots member (StreamChannel.table roots) value gives
            (StreamChannel.Root roots) w depth runtime reserved allocation state memory

/-- Every certified method executes by its own checked code. Approximating
an outside function cannot affect the source result on the stated roots. -/
theorem GraphCalls.methods (graphs : GraphCalls file member value codes reserved digits start)
    (found : member ∈ file.members) (code : member.declaration.value = .code member.code) :
    Methods file member value codes reserved digits start := by
  intro state graph
  obtain ⟨allocation, memory, digits, held, calls⟩ := graphs state graph
  refine ⟨allocation, memory, digits, held, ?_⟩
  intro roots live gives base w named tables depth runtime
  have inside := calls roots live gives (w.calls depth) depth
    (CheckedTable.File.callbacksOfWorld named tables depth)
  exact ⟨inside, CheckedTable.File.AtGraph.fromRoots inside (readsFrom roots)
    held.wellFormed.heapBelowNext (List.mem_map_of_mem found) code⟩

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
