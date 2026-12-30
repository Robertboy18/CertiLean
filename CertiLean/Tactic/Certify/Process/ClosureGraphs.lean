/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Graded
public import CertiLean.Tactic.Certify.Process.Graphs
public import CertiLean.Tactic.Certify.Process.Reached

/-!
# Process callbacks at reached entries and over caller graphs

Choose the callback relation after fixing the program code map, task
slots and runtime. The nesting bound ranges over all natural numbers.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.EndToEnd
open CertiLean.Source.Model.FixedTask (Slots)

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {ordinary : List Contract.Entry} {built : List Name} {slots : Slots}
  {value : Name → SourceValue} {codes : Name → Value} {reserved : Block → Prop}
  {initial : BlockAllocation} {s : CertiLean.Runtime.State} {snapshot : Memory.State}

/-- Every typed, terminating source call with matched closure applications,
at the original reached memory and physical registered task slots. -/
def CallbackReached (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (built : List Name) : Prop :=
  ∀ gives cls (slots : SourceAddress → Option SourceValue)
      (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives) →
    ∀ value : Name → SourceValue,
    (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) → ∀ codes,
    CodePointers input.program (input.resolved.context input.runtime) codes →
    ∀ calls depth, (∀ n ≤ depth, Callbacks file slots value base codes built True (calls n) n) →
    CountedStaticReachedRunsAt codes input.program
      (fun entry heap => nestedRouteBase input.program base (depth + 1)
        (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((applying file cls slots value gives built calls depth).closeCallsAt file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved allocation memory => ScalarsFilled (file.warm value) s reserved allocation memory ∧
        FixedTask.Physical slots allocation s memory)
      member.function member.declaration member.code

/-- The registered task addresses come from the actual entry memory. -/
theorem WithCallbacks.reached (v : WithCallbacks file member ordinary built True) :
    CallbackReached file member ordinary built := by
  intro gives cls slots base runtime value typed codes pointers calls depth callbacks
    args s bound result final types params execution reserved allocation memory values
    reached holds related casted caller locals temps continuation temporary
  obtain ⟨⟨warm, filled⟩, physical⟩ := holds
  obtain ⟨⟨relation, counts, _⟩, valid⟩ := ClosureStaticReached.ready reached
    Program.GeneratedMainInlineHeader.identifiers.projection
  have tie : RouteTie file.need codes True (MpzGhost.withMalloc allocation s.heap).headed
      allocation allocation s memory :=
    ClosureStaticReached.routeTie reached (fun _ => filled)
  have registered := FixedTask.register relation physical
  obtain ⟨word, lastMemory, lastAllocation, traces, steps, extension, frame, last, _, answer, type⟩ :=
    v.run typed registered runtime pointers callbacks s.heap args s bound result final types params execution
      reserved allocation memory values caller locals temps continuation temporary
      relation ⟨counts, tie, physical.holds relation⟩ valid warm related casted
  exact ⟨word, lastMemory, lastAllocation, traces, steps, extension, frame, last, answer, type⟩

/-- Matched callbacks at an actual warm memory. The concrete callback
runs use this same file, code map and registered slots. -/
def CallbackCalls (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (built : List Name) (strings : Prop)
    (slots : Slots) (value : Name → SourceValue) (codes : Name → Value)
    (reserved : Block → Prop) (a : BlockAllocation)
    (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  ∀ cls gives (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives) →
    CodePointers input.program (input.resolved.context input.runtime) codes →
    ∀ calls depth, (∀ n ≤ depth, Callbacks file slots value base codes built strings (calls n) n) →
    CheckedTable.File.AtGraph member input.program
      (nestedRouteBase input.program base (depth + 1) (MpzGhost.withMalloc a s.heap).headed)
      ((applying file cls slots value gives built calls depth).closeCallsAt file.globals file.declarations)
      reserved a s m

/-- Use the physical task fields and the counted heap to register the
slots for the entire invocation, including applications inside helpers. -/
theorem WithCallbacks.callsOn {strings : Prop} (v : WithCallbacks file member ordinary built strings)
    (typed : file.TypedCells value)
    (held : HeapHeld file.need.toRouteNeeds codes strings reserved initial s snapshot)
    (bytes : file.need.byteWrites = true → ByteStorage initial s snapshot)
    (warm : file.warm value reserved initial snapshot)
    (physical : FixedTask.Physical slots initial s snapshot) :
    CallbackCalls file member ordinary built strings slots value codes reserved initial s snapshot := by
  intro cls gives base runtime pointers calls depth callbacks
  have ready := held.tieHeld Program.GeneratedMainInlineHeader.identifiers.projection
  have registered := FixedTask.register ready.relation physical
  intro args entry result final types bound exec targets related casted caller locals temps k tmp
  obtain ⟨word, m, w, traces, steps, extension, frame, after, _, relatedResult, type⟩ :=
    v.run typed registered runtime pointers callbacks s.heap args s entry result final types bound exec
      reserved initial snapshot targets caller locals temps k tmp ready.relation
      ⟨ready.counts, { ready.tied with
        byteSpace := fun on => (bytes on).1
        byteOwner := fun on => (bytes on).2 }, physical.holds ready.relation⟩
      held.reservedValid warm related casted
  exact ⟨word, m, w, traces, steps, extension, frame, after.withIds _, relatedResult, type⟩

/-- Construct every argument graph over the warm heap before choosing
the process answers, schedule or callbacks. Preserve the actual task blocks. -/
def CallbackGraphRuns (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (built : List Name) : Prop :=
  GraphsFor file (CallbackCalls file member ordinary built True)

/-- Graph realization transports the warm cells and registered slots.
The callback hypotheses remain available at the resulting allocation. -/
theorem WithCallbacks.graphRuns (v : WithCallbacks file member ordinary built True) :
    CallbackGraphRuns file member ordinary built := by
  apply graphsFor
  exact fun {_ _ _ _ _ _ _} typed held => v.callsOn typed held.of_all

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
