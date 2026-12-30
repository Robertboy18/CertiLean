/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Verified
public import CertiLean.Tactic.Certify.CheckedTable.Reached

/-!
# Process runs at reached entries
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)
open CertiLean.EndToEnd
open CertiLean.Source.Model (CallFamily RuntimeTable WaitOp)
open Lean.Compiler.LCNF

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {apply : CheckedTable.Application}
  {cls : Classes} {slots : Slots} {gives : ForeignAnswers}
  {initial : BlockAllocation} {snapshot : Memory.State} {codes : Name → Value}
  {ghost : MpzGhost} {runtime : Runtime.Interface} {baseRuntime : MpzGhost → Runtime.Interface}
  {heap : CertiLean.Runtime.Heap} {inline : input.inlineClosure = true}

variable {member : Closing.Input} {ordinary : List Contract.Entry} {reserved : Block → Prop}
  {s : CertiLean.Runtime.State}

open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

/-- Both classes can be plain and distinct, at a genuine initial allocation.
The theorem quantifies over every such pair and every allocation. -/
theorem inputs : Nonempty Classes ∧ Nonempty BlockAllocation :=
  ⟨⟨⟨0, 2, by decide, rfl, rfl⟩⟩, ⟨.entry Memory.empty.nextBlock⟩⟩

/-- The usual reached-memory statement, with the checked process model,
typed once cells, filled scalar areas and the physical slots at entry. -/
def Reached (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ gives cls (slots : SourceAddress → Option SourceValue)
      (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives)
      (ordinary ++ entries cls slots gives) →
    ∀ value : Name → SourceValue,
    (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) → ∀ codes,
    CodePointers input.program (input.resolved.context input.runtime) codes →
    CountedStaticReachedRunsAt codes input.program
      (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((source file cls slots value gives).closeCallsAt file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved allocation memory => ScalarsFilled (file.warm value) s reserved allocation memory ∧
        FixedTask.Physical slots allocation s memory)
      member.function member.declaration member.code

/-- Each reached state supplies counts and the blocks used to register
its own fixed tasks. The ordinary reached tie supplies all other objects. -/
theorem Reader.reached {strings : Prop} (v : Reader file member ordinary strings) : Reached file member ordinary := by
  intro gives cls slots base runtime value typed codes pointers
    args s bound result final types params execution reserved allocation memory values
    reached holds related casted caller locals temps continuation temporary
  obtain ⟨⟨warm, filled⟩, physical⟩ := holds
  obtain ⟨⟨relation, counts, _⟩, valid⟩ := ClosureStaticReached.ready reached
    Program.GeneratedMainInlineHeader.identifiers.projection
  have tie : RouteTie file.need codes strings (MpzGhost.withMalloc allocation s.heap).headed
      allocation allocation s memory :=
    ClosureStaticReached.routeTie reached (fun _ => filled)
  have registered := FixedTask.register relation physical
  obtain ⟨word, lastMemory, lastAllocation, traces, steps, extension, frame, last, _, answer, type⟩ :=
    v.run typed registered runtime pointers s.heap args s bound result final types params execution
      reserved allocation memory values caller locals temps continuation temporary
      relation ⟨counts, tie, physical.holds relation⟩ valid warm related casted
  exact ⟨word, lastMemory, lastAllocation, traces, steps, extension, frame, last, answer, type⟩

/-- Every complete collector runs under the same reached conditions. -/
theorem Verified.reached {strings : Prop} (v : Verified file member ordinary strings) : Reached file member ordinary :=
  v.reader.reached

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
