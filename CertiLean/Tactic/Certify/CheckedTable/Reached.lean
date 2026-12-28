/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# Checked files at reached memories

An additional invariant of the entry allocation can identify a runtime root.
It is sufficient to prove the warm call at that particular allocation and
the actual heap. As for ordinary counted claims, all the counts and the tie
are obtained from the construction history of the reached memory.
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

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op}
  {codes : Name → Value} {baseRuntime : MpzGhost → Runtime.Interface}

/-- Run a checked file at all the reached memories which also meet the
entry invariant. The scalar condition of the usual premise is unchanged. -/
theorem reached {d : Decl .impure} {fn : Clight.Function} {code : Code .impure}
    {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (premise : ReachedPremise file.need (file.warm value) held)
    (placed : BlockAllocation → Prop)
    (run : ∀ entry, placed entry → ∀ heap args s bound result final,
      RouteWarmCallRefines codes file.globals file.need baseRuntime (file.source T value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) entry heap args s bound result final) :
    CountedStaticReachedRunsAt codes input.program
      (fun entry heap => baseRuntime (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((file.source T value apply gives).closeCallsAt file.globals file.declarations)
      (nonvoidEntries d.params.toList)
      (fun s reserved allocation memory => held s reserved allocation memory ∧ placed allocation)
      fn d code := by
  intro args s bound result final typed params execution reserved allocation memory values
    reached holds related casted caller locals temps continuation temporary
  obtain ⟨⟨relation, counts, _⟩, valid⟩ := ClosureStaticReached.ready reached
    Program.GeneratedMainInlineHeader.identifiers.projection
  have tie : file.tie codes allocation s.heap allocation s memory :=
    ClosureStaticReached.routeTie reached (fun on => premise.filled on holds.1)
  obtain ⟨word, lastMemory, lastAllocation, traces, steps, extension, frame, last, _, value, type⟩ :=
    run allocation holds.2 s.heap args s bound result final typed params execution
      reserved allocation memory values caller locals temps continuation temporary
      relation ⟨counts, tie⟩ valid (premise.warmed holds.1) related casted
  exact ⟨word, lastMemory, lastAllocation, traces, steps, extension, frame, last, value, type⟩

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
