/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Run
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Check

/-!
# File evidence for process collectors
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

/-- Source steps, compiler declarations and ordinary tables are all checked
at one file. None of these proofs chooses the answers, tasks or schedule. -/
structure Verified (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (strings : Prop := RouteStrings input.program) : Prop where
  inline : input.inlineClosure = true
  noTag : file.tag = none
  layout : ∀ cls gives value, file.TypedCells value → file.Layout (table cls gives) value
  bodies : ∀ cls slots gives value {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.SelectedBodies (actions cls slots gives) bindings value
      (Source.Model.primsAt file.smallTags).applyClosure inline layers keep
  linked : Linked input.program file.need strings
  unused : definesAny FixedTask.unusedSymbols input.program = false
  maps : ∀ cls slots gives (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives)
      (ordinary ++ entries cls slots gives) →
    ExternsUnit gives file.need base input file.members file.excluded ∧
      HeaderFunctions true input.program base
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
  found : member ∈ file.members
  lookup : file.functions member.declaration.name = some member.function

variable {strings : Prop}

/-- Changing which path establishes the string invariant leaves every
member, body, signature and runtime check unchanged. -/
theorem Verified.forStrings (v : Verified file member ordinary strings)
    {other : Prop} (read : other) : Verified file member ordinary other :=
  { v with linked := { v.linked with reads := { v.linked.reads with reads := read } } }

/-- The map check fixes both the Lean body and the emitted Clight function. -/
theorem Verified.run (v : Verified file member ordinary strings)
    (typed : file.TypedCells value)
    (registered : FixedTask.Registered slots initial)
    (runtime : RouteRuntime input.program baseRuntime (.tables gives)
      (ordinary ++ entries cls slots gives))
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes) :
    ∀ heap, file.WarmRun value (baseRuntime (MpzGhost.withMalloc initial heap).headed)
      (source file cls slots value gives) (invariant slots file codes initial heap strings)
      member.function member.declaration member.code := by
  intro heap
  have contracts := runtime.part
    (List.subset_append_right ordinary (entries cls slots gives))
  obtain ⟨tables, map⟩ := v.maps cls slots gives baseRuntime runtime
  have checked := v.bodies cls slots gives value
    (runtime.layers (MpzGhost.withMalloc initial heap).headed)
  refine runFile (v.layout cls gives value typed) v.noTag checked v.linked registered (contracts _)
    tables v.unused map pointers (List.mem_map_of_mem (f := Closing.Input.declaration) v.found) ?_ v.lookup
  obtain ⟨callee, same, _⟩ := checked member v.found
  unfold Closing.Input.code
  rw [← same, callee.value]

/-- The ordinary process reader needs the scheduled heap profile and
a call proof at every registered entry. The declaration check used to
establish these facts is independent of the entry and graph proofs. -/
structure Reader (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (strings : Prop) : Prop where
  scheduled : file.need.survives = true
  run : ∀ {value slots initial gives cls base codes},
    file.TypedCells value → FixedTask.Registered slots initial →
    RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives) →
    CodePointers input.program (input.resolved.context input.runtime) codes →
    ∀ heap, file.WarmRun value (base (MpzGhost.withMalloc initial heap).headed)
      (source file cls slots value gives) (invariant slots file codes initial heap strings)
      member.function member.declaration member.code

/-- The complete-file checks discharge the reader obligations. -/
theorem Verified.reader (v : Verified file member ordinary strings) :
    Reader file member ordinary strings :=
  ⟨v.linked.scheduled, v.run⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
