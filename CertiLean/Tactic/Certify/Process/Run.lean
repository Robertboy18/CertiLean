/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Choice
public import CertiLean.Tactic.Certify.Process.Tables
public import CertiLean.Tactic.Certify.CheckedTable.Arithmetic
public import CertiLean.Tactic.Certify.CheckedTable.SelectedRun
public import CertiLean.Tactic.Certify.CheckedTable.Applications

/-!
# The counted process collector and its helpers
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

/-- Partial applications use the actual code pointers. The selected
source contains no closure-application primitive. Concurrent work starts
through BaseIO.asTask and is observed through the scheduler. -/
noncomputable def source (file : CheckedTable.File input) (cls : Classes) (slots : Slots)
    (value : Name → SourceValue) (gives : ForeignAnswers) :=
  file.source (actions cls slots gives) value
    (Source.Model.primsAt file.smallTags).applyClosure gives

/-- Kernels for process operations and waits are available in every
caller frame of a checked member. -/
theorem provides (framed : ghost.Framed) [ghost.headed.Route initial]
    (layout : file.Layout (table cls gives) value)
    (link : Linked input.program file.need)
    (registered : FixedTask.Registered slots initial)
    (contracts : ContractLayer.IncludesOf (entries cls slots gives)
      runtime ghost.headed) :
    file.Provides (actions cls slots gives) bindings value apply runtime gives codes
      (FixedTask.Tie (FixedTask.selected slots initial) file.need codes (RouteStrings input.program) ghost.headed initial) := by
  intro member found caller frame
  refine (covers (apply := apply) (slots := slots) layout).provides (frame := frame)
    (definitions := declarations) input.contains.nodup ?_ ?_ ?_ ?_
  · intro a fn lookup
    cases lookup
    exact link.member a
  · intro a fn lookup
    cases lookup
    exact List.mem_map_of_mem a.mem_all
  · exact fun ty _ _ _ _ step => typed ty step
  · intro p closed
    exact calls (primitives := p) (P := file.declarations) (code := codes) (R := frame.R)
      framed registered link contracts closed

/-- The same persistent task addresses remain available in all nested
frames of this call. No address is chosen by the proof generator. -/
abbrev invariant (slots : Slots) (file : CheckedTable.File input) (codes : Name → Value)
    (initial : BlockAllocation) (heap : CertiLean.Runtime.Heap) :=
  FixedTask.Tie (FixedTask.selected slots initial) file.need codes (RouteStrings input.program)
    (MpzGhost.withMalloc initial heap).headed initial

/-- A file with partial applications still needs the correct pointers,
even if all calls through captured closures are on other threads. -/
theorem partialApplications (pointers : CodePointers input.program
    (input.resolved.context input.runtime) codes) :
    file.ApplicationsAt value runtime (Source.Model.primsAt file.smallTags).applyClosure
      codes (invariant slots file codes initial heap) := by
  intro enabled callee _ eq reserved rootMemory targetLocals rootAllocation
  exact {
    closureHeap := fun _ _ _ held => held.1.closureHeap (by rw [enabled]; exact Bool.or_true _)
    codePointers := .directContext callee (eq ▸ pointers)
    applications := fun _ _ _ _ _ invoked => False.elim invoked
    resultsObjects := fun invoked => False.elim invoked }

/-- The full impure call refines the emitted function at any warm entry
world. Counts, placement, strings, schedules, tasks and code pointers
are supplied by the same model as the ordinary checked tables. -/
theorem runFile
    {layers : RouteLayers input.program (baseRuntime (MpzGhost.withMalloc initial heap).headed)
      (MpzGhost.withMalloc initial heap).headed true}
    (layout : file.Layout (table cls gives) value) (noTag : file.tag = none)
    (bodies : file.SelectedBodies (actions cls slots gives) bindings value
      (Source.Model.primsAt file.smallTags).applyClosure inline layers keep)
    (link : Linked input.program file.need)
    (registered : FixedTask.Registered slots initial)
    (contracts : ContractLayer.IncludesOf (entries cls slots gives)
      (baseRuntime (MpzGhost.withMalloc initial heap).headed) (MpzGhost.withMalloc initial heap).headed)
    (tables : ExternsUnit gives file.need baseRuntime input file.members file.excluded)
    (unused : definesAny FixedTask.unusedSymbols input.program = false)
    (map : HeaderFunctions true input.program baseRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    file.WarmRun value (baseRuntime (MpzGhost.withMalloc initial heap).headed)
      (source file cls slots value gives) (invariant slots file codes initial heap) fn d code := by
  have framed := MpzGhost.withMalloc_framed initial heap
  have rules := provides (codes := codes) (apply := (Source.Model.primsAt file.smallTags).applyClosure)
    framed layout link registered contracts
  have support : file.Supports codes initial heap
      (baseRuntime (MpzGhost.withMalloc initial heap).headed) gives
      (invariant slots file codes initial heap) := by
    refine ⟨FixedTask.step framed.headed, fun h => h.1, map.outside rfl, ?_,
      FixedTask.tableKeeps framed, FixedTask.arrays framed,
      FixedTask.tables framed link.scheduled unused⟩
    exact map.refines (FixedTask.tableKeeps framed)
      (FixedTask.step (ids := Program.GeneratedMainInlineHeader.identifiers.projection)
        framed.headed).decrement
  refine CheckedTable.File.runWith (layers := layers) layout
    (choice.extra layout support.outside) (choice.fresh layout)
    ?_ tables support (bodies.ready choice layout noTag support.outside rules)
    (partialApplications pointers) member body lookup
  exact CheckedTable.keepsInPlace ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _)
    (fun _ _ _ _ _ step => (actionFrame step).2.2)

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
