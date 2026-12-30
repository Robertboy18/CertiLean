/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Verified
public import CertiLean.Tactic.Certify.CheckedTable.CallbackSteps
public import CertiLean.Tactic.Certify.CheckedTable.Runtime
public import CertiLean.Tactic.Certify.Route.Closures

/-!
# Calls through closure pointers in a process collector

A closure can invoke another process helper while the caller owns task
slots. Use the caller's actual registered blocks and preserve their
physical contents across that invocation, including the callee's own
nested calls. The file provides the bodies for its partial applications.
Only calls outside that list need separate execution proofs.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.EndToEnd.Closing
open CertiLean.Source.Model (ForeignAnswers)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input member : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {cls : Classes} {slots : Slots} {gives : ForeignAnswers}
  {initial : BlockAllocation} {heap : CertiLean.Runtime.Heap} {codes : Name → Value}
  {base : MpzGhost → Runtime.Interface} {strings : Prop} {ordinary : List Contract.Entry}
  {built : List Name} {depth : Nat}

/-- External callbacks return objects and preserve placement, the warm
caller frame and the registered task slots at the given call depth. -/
structure Callbacks (file : CheckedTable.File input) (slots : Slots)
    (value : Name → SourceValue) (base : MpzGhost → Runtime.Interface)
    (codes : Name → Value) (built : List Name) (strings : Prop)
    (call : SourceCalls) (depth : Nat) : Prop where
  keeps : CertiLean.Runtime.KeepInPlace call
  objects : ∀ {name args s t v}, call name args s t v → v.IsObject
  runs : ∀ entry heap, FixedTask.Registered slots entry →
    CalleesRunWithin input.program
      (nestedRouteBase input.program base depth (MpzGhost.withMalloc entry heap).headed)
      ids codes (fun n args s t r => n ∉ built ∧ call n args s t r)
      (invariant slots file codes entry heap strings) (file.warm value)

/-- No external callback obligations arise for a computation using
only the file's checked closures, regardless of the chosen task map. -/
theorem Callbacks.empty :
    Callbacks file slots value base codes built strings (fun _ _ _ _ _ => False) depth where
  keeps := fun _ _ _ _ _ impossible => impossible.elim
  objects := fun impossible => impossible.elim
  runs := fun _ _ _ _ _ _ _ _ impossible => impossible.2.elim

/-- Each selected body uses only the prototypes present in this file.
The check allows arbitrary application primitives. The call proof below
must establish the corresponding semantic obligations. -/
structure Checked (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (strings : Prop) : Prop where
  inline : input.inlineClosure = true
  layout : ∀ cls gives value, file.TypedCells value → file.Layout (table cls gives) value
  linked : LinkedAt input.program file.need strings (present input.program)
  unused : definesAny (AtBlocks.Preserved.unusedSymbols AtBlocks.Preserved.remaining)
    input.program = false
  maps : ∀ cls slots gives (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives)
      (ordinary ++ entries cls slots gives) →
    ExternsUnit gives file.need base input file.members file.excluded ∧
      HeaderFunctions true input.program base
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
  found : member ∈ file.members
  lookup : file.functions member.declaration.name = some member.function
  applied : ∀ cls slots gives value (apply : CheckedTable.Application)
      {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.SelectedBodies (actions cls slots gives)
      (bindingsFor (present input.program)) value apply inline layers keep

/-- The string invariant can be discharged by the program's own
declarations when working from initialized memory. -/
theorem Checked.forStrings (v : Checked file member ordinary True)
    (read : RouteStrings input.program) :
    Checked file member ordinary (RouteStrings input.program) :=
  { v with linked := { v.linked with reads := { v.linked.reads with reads := read } } }

/-- Common run rule for all checked process calls. The selected binding
is checked both in the witness and against its real C declaration. -/
theorem Checked.runMember (v : Checked file member ordinary strings)
    {apply : CheckedTable.Application}
    (typed : file.TypedCells value)
    (ready : RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives))
    (registered : FixedTask.Registered slots initial)
    (safe : (file.source (actions cls slots gives) value apply gives).KeepsInPlace)
    (apps : file.ApplicationsAt value (base (MpzGhost.withMalloc initial heap).headed)
      apply codes (invariant slots file codes initial heap strings))
    {decl : Decl .impure} {fn : Clight.Function} {body : Code .impure}
    (found : decl ∈ file.declarations) (isCode : decl.value = .code body)
    (lookup : file.functions decl.name = some fn) :
    file.WarmRun value (base (MpzGhost.withMalloc initial heap).headed)
      (file.source (actions cls slots gives) value apply gives)
      (invariant slots file codes initial heap strings) fn decl body := by
  have contracts := ready.part (List.subset_append_right ordinary (entries cls slots gives))
  obtain ⟨tables, map⟩ := v.maps cls slots gives _ ready
  have checked := v.applied cls slots gives value apply
    (ready.layers (MpzGhost.withMalloc initial heap).headed)
  have layout := v.layout cls gives value typed
  refine runWithApplications layout (choice.presented layout _) checked v.linked
    registered (contracts _) tables ?_ map safe apps found isCode lookup
  exact (FixedTask.preserved (FixedTask.selected slots initial)).extendedTables
    (MpzGhost.withMalloc_framed initial heap) v.linked.scheduled (fun _ h => h) v.unused

/-- For a first-order file there are no closure invocations to justify.
Partial applications still use the true code-pointer map. -/
theorem Checked.reader (v : Checked file member ordinary strings) :
    Reader file member ordinary strings where
  scheduled := v.linked.scheduled
  run := by
    intro value slots initial gives cls base codes typed registered ready pointers heap
    refine v.runMember (apply := (Source.Model.primsAt file.smallTags).applyClosure)
      typed ready registered ?_ (partialApplications pointers)
      (List.mem_map_of_mem (f := Closing.Input.declaration) v.found) ?_ v.lookup
    · exact CheckedTable.keepsInPlace ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _)
        (fun _ _ _ _ _ action => (actionFrame action).2.2)
    · have checked := v.applied cls slots gives value (Source.Model.primsAt file.smallTags).applyClosure
        (ready.layers (MpzGhost.withMalloc initial heap).headed)
      obtain ⟨callee, same, _⟩ := checked member v.found
      unfold Closing.Input.code
      rw [← same, callee.value]

/-- A file invoking closures also checks the C calling convention
and code pointer of each locally built function. -/
structure WithCallbacks (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (built : List Name) (strings : Prop) : Prop
    extends Checked file member ordinary strings where
  enabled : file.need.closures = true
  checked : ∀ codes, CodePointers input.program (input.resolved.context input.runtime) codes →
    BuiltCode input.program Runtime.Interface.empty file.functions file.declarations codes built

/-- Each checked member runs at the next closure depth. The same task
registration and heap invariant apply to every nested callback. -/
theorem WithCallbacks.usingCalls (v : WithCallbacks file member ordinary built strings)
    (typed : file.TypedCells value)
    (ready : RouteRuntime input.program base (.tables gives) (ordinary ++ entries cls slots gives))
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (registered : FixedTask.Registered slots initial)
    {applied : SourceCalls} (keeps : CertiLean.Runtime.KeepInPlace applied)
    (objects : ∀ ⦃n xs x y v⦄, applied n xs x y v → v.IsObject)
    (runs : CalleesRunWithin input.program
      (nestedRouteBase input.program base depth (MpzGhost.withMalloc initial heap).headed)
      ids codes applied (invariant slots file codes initial heap strings) (file.warm value))
    {decl : Decl .impure} {fn : Clight.Function} {body : Code .impure}
    (found : decl ∈ file.declarations) (isCode : decl.value = .code body)
    (lookup : file.functions decl.name = some fn) :
    file.WarmRun value
      (nestedRouteBase input.program base (depth + 1) (MpzGhost.withMalloc initial heap).headed)
      ((source file cls slots value gives).withApplyClosure (MatchedApplyClosure applied))
      (invariant slots file codes initial heap strings) fn decl body := by
  have rt := CheckedTable.nested ready (depth + 1)
  have step := FixedTask.step (need := file.need) (code := codes) (initial := initial)
    (strings := strings) (focus := FixedTask.selected slots initial) («ids» := ids)
    (MpzGhost.withMalloc_framed initial heap).headed
  refine v.runMember (apply := MatchedApplyClosure applied) typed rt registered
    ?_ ?_ found isCode lookup
  · exact CheckedTable.keepsInPlace
      (((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _).withApplyClosure keeps)
      (fun _ _ _ _ _ action => (actionFrame action).2.2)
  · exact CheckedTable.File.ApplicationsAt.ofCalleesWithin step
      (fun enabled _ _ _ held => held.1.closureHeap (by rw [enabled]; exact Bool.or_true _))
      keeps objects runs pointers (fun fact => fact)

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
