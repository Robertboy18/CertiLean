/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Run
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Reached

/-!
# The stream file at reached caller memories

A certificate checks the actual declarations and bodies at the file's
symbols and in every linked program. The program can thus contain the
implementation of a stream's methods and the other callbacks. A linked
program still needs the selected getters at their checked prototypes:
they are external declarations, and a general linker can replace them.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

open CertiLean CertiLean.EndToEnd

/-- Pure file facts, independent of the runtime slots, heap, callbacks,
external answers and initial caller memory. The value domain is unrestricted
for files without cells. Other files require the types of the cached values. -/
structure Certified {input : Closing.Input} (file : CheckedTable.File input)
    (used : StreamChannel → Bool) (domain : (Name → SourceValue) → Prop := fun _ => True) : Prop where
  inline : input.inlineClosure = true
  internal : file.functions = Closing.moduleFunctions file.members
  layout : ∀ roots value, domain value → file.Layout (StreamChannel.table roots) value
  tables : Closing.Input.TablesFile file.need input file.members file.excluded
  linked : ∀ slots, Linked input.program slots used
  bodies : ∀ {whole : Clight.ProgramInput} (contains : whole.Contains input.whole)
      (starts : ∃ memory, Global.initialMemory whole = some memory)
      roots slots value apply {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers (input.within whole contains starts).program target ghost true),
    (file.inProgram contains starts).Bodies (StreamChannel.table roots) (bindings slots used)
      value apply inline layers

variable {input : Closing.Input} {file : CheckedTable.File input} {used : StreamChannel → Bool}
  {value : Name → SourceValue} {gives : Source.Model.ForeignAnswers}
  {roots : StreamChannel → SourceAddress} {slots : StreamChannel → Block}
  {whole : Clight.ProgramInput} {contains : whole.Contains input.whole}
  {starts : ∃ memory, Global.initialMemory whole = some memory}
  {codes : Name → Value} {baseRuntime : MpzGhost → Runtime.Interface}
  {calls : SourceCalls} {depth : Nat} {member : Closing.Input}

local notation "linkedInput" => input.within whole contains starts
local notation "linkedFile" => file.inProgram contains starts

/-- The counted function run inside a linked program, at the actual
placement, entry heap and nesting depth of a caller. -/
theorem Certified.runAt {domain} (checked : Certified file used domain)
    (found : member ∈ file.members) (typed : domain value)
    (runtime : RouteRuntime (linkedInput).program baseRuntime (.tables gives) (entries slots))
    (linked : Linked (linkedInput).program slots used)
    (pointers : CodePointers (linkedInput).program (input.resolved.context input.runtime) codes)
    (callbacks : (linkedFile).Callbacks value baseRuntime codes calls depth)
    (roots : StreamChannel → SourceAddress) (initial : BlockAllocation)
    (placed : Placed roots slots initial) (heap : CertiLean.Runtime.Heap) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need
        (nestedRouteBase (linkedInput).program baseRuntime (depth + 1))
        ((linkedFile).source (StreamChannel.table roots) value (MatchedApplyClosure calls) gives)
        ((linkedFile).warm value) (linkedInput).program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations member.function member.declaration member.code
        (RouteStrings (linkedInput).program) initial heap args s bound result final := by
  have original := checked.layout roots value typed
  have layout := original.inProgram contains starts
  have tables := checked.tables.unit (.refl _) contains starts (runtime.tables rfl)
    (runtime.arrays rfl)
  have bodies := @checked.bodies whole contains starts roots slots value (MatchedApplyClosure calls)
  exact runMember (input := linkedInput) (file := linkedFile) (inline := checked.inline)
    (roots := roots) (slots := slots) (used := used) (value := value) (heap := heap)
    layout checked.internal
    (fun layers => bodies layers) runtime tables.defined tables.outside pointers
    callbacks placed linked
    (List.mem_map_of_mem (f := Closing.Input.declaration) found)
    ((bodies (runtime.layers (MpzGhost.withMalloc initial heap).headed)).code found)
    (original.lookup checked.internal found)

/-- The reached-memory conclusion for an actual member of the file. The
caller provides warm closed terms, the concrete slot placement, and any
required scalar areas. All the rest of the memory invariant comes from
the standard construction history. -/
theorem Certified.reached (checked : Certified file used) (found : member ∈ file.members)
    (runtime : RouteRuntime (linkedInput).program baseRuntime (.tables gives) (entries slots))
    (linked : Linked (linkedInput).program slots used)
    (pointers : CodePointers (linkedInput).program (input.resolved.context input.runtime) codes)
    (callbacks : (linkedFile).Callbacks value baseRuntime codes calls depth)
    {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (premise : ReachedPremise file.need ((linkedFile).warm value) held)
    (roots : StreamChannel → SourceAddress) :
    CountedStaticReachedRunsAt codes (linkedInput).program
      (fun entry heap => nestedRouteBase (linkedInput).program baseRuntime (depth + 1)
        (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (((linkedFile).source (StreamChannel.table roots) value
        (MatchedApplyClosure calls) gives).closeCallsAt file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved allocation memory => held s reserved allocation memory ∧
        Placed roots slots allocation)
      member.function member.declaration member.code := by
  exact CheckedTable.File.reached (file := linkedFile)
    (T := StreamChannel.table roots) (apply := MatchedApplyClosure calls)
    (baseRuntime := nestedRouteBase (linkedInput).program baseRuntime (depth + 1))
    (d := member.declaration) (fn := member.function) (code := member.code)
    (codes := codes) (gives := gives) premise (Placed roots slots)
    (checked.runAt found trivial runtime linked pointers callbacks roots)

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
