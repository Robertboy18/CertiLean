/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Action
public import CertiLean.Tactic.Certify.Debug.PrintSource
public import CertiLean.Tactic.Certify.Streams.Programs

/-!
# Calling the emitted stderr export

Recover a stopped execution of the actual `lean_io_eprintln` function
from its stream certificate. Its caller may already have local blocks.
Neither the stream operation nor the IO result is replaced by a fresh
foreign value.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Print

open CertiLean.Source.Model (StreamChannel)

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers.projection

/-- The specialized export and its method-bearing file. -/
structure Stderr {input : Closing.Input} (file : CheckedTable.File input) : Prop where
  checked : StdStream.Certified file (StdStream.enabled input.program)
  found : input ∈ file.members
  name : input.declaration.name = Name.num `_private.Init.System.IO 0 ++ `IO.eprintlnAux
  symbol : input.identifier = LP64ClightContext.sourceIdentifier "lean_io_eprintln"
  lookup : input.evaluation.lowered.definitions.lookup input.identifier =
    some (.function (.internal input.function))
  parameters : input.function.parameters.map Prod.snd = [resultType]
  returns : input.function.returnType = resultType
  convention : input.function.callingConvention = Clight.defaultCallingConvention
  present : ∀ message, nonvoidEntries input.declaration.params.toList (arguments message) = [message]
  statics : file.module.statics = []
  cells : file.module.cells = []
  closures : file.need.closures = true

variable {input : Closing.Input} {file : CheckedTable.File input}
  {whole : Clight.ProgramInput} {contains : whole.Contains input.whole}
  {starts : ∃ memory, Global.initialMemory whole = some memory}
  {base : MpzGhost → Runtime.Interface} {codes : Name → Value}
  {gives : Source.Model.ForeignAnswers} {methods : SourceCalls} {depth : Nat}
  {slots : StreamChannel → Block} {roots : StreamChannel → SourceAddress}
  {initial : BlockAllocation} {message result : SourceValue}
  {state later : CertiLean.Runtime.State}

local notation "linkedInput" => input.within whole contains starts
local notation "linkedFile" => file.inProgram contains starts

/-- The single object argument is canonical at the export's parameter type. -/
private theorem casted (stderr : Stderr file) (valid : message.IsObject)
    {allocation : BlockAllocation} {memory : Memory.State} {values : List Value}
    (related : allocation.ArgumentsRelation [message] values)
    (program : CheckedProgram) (runtime : Runtime.Interface) :
    ArgumentsCasted program runtime memory (input.function.parameters.map Prod.snd) values := by
  rw [stderr.parameters]
  cases related with
  | cons head tail =>
    cases tail
    have type := Direct.ofImpureType_of_isObjectType ImpureType.object rfl
    exact .cons (Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory)
      ((GeneratedValueType.of_isObject valid type).canonicalFor type
        (RuntimeHeaderClight.ofType_leanObjectPointer _) head.representation)) .nil

/-- No warm-memory premise remains for the reader of this file. -/
private theorem warm (stderr : Stderr file) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) :
    (linkedFile).warm emptyValue reserved allocation memory := by
  change Closing.TablesWarm file.members whole file.module.statics (linkedFile).module.cells
    emptyValue reserved allocation memory
  rw [stderr.statics, file.cells contains starts, stderr.cells]
  exact ⟨fun _ _ => StaticValues.placed_nil _ _ _ _ _, OnceStatics.warm_nil _ _ _ _ _⟩

/-- A successful source call to this checked member returns at the stop
continuation, with counts, closures and the original caller tie preserved. -/
theorem Stderr.run (stderr : Stderr file)
    (runtime : RouteRuntime (linkedInput).program base (.tables gives) (StdStream.entries slots))
    (linked : StdStream.Linked (linkedInput).program slots (StdStream.enabled input.program))
    (pointers : CodePointers (linkedInput).program (input.resolved.context input.runtime) codes)
    (callbacks : (linkedFile).Callbacks emptyValue base codes methods depth)
    (placed : StdStream.Placed roots slots initial) (heap : CertiLean.Runtime.Heap)
    (printed : write (linkedFile) gives roots methods message state later result) :
    CountedStoppedCallRunWith (linkedInput).program
      (nestedRouteBase (linkedInput).program base (depth + 1) (MpzGhost.withMalloc initial heap).headed)
      ids codes input.function 0 [(linkedFile).tie codes initial heap] [message] state later result := by
  obtain ⟨bound, final, valid, typed, assigned, executed, rfl⟩ := printed
  have ran := stderr.checked.runAt stderr.found trivial runtime linked pointers callbacks roots initial
    placed heap (arguments message) state bound result final typed assigned executed
  rw [stderr.present] at ran
  refine ClightCallRunAt.stoppedWith (good := WithCounts 0 ((linkedFile).tie codes initial heap))
    (resultTyped := fun v => GeneratedValueType v input.declaration.type)
    (nestedRouteBase_silent runtime.silent _ _)
    (fun related => casted stderr valid related _ _) ?_ ?_
  · intro allocation s m
    constructor
    · rintro ⟨counts, held⟩
      refine ⟨counts, held.closureHeap ?_, ?_⟩
      · change (file.need.drops || file.need.closures) = true
        rw [stderr.closures, Bool.or_true]
      · intro _ member
        obtain rfl := List.mem_singleton.mp member
        exact held
    · exact fun kept => ⟨kept.1, kept.2.2 _ List.mem_cons_self⟩
  · intro reserved a m words caller locals temps cont temp rel held live
    exact ran reserved a m words caller locals temps cont temp rel held live
      (warm stderr reserved a m)

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
