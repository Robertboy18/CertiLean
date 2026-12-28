/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.PrintWriter
public import CertiLean.Tactic.Certify.Debug.PrintDrop
public import CertiLean.Tactic.Certify.Debug.Host

/-!
# The concrete stderr call in a returning debug trace

The trace event identifies the exact incoming string pointer. It is a
request to the current stderr method. The method itself can be redirected
and the proof makes no claim about which device receives any bytes.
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

/-- The runtime export takes the string and the continuation by ownership. -/
def external : Clight.ExternalFunction :=
  ToClight.externalFunction LP64ClightContext.context "lean_dbg_trace"
    (ToClight.externalSignature [resultType, resultType] resultType Clight.defaultCallingConvention)

/-- The two-argument declaration in the translation unit. -/
def fundef : Clight.Fundef :=
  .external external [resultType, resultType] resultType Clight.defaultCallingConvention

/-- A stopped execution of the named IO export in this same program. -/
def Written (program : CheckedProgram) (runtime : Runtime.Interface)
    (message : Value) (memory : Memory.State) (result : Value) (later : Memory.State) : Prop :=
  ∃ fn : Clight.Function, ∃ traces,
    (LP64ClightContext.sourceIdentifier "lean_io_eprintln", .function (.internal fn)) ∈
      program.input.definitions ∧
    fn.parameters.map Prod.snd = [resultType] ∧ fn.returnType = resultType ∧
    fn.callingConvention = Clight.defaultCallingConvention ∧
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal fn) [message] .stop memory) traces
      (.returning result .stop later) ∧
    ∀ trace ∈ traces, trace = runtime.emptyTrace

/-- The call returns only after the assertion, the drop and the application.
The application uses the result of the drop as its starting memory. -/
def action (program : CheckedProgram) (runtime : Runtime.Interface) : Host.Operation Value :=
  fun callbacks op args memory event result later =>
    ∃ message thunk reply written released, op = external ∧ args = [message, thunk] ∧
      event = some message ∧ Written program runtime message memory reply written ∧
      TagZero written reply ∧ Contract.DecrementWord written reply released ∧
      callbacks.externalCall
        (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
        [thunk, .long (taggedWord 0)] released callbacks.emptyTrace result later

/-- The writer delivers a related IO result and preserves the enclosing
counted caller's world. -/
def Writes (writer : Writer) (program : CheckedProgram) (runtime : Runtime.Interface)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃message s t result⦄, writer message s t result →
    ∀ ⦃reserved a m v⦄, AllocationStateRelation ids reserved a s m →
      good a s m → (∀ b, reserved b → m.validBlock b) → a.ValueRelation message v →
        ∃ w out next, Written program runtime v m w out ∧
          StepsTo good ids reserved a m next t out ∧ next.ValueRelation result w

variable {input : Closing.Input} {file : CheckedTable.File input}
  {whole : Clight.ProgramInput} {contains : whole.Contains input.whole}
  {starts : ∃ memory, Global.initialMemory whole = some memory}
  {base : MpzGhost → Runtime.Interface} {codes : Name → Value}
  {gives : Source.Model.ForeignAnswers} {methods : SourceCalls} {depth : Nat}
  {slots : StreamChannel → Block} {roots : StreamChannel → SourceAddress}
  {initial : BlockAllocation}

local notation "linkedInput" => input.within whole contains starts
local notation "linkedFile" => file.inProgram contains starts

/-- The program's actual checked stderr function supplies the writer
obligation for every heap of this invocation. -/
theorem Stderr.writes (stderr : Stderr file)
    (runtime : RouteRuntime (linkedInput).program base (.tables gives) (StdStream.entries slots))
    (linked : StdStream.Linked (linkedInput).program slots (StdStream.enabled input.program))
    (pointers : CodePointers (linkedInput).program (input.resolved.context input.runtime) codes)
    (callbacks : (linkedFile).Callbacks emptyValue base codes methods depth)
    (placed : StdStream.Placed roots slots initial) (heap : CertiLean.Runtime.Heap) :
    Writes (write (linkedFile) gives roots methods) (linkedInput).program
      (nestedRouteBase (linkedInput).program base (depth + 1) (MpzGhost.withMalloc initial heap).headed)
      (WithCounts 0 ((linkedFile).tie codes initial heap)) := by
  intro message s t result written reserved a m v relation held valid related
  have run := stderr.run runtime linked pointers callbacks placed heap written
  have closures := held.2.closureHeap (by
    change (file.need.drops || file.need.closures) = true
    rw [stderr.closures, Bool.or_true])
  obtain ⟨w, out, next, traces, steps, silent, extension, frame, rel, counts, _, kept, reply⟩ :=
    run reserved a m [v] relation held.1 closures
      (fun _ member => (List.mem_singleton.mp member).symm ▸ held.2)
      valid (.cons related .nil)
  have found := (linkedInput).function_mem stderr.lookup
  rw [show (linkedInput).identifier = _ from stderr.symbol] at found
  exact ⟨w, out, next, ⟨input.function, traces, found, stderr.parameters, stderr.returns,
    stderr.convention, steps, silent⟩,
    ⟨extension, frame, rel, counts, kept _ List.mem_cons_self⟩, reply⟩

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
