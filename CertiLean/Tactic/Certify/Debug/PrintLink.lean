/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.PrintFile
public import CertiLean.Tactic.Certify.CheckedTable.Runtime

/-!
# A debug wrapper and the actual stderr file in one program

The program may also contain the user's ToString and stream methods.
All callbacks use one code map. Only the checked debug and stream
declarations may provide the two runtime entry points used here.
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

/-- A common program, its required declarations and a shared code map.
The internal stderr export is preserved by the second inclusion. -/
structure Link (input io : Closing.Input) where
  whole : Clight.ProgramInput
  reader : whole.Contains input.whole
  stream : whole.Contains io.whole
  starts : ∃ memory, Global.initialMemory whole = some memory
  request : declaration ∈ whole.definitions
  getters : ∀ slots, StdStream.Linked (io.within whole stream starts).program slots
    (StdStream.enabled io.program)
  codes : Name → Value
  callerCode : CodePointers (input.within whole reader starts).program
    (input.resolved.context input.runtime) codes
  streamCode : CodePointers (io.within whole stream starts).program
    (io.resolved.context io.runtime) codes

variable {input io : Closing.Input} {file : CheckedTable.File input}
  {stderr : CheckedTable.File io}

namespace Link

/-- The two views of LP64 use the same checked program, down to its layouts. -/
theorem same (link : Link input io) (left : input.inlineClosure = true)
    (right : io.inlineClosure = true) :
    (io.within link.whole link.stream link.starts).program =
      (input.within link.whole link.reader link.starts).program := by
  unfold Closing.Input.program
  congr 1
  exact congrArg (fun flag => (Config.lp64WithFacts flag).composites) (right.trans left.symm)

/-- The ordinary method runtime with the thread's concrete stream slots. -/
noncomputable def base (link : Link input io) (gives : Source.Model.ForeignAnswers)
    (slots : StreamChannel → Block) :=
  CheckedTable.canonical (io.within link.whole link.stream link.starts).program
    gives (StdStream.entries slots)

/-- The same slot map and the chosen application depth govern every
execution of the stderr writer during this invocation. -/
noncomputable def output (link : Link input io) (gives : Source.Model.ForeignAnswers)
    (slots : StreamChannel → Block) (depth : Nat) :=
  nestedRouteBase (io.within link.whole link.stream link.starts).program
    (link.base gives slots) (depth + 1)

/-- The stream file can return to the debug reader with precisely the
reader's incoming heap requirements. -/
theorem writes (link : Link input io)
    (left : input.inlineClosure = true) (checked : Stderr stderr)
    (compatible : stderr.need = file.need) {gives : Source.Model.ForeignAnswers}
    {methods : SourceCalls} {depth : Nat} {slots : StreamChannel → Block}
    {roots : StreamChannel → SourceAddress} {initial : BlockAllocation}
    (callbacks : (stderr.inProgram link.stream link.starts).Callbacks emptyValue
      (link.base gives slots) link.codes methods depth)
    (placed : StdStream.Placed roots slots initial) (heap : CertiLean.Runtime.Heap) :
    Writes (write (stderr.inProgram link.stream link.starts) gives roots methods)
      (input.within link.whole link.reader link.starts).program
      (link.output gives slots depth (MpzGhost.withMalloc initial heap).headed)
      (WithCounts 0 ((file.inProgram link.reader link.starts).tie link.codes initial heap)) := by
  let i := io.within link.whole link.stream link.starts
  have ran := checked.writes (contains := link.stream) (starts := link.starts)
    (CheckedTable.canonical_ready i.program gives (StdStream.entries slots))
    (link.getters slots) link.streamCode callbacks placed heap
  change Writes _ i.program (link.output gives slots depth (MpzGhost.withMalloc initial heap).headed)
    (WithCounts 0 (RouteTie stderr.need link.codes (RouteStrings i.program)
      (MpzGhost.withMalloc initial heap).headed initial)) at ran
  rw [compatible, show i.program = _ from link.same left checked.checked.inline] at ran
  exact ran

end Link

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
