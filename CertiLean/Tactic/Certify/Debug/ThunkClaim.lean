/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.Sleep

/-!
# The counted graph result without a supplied thunk

The certificate includes the ordinary linked-program result for all
certified callbacks. In the emitted file the compiler's own forwarding
thunk is certified independently, and every sleep duration has a real
source execution using that exact code.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

variable {input : Closing.Input}

/-- In addition to all original callback runs, each input duration has a
source run with the actual generated thunk. The callback needs no outside
proof of its code, return value or reference-count effects. -/
structure ThunkRuns (file : CheckedTable.File input) (member outer inner : Closing.Input) : Prop where
  programs : ProgramRuns file member
  callback : Thunk.Executes outer inner
  returns : Thunk.SleepReturns file member outer.declaration.name
  graph : ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface)
      (other : Name → Value), RouteRuntime input.program base .none [] →
    GraphRuns (codePointerMap input.program (input.resolved.context input.runtime) other)
      input.program
      (fun entry heap => model input.program gives base (MpzGhost.withMalloc entry heap).headed)
      (Thunk.primitives file outer.declaration.name gives)
      member.function member.declaration member.code

/-- Instantiating the base with the standard data and closure layers leaves
no runtime or closure proof to supply for this file. -/
theorem ThunkRuns.checkedGraph {file : CheckedTable.File input} {member outer inner : Closing.Input}
    (runs : ThunkRuns file member outer inner) (gives : Source.Model.ForeignAnswers)
    (other : Name → Value) :
    GraphRuns (codePointerMap input.program (input.resolved.context input.runtime) other)
      input.program
      (fun entry heap => model input.program gives (headerRouteBaseAt [] .none input.program)
        (MpzGhost.withMalloc entry heap).headed)
      (Thunk.primitives file outer.declaration.name gives)
      member.function member.declaration member.code :=
  runs.graph gives _ other (RouteRuntime.least [] .none input.program)

/-- In the empty initial world and all its caller graphs, the emitted C
function takes the millisecond argument alone and returns boxed unit.
The call site needs no premise about a source execution, cast, embedding
of arguments, runtime contracts or closure code. -/
theorem ThunkRuns.clight {file : CheckedTable.File input} {member outer inner : Closing.Input}
    (runs : ThunkRuns file member outer inner) (gives : Source.Model.ForeignAnswers)
    (other : Name → Value) :
    let program := input.program
    let codes := codePointerMap program (input.resolved.context input.runtime) other
    ∃ initial address first objects,
      Global.initialMemory program.input = some initial ∧
      GroundValueInitialWorld program [] [] [] initial address first objects ∧
      ∀ (digits : DigitTable) state,
        HeapGraph.Extended codes (GroundStatics.initialSourceOf first.sourceNext objects) state →
        ∃ allocation memory, allocation.digits = digits ∧
          HeapHeld .all codes True (fun _ => False) allocation state memory ∧
          ∀ (ms : UInt32) (world : SourceValue), world.IsObject →
            ∃ final : CertiLean.Runtime.State,
              final.next = state.next + 1 ∧ final.heap state.next = none ∧
              let rt := model program gives (headerRouteBaseAt [] .none program)
                (MpzGhost.withMalloc allocation state.heap).headed
              ∀ caller locals temps continuation temporary,
                ClightCallReturns program rt dispatcherIds (fun _ => False) (fun _ => False)
                  member.function [.int ms] caller locals temps continuation temporary
                  memory allocation (GeneratedValueType · member.declaration.type)
                  (Source.Model.leave state final) (.tagged 0) := by
  obtain ⟨initial, address, first, objects, start, ground, calls⟩ := runs.checkedGraph gives other
  refine ⟨initial, address, first, objects, start, ground, ?_⟩
  intro digits state graph
  obtain ⟨allocation, memory, same, held, call⟩ := calls digits state graph
  refine ⟨allocation, memory, same, held, ?_⟩
  intro ms world isObject
  obtain ⟨entry, final, target, erased, typed, bound, executed, next, freed⟩ :=
    runs.returns gives ms world isObject state
  refine ⟨final, next, freed, call _ entry _ final typed bound executed [.int ms] ?_ ?_⟩
  · rw [erased]
    exact .cons ⟨by constructor, by constructor⟩ .nil
  · rw [target]
    exact .cons rfl .nil

/-- The callback of a supplied sleep implementation is executable at every
admissible silent base, independently of any stored values in the file. -/
theorem Thunk.available (file : CheckedTable.File input) (outer inner : Closing.Input)
    (asked : List Contract.Entry) (callback : Thunk.Executes outer inner)
    (verified : HeaderRouteModuleCallRefines file.need outer.program (Thunk.members outer inner)
      outer.function outer.declaration outer.code .none false asked)
    (same : outer.program = input.program)
    (closures : file.need.closures = true)
    (lookup : outer.evaluation.lowered.definitions.lookup outer.identifier =
      some (.function (.internal outer.function)))
    (checked : Closing.builtCheck (input.resolved.context input.runtime) outer.declaration
      outer.identifier = true)
    (type : ClightSemantics.functionType outer.function =
      ClosureApplicationRuntimeLayer.calleeFunctionType outer.declaration.params.toList.length) :
    ∀ (base : MpzGhost → Runtime.Interface) (other : Name → Value),
      RouteRuntime input.program base .none asked →
        Callbacks file base
          (codePointerMap input.program (input.resolved.context input.runtime) other)
          (Thunk.calls outer.declaration.name) := by
  intro base other runtime
  let codes := codePointerMap input.program (input.resolved.context input.runtime) other
  have pointers : CodePointers outer.program (input.resolved.context input.runtime) codes := by
    rw [same]
    exact codePointers_codePointerMap _ _ _
  have target := Thunk.code pointers lookup checked type
  have ready : RouteRuntime outer.program base .none asked := by rw [same]; exact runtime
  have result := Thunk.callbacksAt verified callback target closures ready
  rw [same] at result
  exact result

/-- The lookup and type checks are over the same file that contains the
caller. Combine its graph proof with the separately verified C callback. -/
theorem thunkRuns (file : CheckedTable.File input) (member outer inner : Closing.Input)
    (programs : ProgramRuns file member)
    (callback : Thunk.Executes outer inner)
    (returns : Thunk.SleepReturns file member outer.declaration.name)
    (verified : HeaderRouteModuleCallRefines file.need outer.program (Thunk.members outer inner)
      outer.function outer.declaration outer.code)
    (same : outer.program = input.program)
    (closures : file.need.closures = true)
    (lookup : outer.evaluation.lowered.definitions.lookup outer.identifier =
      some (.function (.internal outer.function)))
    (checked : Closing.builtCheck (input.resolved.context input.runtime) outer.declaration
      outer.identifier = true)
    (type : ClightSemantics.functionType outer.function =
      ClosureApplicationRuntimeLayer.calleeFunctionType outer.declaration.params.toList.length) :
    ThunkRuns file member outer inner where
  programs := programs
  callback := callback
  returns := returns
  graph := by
    intro gives base other runtime
    apply programs.1 gives base other (Thunk.calls outer.declaration.name)
    exact Thunk.available file outer inner [] callback verified same closures lookup checked type
      base other runtime

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
