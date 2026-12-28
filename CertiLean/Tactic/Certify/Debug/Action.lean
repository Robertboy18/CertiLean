/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.CheckedTable.Applications
import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Host actions followed by a thunk

Lean 4.37.0, runtime/object.cpp:2941–2945 and 2954–2957, calls
`sleep_for(milliseconds(ms))` or `print_backtrace(false)` before applying
the given closure to boxed unit. The external boundary here is one
returning host operation on a thread whose Lean heap it leaves alone.
The event records its request, independently of actual elapsed time,
platform support, stack contents or the bytes written by the host.

The source step runs the same thunk as the ordinary closure model.
The target action carries the actual argument, then requires the real
one-argument application at the incoming memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

/-- Runtime operations with a host action and a single thunk. -/
inductive Op where
  | stack
  | sleep
  deriving DecidableEq

/-- Requests crossing the host boundary. The stack request always has
`force_stderr = false`. Sleep units are milliseconds. -/
inductive Event where
  | printBacktrace
  | sleepFor (ms : UInt32)
  deriving DecidableEq

/-- The runtime operation that requests this event. -/
def Event.op : Event → Op
  | .printBacktrace => .stack
  | .sleepFor _ => .sleep

/-- Source arguments include the erased type parameter. -/
def Event.sourceArgs (event : Event) (erased thunk : SourceValue) : List SourceValue :=
  match event with
  | .printBacktrace => [erased, thunk]
  | .sleepFor ms => [erased, .scalar (.uint32 ms), thunk]

/-- The C arguments still contain the full unsigned millisecond count. -/
def Event.arguments (event : Event) (thunk : Value) : List Value :=
  match event with
  | .printBacktrace => [thunk]
  | .sleepFor ms => [.int ms, thunk]

/-- The externally implemented declarations of `Init.Util`. -/
def Op.name : Op → Name
  | .stack => ``dbgStackTrace
  | .sleep => ``dbgSleep

/-- Runtime symbols from `Init.Util`. -/
def Op.symbol : Op → String
  | .stack => "lean_dbg_stack_trace"
  | .sleep => "lean_dbg_sleep"

/-- Only the type parameter disappears on the C side. -/
def Op.dropped : Op → List Bool
  | .stack => [true, false]
  | .sleep => [true, false, false]

/-- C parameter types as lowered on LP64. -/
def Op.parameters : Op → List Clight.CType
  | .stack => [RuntimeHeaderClight.objectPointerType LP64ClightContext.context]
  | .sleep => [RuntimeHeaderClight.uint32Type,
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context]

/-- Both functions return the object obtained from the thunk. -/
def resultType := RuntimeHeaderClight.objectPointerType LP64ClightContext.context

/-- The host procedure called by the Clight external declaration. -/
def Op.external (op : Op) : Clight.ExternalFunction :=
  ToClight.externalFunction LP64ClightContext.context op.symbol
    (ToClight.externalSignature op.parameters resultType Clight.defaultCallingConvention)

/-- The complete emitted prototype. -/
def Op.fundef (op : Op) : Clight.Fundef :=
  .external op.external op.parameters resultType Clight.defaultCallingConvention

/-- A source call returns through its supplied closure in the unchanged
incoming state. Application itself can change the heap. -/
def Step (apply : CheckedTable.Application) (op : Op) (args : List SourceValue)
    (state later : CertiLean.Runtime.State) (result : SourceValue) : Prop :=
  ∃ event : Event, ∃ erased thunk, event.op = op ∧ args = event.sourceArgs erased thunk ∧
    apply thunk [.tagged 0] state later result

/-- The declarations remain distinct even if callbacks coincide. -/
theorem name_inj {x y : Op} (eq : x.name = y.name) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd eq (by decide +kernel)

/-- Supply the same application relation as the ordinary call sites. -/
def table (apply : CheckedTable.Application) : Source.Model.CallTable Op where
  name := Op.name
  symbol := Op.symbol
  dropped := Op.dropped
  Step := Step apply
  name_inj := name_inj

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The table is disjoint from the standard primitives and extern tables. -/
theorem outside (op : Op) :
    op.name ∉ Source.primNames ∧ op.name ∉ CertiLean.Runtime.Primitives.tableNames := by
  cases op <;> decide +kernel

/-- The only modeled state change is the ordinary closure application. -/
theorem keepsInPlace {p : CertiLean.Runtime.Primitives} (safe : p.KeepsInPlace) :
    (p.withTable (table p.applyClosure)).KeepsInPlace := by
  have change {name args state later result}
      (call : (table p.applyClosure).Call name args state later result) :
      state.KeepsCounted later ∧ state.KeepsConstructors later := by
    obtain ⟨_, _, _, _, _, _, _, applied⟩ := call
    exact ⟨safe.counted.applyClosure applied, safe.constructors.applyClosure applied⟩
  exact ⟨{ safe.counted with
    call := fun called => called.elim safe.counted.call (fun call => (change call).1) },
    { safe.constructors with
    call := fun called => called.elim safe.constructors.call (fun call => (change call).2) }⟩

/-- One observable host request, followed by `lean_apply_1(fn, lean_box(0))`.
A failed or diverging host call has no result under this returning-call rule. -/
def Action (callbacks : Runtime.Interface) (external : Clight.ExternalFunction)
    (args : List Value) (memory : Memory.State) (trace : Option Event)
    (result : Value) (later : Memory.State) : Prop :=
  ∃ event : Event, ∃ thunk, external = event.op.external ∧ args = event.arguments thunk ∧
    trace = some event ∧
    callbacks.externalCall (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
      [thunk, .long (taggedWord 0)] memory callbacks.emptyTrace result later

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
