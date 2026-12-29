/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Layers.ClosurePrefix

/-! # The direct oversaturated application rule

Lean 4.37 calls `curry` before releasing the closure in `apply_oversat`.
For a positive number of extra arguments below the direct arity limit,
`lean_apply_n` dispatches to the corresponding fixed-arity entry point.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open CertiLean.CompCert.V318 CertiLean.EmitC

/-- The internal function is looked up in the actual program, with the
calling convention of the supplied argument list, and runs silently. -/
def DirectRun (program : CheckedProgram) (base : Runtime.Interface)
    (callee : Value) (args : List Value) (m : Memory.State)
    (result : Value) (returned : Memory.State) : Prop :=
  ∃ function traces,
    (clightModel program base).findFunction callee = some (.internal function) ∧
    ClightSemantics.functionType function = calleeFunctionType args.length ∧
    ClightSemantics.Steps (clightModel program base)
      (ClightSemantics.FunctionEntry1 (clightModel program base) (allocator program base))
      (.calling (.internal function) args .stop m) traces (.returning result .stop returned) ∧
    ∀ trace ∈ traces, trace = base.emptyTrace

/-- The first call takes exactly the arguments needed. The exclusive and
shared branches release the old closure in the returned memory. -/
inductive HeldRun (program : CheckedProgram) (base : Runtime.Interface) :
    Value → List Value → Memory.State → Value → Memory.State → Prop where
  | exclusive {old : Block} {callee next : Value} {saved first : List Value}
      {m returned released : Memory.State}
      (input : ExclusivePrefix m old callee (saved.length + first.length) saved)
      (call : DirectRun program base callee (saved ++ first) m next returned)
      (free : returned.mallocFree old = some released) :
      HeldRun program base (.pointer old Offset.zero) first m next released
  | shared {old : Block} {callee next : Value} {saved first : List Value}
      {m entered returned released : Memory.State} {count : UInt32}
      (positive : 0 < first.length)
      (direct : saved.length + first.length ≤ RuntimeHeaderClight.closureMaxArgs)
      (rc : m.load .int32 old 0 = some (.int count)) (many : count ≠ 1)
      (tag : ClosureTagRead m old)
      (total : m.load .int16Unsigned old 16 = some (halfwordValue (saved.length + first.length)))
      (fixed : m.load .int16Unsigned old 18 = some (halfwordValue saved.length))
      (loads : closureArgumentLoads m old 0 saved.length = some saved)
      (increments : FixedIncrements m saved entered)
      (read : entered.load .int64 old 8 = some callee)
      (call : DirectRun program base callee (saved ++ first) entered next returned)
      (release : DecRefRuntimeLayer.Release returned old released) :
      HeldRun program base (.pointer old Offset.zero) first m next released

/-- One step in a chain of oversaturated applications. The recursive
application uses a preceding runtime layer and strictly fewer arguments. -/
inductive OverCall (program : CheckedProgram) (base prior : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      prior.Trace → Value → Memory.State → Prop where
  | apply {arity remaining : ClosureApplicationHeaderClight.FixedArity}
      {closure next result : Value} {first rest : List Value} {m released done : Memory.State}
      (length : (first ++ rest).length = arity.value)
      (positive : 0 < first.length)
      (tail : rest.length = remaining.value)
      (held : HeldRun program base closure first m next released)
      (resume : prior.externalCall (applyExternal LP64ClightContext.context remaining)
        (next :: rest) released prior.emptyTrace result done) :
      OverCall program base prior (applyExternal LP64ClightContext.context arity)
        (closure :: (first ++ rest)) m prior.emptyTrace result done

/-- Add calls with a proper excess of arguments over any previous layer. -/
def withOverApplications (program : CheckedProgram) (base prior : Runtime.Interface) :
    Runtime.Interface :=
  externalUnion prior (OverCall program base prior)

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
