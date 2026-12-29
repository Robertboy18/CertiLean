/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Concrete.ClosureCopy
public import CertiLean.Simulation.Concrete.Layers.ClosureApplication

/-! # The exclusive branch of `fix_args` in fixed-arity closure application

The caller supplies fewer arguments than the closure needs. The runtime
allocates a new closure, transfers the captured prefix, frees the old
closure, then fills the remaining requested slots. The callee does not run.
The extension here can be installed over the saturating application layer.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open CertiLean.CompCert.V318 CertiLean.EmitC

/-- Header fields and payload loaded from an exclusive closure with the
direct calling convention. All widths are bounded before using halfwords. -/
structure ExclusivePrefix (m : Memory.State) (old : Block) (callee : Value)
    (arity : Nat) (saved : List Value) : Prop where
  remaining : saved.length < arity
  direct : arity ≤ RuntimeHeaderClight.closureMaxArgs
  count : m.load .int32 old 0 = some (.int 1)
  tag : ClosureTagRead m old
  total : m.load .int16Unsigned old 16 = some (halfwordValue arity)
  captured : m.load .int16Unsigned old 18 = some (halfwordValue saved.length)
  code : m.load .int64 old 8 = some callee
  values : closureArgumentLoads m old 0 saved.length = some saved

/-- The copy and free are expressed in the order used by `fix_args` in
Lean 4.37's `src/runtime/apply.cpp`. Both the old and the new argument
lists are observed through actual memory operations. -/
def FixArgs (m : Memory.State) (closure : Value) (args : List Value)
    (result : Value) (done : Memory.State) : Prop :=
  ∃ old callee n saved allocated copied released,
    closure = .pointer old Offset.zero ∧
    ExclusivePrefix m old callee n saved ∧
    0 < args.length ∧ saved.length + args.length < n ∧
    closureAllocationMemory m callee n (saved.length + args.length) = some allocated ∧
    closureSetMemory m.nextBlock 0 saved allocated = some copied ∧
    copied.mallocFree old = some released ∧
    closureSetMemory m.nextBlock saved.length args released = some done ∧
    result = .pointer m.nextBlock Offset.zero

/-- The operational step is enabled for the external matching the actual
argument count. Its trace is empty. -/
def PrefixCall (base : Runtime.Interface) (external : Clight.ExternalFunction)
    (values : List Value) (m : Memory.State) (trace : base.Trace) (result : Value)
    (done : Memory.State) : Prop :=
  ∃ arity : ClosureApplicationHeaderClight.FixedArity, ∃ closure args,
    external = applyExternal LP64ClightContext.context arity ∧
    values = closure :: args ∧ args.length = arity.value ∧
    FixArgs m closure args result done ∧ trace = base.emptyTrace

/-- Add the exclusive proper-prefix cases to a chosen runtime. -/
def withPrefixes (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (PrefixCall base)

theorem prefix_external {base : Runtime.Interface} {m done : Memory.State}
    {closure result : Value} {args : List Value}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    (length : args.length = arity.value) (step : FixArgs m closure args result done) :
    (withPrefixes base).externalCall (applyExternal LP64ClightContext.context arity)
      (closure :: args) m base.emptyTrace result done :=
  Or.inr ⟨arity, closure, args, rfl, rfl, length, step, rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
