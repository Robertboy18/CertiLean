/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Concrete.ClosureInterleave
public import CertiLean.Simulation.Concrete.Layers.ClosurePrefix

/-! # The shared branch of `fix_args`

The source words come from the old closure's fixed argument slots. The
target loop writes each word into the fresh block and retains it before
continuing. Only after releasing the old reference does it write the
arguments supplied at this call site.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer

open CertiLean.CompCert.V318 CertiLean.EmitC

/-- Copy and increment each captured value in the order of the runtime
loop. Each `FixedIncrements` step here is a single `lean_inc`. -/
inductive CopyShared (fresh : Block) :
    Nat → List Value → Memory.State → Memory.State → Prop where
  | nil {i m} : CopyShared fresh i [] m m
  | cons {i v vs m stored retained done}
      (write : m.store .int64 fresh (closureArgumentOffset i) v = some stored)
      (retain : FixedIncrements stored [v] retained)
      (next : CopyShared fresh (i + 1) vs retained done) :
      CopyShared fresh i (v :: vs) m done

/-- Layout, contents and count observed in the shared input. -/
structure SharedPrefix (m : Memory.State) (old : Block) (callee : Value)
    (arity : Nat) (saved : List Value) : Prop where
  remaining : saved.length < arity
  direct : arity ≤ RuntimeHeaderClight.closureMaxArgs
  shared : ∃ count, m.load .int32 old 0 = some (.int count) ∧ count ≠ 1
  tag : ClosureTagRead m old
  total : m.load .int16Unsigned old 16 = some (halfwordValue arity)
  captured : m.load .int16Unsigned old 18 = some (halfwordValue saved.length)
  code : m.load .int64 old 8 = some callee
  values : closureArgumentLoads m old 0 saved.length = some saved

/-- The shared prefix operation, from the concrete input header to the
newly initialized block with the old and supplied arguments. -/
def FixSharedArgs (m : Memory.State) (closure : Value) (args : List Value)
    (result : Value) (done : Memory.State) : Prop :=
  ∃ old callee n saved allocated copied released,
    closure = .pointer old Offset.zero ∧
    SharedPrefix m old callee n saved ∧
    0 < args.length ∧ saved.length + args.length < n ∧
    closureAllocationMemory m callee n (saved.length + args.length) = some allocated ∧
    CopyShared m.nextBlock 0 saved allocated copied ∧
    DecRefRuntimeLayer.Release copied old released ∧
    closureSetMemory m.nextBlock saved.length args released = some done ∧
    result = .pointer m.nextBlock Offset.zero

/-- A shared prefix call of a fixed positive arity. -/
def SharedPrefixCall (base : Runtime.Interface) (external : Clight.ExternalFunction)
    (values : List Value) (m : Memory.State) (trace : base.Trace) (result : Value)
    (done : Memory.State) : Prop :=
  ∃ arity : ClosureApplicationHeaderClight.FixedArity, ∃ closure args,
    external = applyExternal LP64ClightContext.context arity ∧
    values = closure :: args ∧ args.length = arity.value ∧
    FixSharedArgs m closure args result done ∧ trace = base.emptyTrace

/-- Add shared proper prefixes to a runtime without changing its previous calls. -/
def withSharedPrefixes (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (SharedPrefixCall base)

end CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer
