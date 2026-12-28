/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Streams.Access
public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.StepsTo
public import CertiLean.Tactic.Certify.Route.Tie

/-!
# Counted reads of an existing stream

The runtime contract has one slot per stream in the calling thread. Each slot
contains a fixed C block, chosen independently of the call. The read takes no
C arguments and increments that block exactly once. The caller keeps its TLS
reference. The only change to the Lean heap is the increment.

`Placed` connects the runtime's bindings with the entry embedding. The ordinary
counted tie already carries extension of that embedding in `MpzTied`. The same
bindings therefore work through nested frames and subsequent allocations.
This is a scope with no rebinding of those slots by this thread.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.StdStream

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StreamChannel)

/-- The `io.cpp` getter on the calling thread. The emitted declaration is
`lean_object * f();` with no C parameters. -/
def entry (slots : StreamChannel → Block) (ch : StreamChannel) : Contract.Entry where
  spec := ⟨ch.symbol, [], RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  convention := ToClight.unprototypedCallingConvention
  rule _ args memory word later :=
    args = [] ∧ word = .pointer (slots ch) Offset.zero ∧ Contract.IncrementWord memory word later

/-- The getter has exactly one result and memory effect wherever its step exists. -/
instance entry_exact {slots : StreamChannel → Block} {ch : StreamChannel} :
    (entry slots ch).Exact := by
  refine Contract.Entry.Exact.of_one ?_
  rintro _ _ _ _ _ _ _ ⟨_, rfl, first⟩ ⟨_, rfl, second⟩
  exact ⟨rfl, first.functional second⟩

/-- All bindings are fixed before any call in this scope. -/
def entries (slots : StreamChannel → Block) : List Contract.Entry :=
  [entry slots .stdin, entry slots .stdout, entry slots .stderr]

/-- Each of the three runtime symbols is covered. -/
theorem mem_entries (slots : StreamChannel → Block) (ch : StreamChannel) :
    entry slots ch ∈ entries slots := by
  cases ch <;> simp [entries]

/-- The thread's slots hold the C pointers of the source roots at entry.
The roots need not be distinct. -/
def Placed (roots : StreamChannel → SourceAddress) (slots : StreamChannel → Block)
    (initial : BlockAllocation) : Prop :=
  ∀ ch, roots ch < initial.sourceNext ∧ slots ch = initial.embedding (roots ch)

variable {roots : StreamChannel → SourceAddress} {slots : StreamChannel → Block}
  {initial allocation : BlockAllocation} {ch : StreamChannel}

/-- For every selection of earlier source addresses, their images give a placement. -/
theorem placed (below : ∀ ch, roots ch < initial.sourceNext) :
    Placed roots (fun ch => initial.embedding (roots ch)) initial :=
  fun ch => ⟨below ch, rfl⟩

/-- The value in a slot stays related in every extending world. -/
theorem Placed.related (held : Placed roots slots initial)
    (ext : initial.Extends allocation) (ch : StreamChannel) :
    allocation.ValueRelation (.heap (roots ch)) (.pointer (slots ch) Offset.zero) := by
  obtain ⟨below, same⟩ := held ch
  exact BlockAllocation.ValueRelation.transport ext
    (EmbeddedValueRelation.heap_iff.mpr ⟨below, by rw [same]⟩)

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {args : List CertiLean.Runtime.Value}
  {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}

/-- The count update, returned pointer, frame and complete counted tie all
follow from the source read and the entry placement. -/
theorem refines (framed : ghost.Framed) (held : Placed roots slots initial)
    (step : StreamChannel.Step roots ch args state later result) :
    RuleRefines (WithCounts 0 (RouteTie need code strings ghost initial)) ids
      ((entry slots ch).rule ghost) (presentBy [true] args) state later result := by
  obtain ⟨world, rfl, rfl, inc⟩ := step
  intro reserved allocation memory words relation tied _ arguments
  change allocation.ArgumentsRelation [] words at arguments
  cases arguments
  have related := held.related tied.2.mpz.1 ch
  obtain ⟨out, steps, update⟩ := StepsTo.exists_increment
    (RouteTie.step (projectionIds := ids) framed).increment relation tied related inc
  exact ⟨_, allocation, out, ⟨rfl, rfl, update.runs⟩, steps, related⟩

/-- The actual external declaration runs on the erased argument list for
every runtime satisfying the three named contracts. -/
theorem run {program : CheckedProgram} {runtime : Runtime.Interface}
    (framed : ghost.Framed) (held : Placed roots slots initial)
    (contracts : ContractLayer.IncludesOf (entries slots) runtime ghost)
    {typed : CertiLean.Runtime.Value → Prop}
    (step : StreamChannel.Step roots ch args state later result) (type : typed result) :
    FundefCallRunAt (WithCounts 0 (RouteTie need code strings ghost initial)) program runtime ids
      (entry slots ch).fundef [] typed (presentBy [true] args) state later result :=
  ((refines framed held step).externalCallRunAt contracts
    (mem_entries slots ch) type).fundefCallRunAt _ _

end CertiLean.CompCert.V318.Concrete.Runtime.StdStream
