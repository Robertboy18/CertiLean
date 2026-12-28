/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.IOReader

/-! # The two outcomes of a registered supplier

An error returns before the store, leaving the caller's slot alone.
Only a successful fresh reference supplies a reader graph. Neither case
requires an independent assumption about the caller's foreign answers.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The error constructor in the source heap. -/
def Failed (s : CertiLean.Runtime.State) (r : SourceAddress) : Prop :=
  ∃ o e, s.heap r = some o ∧ o.header.tag = 1 ∧ o.payload = .constructor [e] [] []

/-- The concrete reads which cause the guard to return the same result
without assigning the global, marking its payload, or dropping the result. -/
theorem Failed.read {s : CertiLean.Runtime.State} {r : SourceAddress}
    {ids : ProjectionHeaderClight.Identifiers} {reserve : Block → Prop}
    {w : BlockAllocation} {m : Memory.State}
    (failed : Failed s r) (held : AllocationStateRelation ids reserve w s m) :
    ∃ error, GeneratedMain.Representation.Result ids (.pointer (w.embedding r) Offset.zero)
        m (.error error) := by
  obtain ⟨o, e, lookup, tag, fields⟩ := failed
  have layout := (held.constructors r o _ _ _ lookup fields).layout
  obtain ⟨word, related, read⟩ := layout.objectFieldRead 0 e rfl
  have valid := held.sourceWellFormed.validObjects r o lookup
  unfold CertiLean.Runtime.HeapObject.Valid at valid
  rw [fields] at valid
  have isObject := valid.2.2.2.2.2 e List.mem_cons_self
  have guard := layout.tagRead
  rw [tag] at guard
  exact ⟨word, _, _, rfl, layout.validBlock, guard, read,
    related.canonicalFor_objectPointer isObject ids.objectType Clight.noAttr⟩

/-- The two supported source-result shapes. An interrupted, blocked,
or unanswered call is not a returned result. -/
def Observed (start : SourceAddress) (s : CertiLean.Runtime.State) (r : SourceAddress) : Prop :=
  Failed s r ∨ ∃ a b tag xs, Returned s r a b tag xs ∧ start ≤ b

/-- An aborting initializer only yields a readable error. A successful
one supplies the posted memory and the independently linked reader. -/
def Outcome (supplier : Closing.Input) (key : Name × String) (need : RouteNeeds)
    (codes : Name → Value) (r : SourceAddress) (readerCodes : Name → Value)
    (reader : Closing.Input) (plan : StaticPlan) (names : List (Name × String)) (after : AfterCells)
    (reserve : Block → Prop) (w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  (Failed s r ∧ ∃ error, GeneratedMain.Representation.Result dispatcherIds
    (.pointer (w.embedding r) Offset.zero) m (.error error)) ∨
  ∃ a b tag xs, Returned s r a b tag xs ∧
    Installed supplier.program key.2 need codes r a b tag xs reserve w s m ∧
    Prepared readerCodes reader plan names key after tag xs

/-- Apply the actual supplier and reader proofs to either kind of
returned IO result. The two linked files must agree on both the source
key and the emitted symbol. -/
theorem Registered.deliver {supplier reader : Closing.Input} {key : Name × String}
    {need : RouteNeeds} {codes readerCodes : Name → Value} {p : CertiLean.Runtime.Primitives}
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {s entry final : CertiLean.Runtime.State} {r : SourceAddress}
    {plan : StaticPlan} {names : List (Name × String)} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)} {access : Bool} {after : AfterCells}
    (known : Registered supplier key.1 key.2)
    (drops : need.drops = true)
    (runs : BuiltRuns need codes warm supplier.program runtime p supplier.function
      supplier.declaration supplier.code)
    (typed : ParametersTyped supplier.declaration.params.toList [.erased])
    (bound : bindParams (CertiLean.Runtime.model p) supplier.declaration.params.toList [.erased]
      (Source.Model.enter s) = some entry)
    (omitted : nonvoidEntries supplier.declaration.params.toList [CertiLean.Runtime.Value.erased] = [])
    (run : Exec (CertiLean.Runtime.model p) .empty entry supplier.code (.returned (.heap r) final))
    (observed : Observed s.next (Source.Model.leave s final) r)
    (read : LiveRoot.Runs readerCodes reader plan names key members pointers access after) :
    Registered supplier key.1 key.2 ∧
      CallRunsIn (fun reserve w s m =>
          BuiltMemory need codes supplier.program warm reserve w s m ∧
            Slot supplier.program.input key.2 reserve w m)
        (fun reserve w s m =>
          BuiltMemory need codes supplier.program warm reserve w s m ∧
            Outcome supplier key need codes r readerCodes reader plan names after reserve w s m)
        supplier.program runtime supplier.function (GeneratedValueType · supplier.declaration.type)
        [] s (Source.Model.leave s final) (.heap r) := by
  refine ⟨known, ?_⟩
  rcases observed with failed | ⟨a, b, tag, xs, shape, fresh⟩
  · have call := runs _ _ _ _ _ typed bound run
    rw [omitted] at call
    exact call.mono (fun before => before.1)
      (fun done => ⟨done, .inl ⟨failed, failed.read (done.1.relation dispatcherIds)⟩⟩)
  · have call := known.call drops runs typed bound omitted run shape fresh
    exact call.2.mono (fun before => before) (fun done =>
      ⟨done.1, .inr ⟨a, b, tag, xs, shape, done.2, (done.2.reader known shape read).2⟩⟩)

end CertiLean.EndToEnd.IOPublication
