/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.MarkWalk
public import CertiLean.Source.Claim.ForeignOp
public import CertiLean.Source.Claim.RefCall

/-!
# Limits of publishing an initializer result

An effectful initializer can need an answer from the operating system before
allocating its result. Even after that step succeeds, a cold read must mark
its object. These are separate requirements of the source and memory walks.
-/

public section

namespace CertiLean.EndToEnd.CellPublication

open CertiLean.Runtime CertiLean.Source.Model

/-- A counted object has to supply the children of the first marking step.
An object that already has an uncounted header can skip that step. -/
theorem not_markCell {s t : State} {a : Address} {o : HeapObject}
    (found : s.heap a = some o) (counted : o.header.references ≠ .uncounted)
    (unsupported : o.payload.persistentChildren? = none) :
    ¬ MarkCell (.heap a) s t := by
  intro mark
  change MarkPersistentRun [.heap a] s [] t at mark
  cases mark with
  | tail first _ =>
    cases first with
    | persistent read known =>
      cases Option.some.inj (read.symm.trans found)
      exact counted known
    | mark read _ pushed =>
      cases Option.some.inj (read.symm.trans found)
      rw [unsupported] at pushed
      contradiction

/-- Making a reference, a delayed thunk or a forced thunk always produces
a counted result whose payload the persistent walk cannot visit. The heap
before the allocation may already contain the results of earlier effects. -/
theorem not_markCell_of_make {k : CellKind} {s t u : State} {vs : List Value} {r : Value}
    (nonTask : k ≠ .finished) (step : RefOp.Step (.make k) vs s t r) :
    ¬ MarkCell r t u := by
  obtain ⟨v, _, _, made⟩ := step
  have result : r = .heap s.next := congrArg Prod.snd made.symm
  have found : t.heap s.next = some (k.object v) := by
    have same : t = (s.allocate (k.object v)).1 := congrArg Prod.fst made.symm
    rw [same]
    exact Heap.insert_self ..
  rw [result]
  apply not_markCell found
  · simp [CellKind.object]
  · cases k <;> first | rfl | contradiction

/-- A source run requiring a foreign answer, such as the seed read of
`IO.stdGenRef`, cannot be supplied for every choice of answers. -/
theorem no_foreign_step (c : ForeignCall) (vs : List Value) (s t : State) (v : Value) :
    ¬ c.Step .none vs s t v := by
  rintro ⟨_, _, _, _, _, _, _, _, ⟨impossible, _⟩, _⟩
  exact impossible

section Memory

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- With a nonzero count, a reference or thunk header also prevents
the C memory walk from taking its first step. -/
theorem no_memory_mark {input : Clight.ProgramInput} {m m' : Memory.State}
    {b : Block} {n w : UInt32}
    (count : m.load .int32 b 0 = some (.int n)) (live : n ≠ 0)
    (header : m.load .int32 b 4 = some (.int w))
    (tag : (Memory.extractBitfield .i32 .unsigned 24 8 w).toNat = SpecialTag.thunk.encode ∨
      (Memory.extractBitfield .i32 .unsigned 24 8 w).toNat = SpecialTag.ref.encode) :
    ¬ MarkPersistentMemoryRun input [.pointer b Offset.zero] m [] m' := by
  intro run
  cases run with
  | tail first _ =>
    cases first <;> simp_all only [SpecialTag.encode, AtomTag, Option.some.injEq,
      CertiLean.CompCert.V318.Concrete.Value.int.injEq] <;> grind

end Memory

end CertiLean.EndToEnd.CellPublication
