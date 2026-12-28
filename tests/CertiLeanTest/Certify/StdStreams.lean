/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Streams.MethodGraphs
import CertiLean.Tactic.Axioms

/-! # Same-thread stream getter tests -/

namespace CertiLeanTest.Certify.StdStreams

open CertiLean.Source.Model
open CertiLean.Runtime (Address Value State HeapObject Increment)
open CertiLean.CompCert.V318.Concrete (Block Offset)
open CertiLean.CompCert.V318.Concrete.Runtime (MpzGhost)
open CertiLean.CompCert.V318.Concrete.Runtime.StdStream

variable {roots : StreamChannel → Address} {ch : StreamChannel}
  {s t : State} {world : Value} {o : HeapObject}

/-- A caller cannot use the reachability result to hide an unknown
method in the stream. This applies even when no argument reaches it. -/
theorem unknown_method {caller : Value → Prop} {N : Lean.Name → Prop} {name : Lean.Name}
    {method : HeapObject} {a : Address} {arity : Nat} {captured : List Value}
    {flush read write getLine isTty : Value} (absent : ¬ N name)
    (lookup : s.heap (roots ch) = some o)
    (fields : o.payload = .constructor [flush, read, write, getLine, .heap a, isTty] [] [])
    (found : s.heap a = some method) (closure : method.payload = .closure name arity captured) :
    ¬ s.ClosuresOf (fun v => caller v ∨ StreamChannel.Root roots v) N :=
  fun known => absent (StreamChannel.putStr known lookup fields found closure)

/-- The two declarations used by the print callers have the correct names,
symbols, world masks and zero C arguments. -/
example (slots : StreamChannel → Block) :
    StreamChannel.stdout.name = ``IO.getStdout ∧ StreamChannel.stderr.name = ``IO.getStderr ∧
    (entry slots .stdout).spec.name = "lean_get_stdout" ∧
    (entry slots .stderr).spec.name = "lean_get_stderr" ∧
    (entry slots .stdout).spec.arguments = [] ∧ (entry slots .stderr).spec.arguments = [] ∧
    (StreamChannel.table roots).dropped .stdout = [true] ∧
    (StreamChannel.table roots).dropped .stderr = [true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two real source calls on the extended table yield two retained references to
the selected object, including persistent and shared counts. -/
theorem twice (ext : Externs) (small : Bool) (world : Value)
    (found : s.heap (roots ch) = some o) :
    let p := (routePrims ext small).withTable (StreamChannel.table roots)
    let final := s.replaceObject (roots ch) (o.withReferences (o.header.references.increment 2))
    ∃ mid, p.call ch.name [world] s mid (.heap (roots ch)) ∧
      p.call ch.name [world] mid final (.heap (roots ch)) := by
  obtain ⟨mid, first, second⟩ :=
    Increment.split (.heap (roots ch)) 1 1 true false s _ (.heap found)
  exact ⟨mid, call_iff.mpr ⟨world, rfl, rfl, first⟩,
    call_iff.mpr ⟨world, rfl, rfl, second⟩⟩

/-- The table cannot select the other stream when the bindings differ. -/
theorem no_other (ext : Externs) (small : Bool) (separate : roots .stdout ≠ roots .stderr) :
    ¬ ((routePrims ext small).withTable (StreamChannel.table roots)).call
      ``IO.getStdout [world] s t (.heap (roots .stderr)) := by
  intro call
  obtain ⟨_, _, same, _⟩ := (call_iff (ch := .stdout)).mp call
  exact separate (Value.heap.inj same.symm)

/-- There is no read step at a missing binding. -/
theorem missing (absent : s.heap (roots ch) = none) :
    ¬ StreamChannel.Step roots ch [world] s t (.heap (roots ch)) := by
  intro step
  have live := (StreamChannel.read_iff _).mp ⟨t, step⟩
  simp [absent] at live

/-- The ordinary foreign answer mechanism cannot implement this read of
a live root, even if the external answer relation is unrestricted. -/
theorem no_foreign (c : ForeignCall) (allowed : List Answer → Answer → Prop)
    (bounded : s.HeapBelowNext) (found : s.heap (roots ch) = some o) :
    ¬ c.StepWith allowed [.tagged 0] (enter s) t (.heap (roots ch)) :=
  fun call => (Nat.not_le_of_lt (bounded _ _ found)) (StreamChannel.foreign_fresh bounded call)

/-- The erased world cannot appear in the C argument list, nor can a
different slot be returned by the C rule. -/
theorem target {slots : StreamChannel → Block} {other : Block}
    {ghost : MpzGhost} {memory out : CertiLean.CompCert.V318.Concrete.Memory.State}
    (separate : slots ch ≠ other) :
    ¬ (entry slots ch).rule ghost [] memory (.pointer other Offset.zero) out ∧
    ¬ (entry slots ch).rule ghost [.long 1] memory (.pointer (slots ch) Offset.zero) out := by
  constructor
  · rintro ⟨_, same, _⟩
    cases same
    exact separate rfl
  · rintro ⟨impossible, _⟩
    cases impossible

#assert_axioms unknown_method twice no_other missing no_foreign target
#assert_axioms prefix CertiLean.Source.Model.StreamChannel
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.StdStream
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.CheckedTable
#assert_axioms CertiLean.CompCert.V318.Concrete.Runtime.TieSteps.withCounts
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.BodyFrame

end CertiLeanTest.Certify.StdStreams
