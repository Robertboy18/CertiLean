/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.IP.Input
import CertiLean.Runtime.Contract.PrintBuffer
import CertiLean.Runtime.Contract.Unary

/-!
# Runtime contracts for the pure IPv4 and IPv6 conversions

The runtime supplies the opaque parser and printer. The model checks
the input, handles rejection, and constructs the output blocks. For a
successful parse, initialized slots are built with the array literal
model. Only the completed vector is visible to the caller.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.IP

open CertiLean.EmitC CertiLean.Source.Model CertiLean.Source.Claim

/-- Materialize the fields of an address in network order. -/
def build (p : IP) (a : p.Addr) (m : Memory.State) : Option Memory.State := do
  let empty ← arrayAllocationMemory m p.size
  (tags (p.fromNetwork a)).foldlM (fun state y =>
    (arrayPushModel state [.pointer m.nextBlock Offset.zero, y]).map Prod.snd) empty

/-- The vector allocation fits, preserves earlier blocks and holds the exact
address. The temporary partially filled arrays do not escape. -/
theorem exists_build (p : IP) (a : p.Addr) (m : Memory.State) :
    ∃ vec, build p a m = some vec ∧ m.PreservesExistingBlocks vec ∧
      vec.validBlock m.nextBlock ∧ VectorAt p a vec m.nextBlock := by
  have len : (tags (p.words a)).length = p.size := by simp [tags]
  obtain ⟨empty, vec, alloc, pushes, rep, live, _⟩ := arrayLiteral_exists m (tags (p.words a))
    (by rw [len]; cases p <;> decide)
    (fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; trivial)
  rw [len] at alloc
  refine ⟨vec, ?_, pushes.preservesExistingBlocks (by simp [Memory.State.validBlock])
    (arrayAllocationMemory_preservesExistingBlocks alloc), live, VectorAt.of_rep rep⟩
  simp [build, IP.network_words, alloc, pushes.foldlM]

/-- Failure is tagged zero. Success wraps the new address in `Option.some`. -/
def parsed (p : IP) (m : Memory.State) : Option p.Addr → Option (Value × Memory.State)
  | none => some (.long (taggedWord 0), m)
  | some a => do
    let vec ← build p a m
    return (.pointer vec.nextBlock Offset.zero,
      (unaryImage IPOp.someInfo.cidx).place [.pointer m.nextBlock Offset.zero] vec)

/-- The post-state and return value of the selected conversion. -/
def output : (op : IPOp) → op.Input → Memory.State → Option (Value × Memory.State)
  | .parse p, s, m => parsed p m (p.read s)
  | .render p, a, m => PrintBuffer.run m (p.render a)

/-- The domain consists of represented inputs whose output allocation fits. -/
def Call (op : IPOp) (args : List Value) (m : Memory.State) (v : Value) (out : Memory.State) :
    Prop :=
  ∃ arg x, args = [arg] ∧ Holds op x m arg ∧ op.Fits x ∧ output op x m = some (v, out)

/-- All four helpers take a borrowed object and return an owned object. -/
def entry (op : IPOp) : Entry where
  spec := ⟨op.symbol, [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := Call op

/-- Read the borrowed input and return the modeled result. -/
def model (op : IPOp) (m : Memory.State) : List Value → Option (Value × Memory.State)
  | [v] => (input op m v).bind (output op · m)
  | _ => none

/-- Every admitted call has exactly the result and post-state of the concrete model. -/
theorem Call.model_eq {op : IPOp} {args : List Value} {m out : Memory.State} {v : Value}
    (call : Call op args m v out) : model op m args = some (v, out) := by
  obtain ⟨arg, x, rfl, held, _, eq⟩ := call
  simp [model, input_eq held, eq]

/-- Each well-represented input has an admitted execution. -/
theorem exists_call {op : IPOp} {x : op.Input} {m : Memory.State} {v : Value}
    (held : Holds op x m v) (fits : op.Fits x) : ∃ r out, Call op [v] m r out := by
  suffices ∃ pair, output op x m = some pair by
    obtain ⟨⟨r, out⟩, h⟩ := this
    exact ⟨r, out, v, x, rfl, held, fits, h⟩
  cases op with
  | parse p =>
    simp only [output]
    cases p.read x with
    | none => exact ⟨_, rfl⟩
    | some a =>
      obtain ⟨vec, eq, _⟩ := exists_build p a m
      simp [parsed, eq]
  | render p =>
    obtain ⟨b, out, _, eq, _⟩ := PrintBuffer.exists_run m (p.render x) fits
    exact ⟨_, eq⟩

attribute [contract_family IPOp.all Call.model_eq IPOp.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.IP
