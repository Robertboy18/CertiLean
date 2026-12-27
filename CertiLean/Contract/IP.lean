/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.CanonicalAnswer
public import CertiLean.Contract.IP.Input
public import CertiLean.Contract.Unary

/-!
# Runtime contracts for the pure IPv4 and IPv6 conversions

The runtime supplies the opaque parser and printer. The model checks the input and says which object a call
returns (`answer`): `none` for a rejected text, `some` of the address vector for an accepted one, or the printed
text. The contract asks for this object in new blocks and for no change to an earlier one (`Returned`). It does
not say which blocks these are, or which buffers the C++ code allocates and frees on the way.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.IP

open CertiLean.EmitC CertiLean.Source.Model CertiLean.Source.Claim

/-- The object that a conversion returns. The fields of an address are read in network order. -/
def answer : (op : IPOp) → op.Input → Answer
  | .parse p, s =>
    match p.read s with
    | none => .tagged 0
    | some a => .node 1 [.array p.size ((p.fromNetwork a).map .tagged)] []
  | .render p, a => .text (p.render a)

/-- The domain consists of represented inputs whose output allocation fits. -/
def Call (op : IPOp) (ghost : MpzGhost) (args : List Value) (m : Memory.State) (v : Value)
    (out : Memory.State) : Prop :=
  ∃ arg x, args = [arg] ∧ Holds op x m arg ∧ op.Fits x ∧ Returned ghost args (answer op x) m v out

/-- All four helpers take a borrowed object and return an owned object. -/
def entry (op : IPOp) : Entry where
  spec := ⟨op.symbol, [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule := Call op

/-! ## The fields of an address are immediate -/

private theorem runs_tagged (args : List CertiLean.Runtime.Value) (s : CertiLean.Runtime.State) :
    ∀ ns : List Nat, Answer.runs args (ns.map .tagged) s = (s, ns.map .tagged)
  | [] => rfl
  | n :: ns => by simp only [List.map_cons, Answer.runs, Answer.run, runs_tagged args s ns]

private theorem kept_tagged : ∀ ns : List Nat, Answer.allKept (ns.map .tagged) = []
  | [] => rfl
  | n :: ns => by simp only [List.map_cons, Answer.allKept, Answer.kept, kept_tagged ns, List.nil_append]

private theorem fit_tagged : ∀ ns : List Nat, (∀ n ∈ ns, n < 2 ^ 16) → Answer.AllFit (ns.map .tagged)
  | [], _ => trivial
  | n :: ns, small => ⟨rfl, Nat.lt_trans (small n List.mem_cons_self) (by decide),
      fit_tagged ns fun k inside => small k (List.mem_cons_of_mem _ inside)⟩

/-- The source step allocates the same objects. -/
theorem answer_run (op : IPOp) (x : op.Input) (args : List CertiLean.Runtime.Value)
    (s : CertiLean.Runtime.State) : (answer op x).run args s = op.run x s := by
  cases op with
  | render => rfl
  | parse p =>
    simp only [answer, IPOp.run]
    cases p.read x with
    | none => rfl
    | some a =>
      simp only [Answer.run, Answer.runs, runs_tagged, IP.network_words]
      rfl

/-- A conversion returns no object of the caller. -/
theorem answer_kept (op : IPOp) (x : op.Input) : (answer op x).kept = [] := by
  cases op with
  | render => rfl
  | parse p =>
    simp only [answer]
    cases p.read x with
    | none => rfl
    | some a => simp only [Answer.kept, Answer.allKept, kept_tagged, List.append_nil]

theorem answer_fits {op : IPOp} {x : op.Input} (fits : op.Fits x) : (answer op x).Fits := by
  cases op with
  | render => exact fits
  | parse p =>
    simp only [answer]
    cases p.read x with
    | none => exact (by decide : 0 < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    | some a =>
      have size : (p.fromNetwork a).length = p.size := by rw [IP.network_words, IP.length_words]
      refine ⟨by decide, by exact (by decide : 1 < CertiLean.RuntimeLimits.lean64.maxCtorFields), by decide, rfl, ⟨?_, ?_, fit_tagged _ ?_⟩, trivial⟩
      · rw [List.length_map, size]
        exact Nat.le_refl _
      · unfold CapacityFits; cases p <;> decide
      · rw [IP.network_words]
        exact p.small a

private theorem made_tagged {ghost : MpzGhost} {args : List Value} {m : Memory.State} :
    ∀ ns : List Nat, MadeAll ghost args m (ns.map .tagged) [] (tags ns)
  | [] => .nil
  | _ :: ns => .cons (bs := []) .tagged (made_tagged ns)

/-! ## One deterministic layout

Push the fields into the address vector in order, then allocate its wrapper.
For a printer use the temporary C buffer. These choices supply witnesses
for the contract. A different runtime may choose different fresh blocks. -/

/-- Materialize the fields of an address in network order. -/
def build (p : IP) (a : p.Addr) (m : Memory.State) : Option Memory.State := do
  let empty ← arrayAllocationMemory m p.size
  (tags (p.fromNetwork a)).foldlM (fun state y =>
    (arrayPushModel state [.pointer m.nextBlock Offset.zero, y]).map Prod.snd) empty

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

/-- Read the borrowed input and return the modeled result. -/
def model (op : IPOp) (m : Memory.State) : List Value → Option (Value × Memory.State)
  | [v] => (input op m v).bind (output op · m)
  | _ => none

/-- **From every memory an accepted text has a call**: the vector at the next block, and the wrapper after it. -/
theorem exists_vector {ghost : MpzGhost} {args : List Value} (p : IP) (a : p.Addr) (m : Memory.State) :
    ∃ vec, build p a m = some vec ∧ ObjectAllocationMemory m vec ∧ VectorAt p a vec m.nextBlock ∧
      Returned ghost args (.node 1 [.array p.size ((p.fromNetwork a).map .tagged)] []) m
        (.pointer vec.nextBlock Offset.zero)
        ((unaryImage 1).place [.pointer m.nextBlock Offset.zero] vec) := by
  have size : (tags (p.fromNetwork a)).length = p.size := by
    rw [tags, List.length_map, IP.network_words, IP.length_words]
  obtain ⟨_, vec, alloc, pushes, made, block⟩ := SlotsBlock.pushed (capacity := p.size) (vs := tags (p.fromNetwork a)) m
    (Nat.le_of_eq size) (by cases p <;> decide)
    (fun v inside => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; exact .inl ⟨_, rfl⟩)
  obtain ⟨last, wrapper⟩ := NodeBlock.placed (tag := 1) (vs := [.pointer m.nextBlock Offset.zero]) [] vec
    (fun v inside => List.mem_singleton.mp inside ▸ .inr ⟨_, _, rfl⟩)
  have kept := made.preservesExistingBlocks
  have later := last.preservesExistingBlocks
  have new : NewBlocks m vec [m.nextBlock] := .single (by simp [Memory.State.validBlock]) made.freshBlockValid
  have array : Made ghost args _ (.array p.size ((p.fromNetwork a).map .tagged)) ([] ++ [m.nextBlock])
      (.pointer m.nextBlock Offset.zero) :=
    .array (made_tagged _) (block.agrees (new.kept later _ List.mem_cons_self).1)
  have built : build p a m = some vec := by
    simp [build, alloc, pushes.foldlM]
  refine ⟨vec, built, made, ⟨size ▸ block.fields.2.1, IP.network_words p a ▸ block.slots⟩, kept.trans later,
    [m.nextBlock] ++ [vec.nextBlock], new.append kept later
      (.single (by simp [Memory.State.validBlock]) last.freshBlockValid), ?_⟩
  exact .node (.cons array .nil) wrapper

/-- The vector allocation fits, preserves earlier blocks and holds the exact
address. The temporary partially filled arrays do not escape. -/
theorem exists_build (p : IP) (a : p.Addr) (m : Memory.State) :
    ∃ vec, build p a m = some vec ∧ m.PreservesExistingBlocks vec ∧
      vec.validBlock m.nextBlock ∧ VectorAt p a vec m.nextBlock := by
  obtain ⟨vec, eq, made, vector, _⟩ := exists_vector (ghost := .ofWord) (args := []) p a m
  exact ⟨vec, eq, made.preservesExistingBlocks, made.freshBlockValid, vector⟩

/-- The deterministic allocation order terminates and satisfies the general contract. -/
theorem exists_layout (ghost : MpzGhost) {op : IPOp} {x : op.Input}
    (m : Memory.State) (args : List Value) (fits : op.Fits x) :
    ∃ r out, output op x m = some (r, out) ∧ Returned ghost args (answer op x) m r out := by
  cases op with
  | render p =>
    obtain ⟨_, _, eq, returned⟩ := Returned.printed (ghost := ghost) (args := args) m (p.render x) fits
    exact ⟨_, _, eq, returned⟩
  | parse p =>
    simp only [answer, output]
    cases p.read x with
    | none => exact ⟨_, m, rfl, .refl .tagged⟩
    | some a =>
      obtain ⟨vec, eq, -, -, returned⟩ := exists_vector (ghost := ghost) (args := args) p a m
      refine ⟨_, _, ?_, returned⟩
      simp only [parsed, eq]
      rfl

/-- No execution hypothesis is needed to place the returned object. -/
theorem exists_answer (ghost : MpzGhost) {op : IPOp} {x : op.Input}
    (m : Memory.State) (args : List Value) (fits : op.Fits x) :
    ∃ r out, Returned ghost args (answer op x) m r out :=
  let ⟨v, out, _, returned⟩ := exists_layout ghost m args fits
  ⟨v, out, returned⟩

/-- Every successful deterministic computation is an allowed outcome at every ghost. -/
theorem output_returned (ghost : MpzGhost) {op : IPOp} {x : op.Input}
    {m out : Memory.State} {v : Value} (args : List Value) (fits : op.Fits x)
    (eq : output op x m = some (v, out)) :
    Returned ghost args (answer op x) m v out := by
  obtain ⟨r, last, run, returned⟩ := exists_layout ghost m args fits
  cases Option.some.inj (run.symm.trans eq)
  exact returned

/-- On the deterministic layout the model returns the exact pair, and the
general contract admits that same pair for every ghost. -/
theorem Call.model_eq {op : IPOp} {args : List Value} {m out : Memory.State} {v : Value}
    (call : ∃ arg x, args = [arg] ∧ Holds op x m arg ∧ op.Fits x ∧ output op x m = some (v, out)) :
    model op m args = some (v, out) ∧ ∀ ghost, Call op ghost args m v out := by
  obtain ⟨arg, x, rfl, held, fits, eq⟩ := call
  exact ⟨by simp [model, input_eq held, eq], fun ghost =>
    ⟨arg, x, rfl, held, fits, output_returned ghost _ fits eq⟩⟩

/-- Each represented input has an admitted call, at every ghost. -/
theorem exists_call (ghost : MpzGhost) {op : IPOp} {x : op.Input} {m : Memory.State} {v : Value}
    (held : Holds op x m v) (fits : op.Fits x) : ∃ r out, Call op ghost [v] m r out := by
  obtain ⟨r, out, returned⟩ := exists_answer ghost m [v] fits
  exact ⟨r, out, v, x, rfl, held, fits, returned⟩

attribute [contract_family IPOp.all exists_call IPOp.name] entry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.IP
