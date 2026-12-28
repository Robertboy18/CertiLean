/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# Finite traces of interning operations

A register remembers a value, even after another register changes.
Both machines use the same indices. A field, a saved representative
and an argument can therefore name one object without copying it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (Answer)

/-- The primitive work of a returning call to the sharing routine. -/
inductive Op where
  | node (tag fields : Nat) (area : List UInt8)
  | record (fields : Nat)
  | construct (tag : Nat) (words : List UInt64) (area : List UInt8)
  | skip (kind : CertiLean.Runtime.SpecialTag)
  | visit (kind : CertiLean.Runtime.SpecialTag)
  | array (size : Nat)
  | element (index : Nat)
  | bytes (data : List UInt8)
  | number (value : Int)
  | text (value : String)
  | scalarArray (width size : Nat) (data : List UInt8)
  | field (index : Nat)
  | retain (amount : USize)
  | release
  | apply (arity : ClosureApplicationHeaderClight.FixedArity)
  | allocate (shape : Answer)
  | immediate (value : Nat)

/-- Each operation names its arguments and the register for its result. -/
structure Instruction where
  op : Op
  args : List Nat
  dst : Nat

/-- Local values held by the C++ code while interning one root. -/
abbrev Slots (V : Type) := Nat → V

/-- Interpretation of one operation over a value and memory model. -/
abbrev Action (V S : Type) := Op → List V → S → S → V → Prop

/-- Replace one register without changing the other arguments. -/
def write {V : Type} (r : Slots V) (dst : Nat) (v : V) : Slots V :=
  fun i => if i = dst then v else r i

/-- The sequence uses the current memory and the current argument
values at every step. Reuse of an index overwrites only that slot. -/
inductive Run {V S : Type} (action : Action V S) :
    List Instruction → Slots V → S → Slots V → S → Prop
  | done {r s} : Run action [] r s r s
  | step {i : Instruction} {rest r s t z out v} :
    action i.op (i.args.map r) s t v →
    Run action rest (write r i.dst v) t out z →
    Run action (i :: rest) r s out z

variable {ids : ProjectionHeaderClight.Identifiers}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {source : Action SourceValue CertiLean.Runtime.State} {target : Action Value Memory.State}

/-- The operation on concrete words runs from a counted, related memory
and preserves the caller's frame and heap requirements. -/
def Simulates (ids : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (source : Action SourceValue CertiLean.Runtime.State) (target : Action Value Memory.State) :
    Prop :=
  ∀ ⦃op args s t v⦄, source op args s t v →
    ∀ ⦃reserved w m words⦄, AllocationStateRelation ids reserved w s m → good w s m →
      (∀ b, reserved b → m.validBlock b) → w.ArgumentsRelation args words →
      ∃ u memory word, target op words m memory word ∧
        StepsTo good ids reserved w m u t memory ∧ u.ValueRelation v word

/-- Every occurrence of a register uses the same target word. -/
theorem arguments {w : BlockAllocation} {r : Slots SourceValue} {q : Slots Value}
    (related : ∀ i, w.ValueRelation (r i) (q i)) (indices : List Nat) :
    w.ArgumentsRelation (indices.map r) (indices.map q) := by
  induction indices with
  | nil => exact .nil
  | cons i _ ih => exact .cons (related i) ih

/-- Projecting, releasing and allocating can change memory many times.
Earlier registers retain their meaning throughout every such extension. -/
theorem Run.simulate (law : Simulates ids good source target)
    {instructions : List Instruction} {r out : Slots SourceValue}
    {s t : CertiLean.Runtime.State} (run : Run source instructions r s out t)
    {reserved : Block → Prop} {w : BlockAllocation} {m : Memory.State} {q : Slots Value}
    (rel : AllocationStateRelation ids reserved w s m) (held : good w s m)
    (live : ∀ b, reserved b → m.validBlock b) (related : ∀ i, w.ValueRelation (r i) (q i)) :
    ∃ u memory words, Run target instructions q m words memory ∧
      StepsTo good ids reserved w m u t memory ∧ ∀ i, u.ValueRelation (out i) (words i) := by
  induction run generalizing w m q with
  | done => exact ⟨_, _, _, .done, .refl rel held, related⟩
  | @step i rest first before mid finish last v head tail ih =>
    obtain ⟨u, mem, word, step, more, result⟩ :=
      law head rel held live (arguments related i.args)
    have next : ∀ j, u.ValueRelation (write first i.dst v j) (write q i.dst word j) := by
      intro j
      by_cases same : j = i.dst
      · simpa [write, same] using result
      · simpa [write, same] using EmbeddedValueRelation.transport more.extension (related j)
    obtain ⟨_, _, _, rest, final, output⟩ := ih more.relation more.tied
      (fun b h => more.frame.validBlock (live b h)) next
    exact ⟨_, _, _, .step step rest, more.trans final, output⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
