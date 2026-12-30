/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Header.Inline.Loop
public import CertiLean.Contract.Rows.Inline.MulMod.Body

/-!
# The parameter and local blocks of `lean_uint64_mul_mod`

The accumulator has no initial value. Its first assignment establishes
the fourth readable block. Each subsequent assignment updates exactly
one of the four slots and preserves the other three.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.MulMod

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline

structure Words where
  a : UInt64
  b : UInt64
  modulus : UInt64
  result : Option UInt64

def Words.get (w : Words) : Slot → Option UInt64
  | .a => some w.a
  | .b => some w.b
  | .modulus => some w.modulus
  | .result => w.result

def Words.set (w : Words) (x : Slot) (v : UInt64) : Words :=
  match x with
  | .a => { w with a := v }
  | .b => { w with b := v }
  | .modulus => { w with modulus := v }
  | .result => { w with result := some v }

theorem Words.get_set (w : Words) (x y : Slot) (v : UInt64) :
    (w.set x v).get y = if x = y then some v else w.get y := by
  cases x <;> cases y <;> rfl

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {mem : Memory.State}

structure Frame (locals : LocalEnvironment (clightModel p rt)) where
  block : Slot → Block
  lookup (x : Slot) : locals x.id = some (block x, uint64Type)
  apart {x y : Slot} : x ≠ y → block x ≠ block y

structure Holds (f : Frame locals) (mem : Memory.State) (w : Words) : Prop where
  safe : Memory.LocalAllocationInvariant p.composites locals mem
  contents (x : Slot) {v : UInt64} : w.get x = some v →
    (clightModel p rt).dereference uint64Type mem (f.block x)
      (clightModel p rt).zeroOffset (clightModel p rt).fullBitfield (.long v)

variable {f : Frame locals} {w : Words}

theorem Holds.read (h : Holds f mem w) (x : Slot) {v : UInt64} (known : w.get x = some v) :
    EvalExpr (clightModel p rt) locals temps mem x.read (.long v) :=
  .lvalue (.local (f.lookup x)) (h.contents x known)

/-- A typed local assignment runs and updates the indicated word. -/
theorem Holds.store (h : Holds f mem w) (x : Slot) {e : Clight.Expr} {v : Value}
    {value : UInt64} (eval : EvalExpr (clightModel p rt) locals temps mem e v)
    (cast : (clightModel p rt).cast v e.typeOf uint64Type mem = some (.long value)) :
    ∃ next, Runs (clightModel p rt) locals uint64Type (.assign x.read e)
        temps mem (.normal temps next) ∧ Holds f next (w.set x value) := by
  have typ : ByValueType uint64Type := by constructor
  obtain ⟨next, write⟩ := h.safe.toStoresAvailable.scalar typ (f.lookup x)
    (value := Value.long value)
  refine ⟨next, .assign (f.lookup x) eval cast write, h.safe.assign write, ?_⟩
  intro y v known
  rw [Words.get_set] at known
  split at known
  · rename_i same
    subst y
    obtain rfl := Option.some.inj known
    exact (byValueAssignment p rt).byValueReadback typ
      ((byValueAssignment p rt).castedAfterCast cast) write
  · rename_i diff
    exact (assignmentSeparation p rt).preservesOtherDereference
      (f.apart diff) write (h.contents y known)

end CertiLean.Tactic.Header.Inline.MulMod
