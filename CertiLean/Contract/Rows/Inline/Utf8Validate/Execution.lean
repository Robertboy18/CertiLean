/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Validate.Body
public import CertiLean.Contract.Rows.Inline.Utf8Get.Range

/-!
# Executing a validation step

A failed check returns zero from the validator. A successful check
leaves a new temporary environment satisfying the postcondition,
ready for the counter increment. These rules are derived directly
from the read-only Clight loop semantics.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position
open ObjectBody (t1 t2 t3 t4 t5)

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {l : LocalEnvironment (clightModel p rt)} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)}
    {P : TempEnvironment (clightModel p rt) → Prop} {b : Bool}

/-- A step either advances to another input position or returns false. -/
def Check (l : LocalEnvironment (clightModel p rt)) (m : Memory.State)
    (t : TempEnvironment (clightModel p rt)) (st : Statement) (b : Bool)
    (post : TempEnvironment (clightModel p rt) → Prop) : Prop :=
  if b then ∃ u, Runs (clightModel p rt) l uint8Type st t m (.normal u m) ∧ post u
  else Runs (clightModel p rt) l uint8Type st t m (.returned (.int 0) m)

theorem Check.fail : Check l m t failure false P :=
  show Runs (clightModel p rt) l uint8Type failure t m (.returned (.int 0) m)
    from .returnSome .constInt rfl

theorem Check.set {e : Expr} {id : Clight.Ident} {x : Value} {rest : Statement}
    (read : EvalExpr (clightModel p rt) l t m e x)
    (next : Check l m (t.set id x) rest b P) :
    Check l m t (.sequence (.setTemp id e) rest) b P := by
  cases b with
  | true =>
    obtain ⟨u, run, held⟩ := next
    exact ⟨u, .sequence (.setTemp read) run, held⟩
  | false => exact .sequence (.setTemp read) next

theorem Check.split {e : Expr} {x : Value} {yes no : Statement} (decision : Bool)
    (read : EvalExpr (clightModel p rt) l t m e x)
    (test : (clightModel p rt).boolValue x e.typeOf m = some decision)
    (next : Check l m t (if decision then yes else no) b P) :
    Check l m t (.ifThenElse e yes no) b P := by
  cases b with
  | true =>
    obtain ⟨u, run, held⟩ := next
    exact ⟨u, .ifThenElse read test run, held⟩
  | false => exact .ifThenElse read test next

/-- Apply an expression involving only temporaries and constants. -/
theorem evaluate {e : Expr} {x : Value}
    (read : HasValue p rt m (fun _ _ => none) t e x) :
    EvalExpr (clightModel p rt) l t m e x :=
  value?_sound (by intro _ _ _ h; contradiction) e (read m (.refl _))

/-- The four registers unaffected by the decoder's private temporaries. -/
structure Cursor (t : TempEnvironment (clightModel p rt)) (block : Block) (len i count : Nat) :
    Prop where
  pos : t t2 = some (.long (UInt64.ofNat i))
  size : t t3 = some (.long (UInt64.ofNat len))
  data : t t4 = some (.pointer block (Offset.ofInt 24))
  chars : t counter = some (.long (UInt64.ofNat count))

variable {block : Block} {len i count : Nat}

theorem Cursor.put (c : Cursor t block len i count)
    {id : Clight.Ident} {x : Value}
    (sep : id ≠ t2 ∧ id ≠ t3 ∧ id ≠ t4 ∧ id ≠ counter) :
    Cursor (t.set id x) block len i count := by
  rcases sep with ⟨a, b, d, e⟩
  rcases c with ⟨pos, num, data, chars⟩
  constructor <;> simp_all [TempEnvironment.set, Ne.symm a, Ne.symm b, Ne.symm d, Ne.symm e]

theorem Cursor.advance (c : Cursor t block len i count) {k : Nat}
    (low : 1 ≤ k) (high : k ≤ 4) :
    Check l m t (Utf8Validate.advance k) true (fun u => Cursor u block len (i + k) count) :=
  ⟨_, .setTemp (evaluate (Advance.add c.pos low high)), rfl, c.size, c.data, c.chars⟩

end CertiLean.Tactic.Header.Inline.Utf8Validate
