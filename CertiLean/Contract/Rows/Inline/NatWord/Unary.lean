/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.NatWord.Tag
public import CertiLean.Contract.Rows.Inline.NatWord.Tag
import all Lean.Expr

/-!
# Unary operations on tagged naturals

The source step fixes the full interval from zero through `2^63 - 1`.
Large natural arguments are outside these scalar claims. Their calls
to the MPZ operations are retained in the bodies and cannot be reached
by the covered executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.NatWord

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (object size t1)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- A unary query on a represented tagged natural. -/
def immediate (out : Nat → CertiLean.Runtime.Value) : Step :=
  fun args s t result => ∃ n, args = [.tagged n] ∧ n < Source.Model.bound ∧
    t = s ∧ result = out n

theorem onImmediate {code : Code} {out : Nat → CertiLean.Runtime.Value} {answer : Nat → Value}
    (sound : code.Sound) (present : code.dropped = [])
    (sample : Sample.Passed code [.tagged 0])
    (run : ∀ {p : CheckedProgram} {rt : Runtime.Interface} {n : Nat}, n < Source.Model.bound →
      Computes p rt code.function [.long (taggedWord n)] (answer n))
    (typed : ∀ (allocation : BlockAllocation) {n}, n < Source.Model.bound →
      allocation.ValueRelation (out n) (answer n)) :
    Refines (immediate out) Untied code := by
  refine refines_of_reads untied_keeps (fun ⟨_, _, _, same, _⟩ => same) ?_ sound.foreign
    (Sample.covers sound.names sound.placed Sample.untied
      ⟨[.tagged 0], _, _, ⟨0, rfl, by decide, rfl, rfl⟩, sample⟩)
  rintro p rt ids ghost _ _ _ args s t result ⟨n, rfl, small, rfl, rfl⟩
    reserved allocation mem vs _ _ related
  rw [present] at related
  cases related with | cons head tail =>
  cases tail
  obtain ⟨_, rfl⟩ := head.bound_of_tagged
  exact ⟨_, (run small).reads mem, typed allocation small⟩

def parameter : Expr := .variable (cName "a") object

/-- A size-valued operation on the other branch. No runtime contract
for this call is used by the scalar execution. -/
def largeCall (name : String) : Statement :=
  .call (some t1)
    (.variable (cName name) (.function [object] size Clight.defaultCallingConvention))
    [parameter]

namespace Hash

/-- Lean 4.37.0's `lean_nat_hash` in lean.h:1889. -/
def function : Clight.Function where
  returnType := size
  callingConvention := Clight.defaultCallingConvention
  parameters := [(cName "a", object)]
  variables := []
  temporaries := [(t1, size)]
  body := .ifThenElse (scalar parameter) (.return (some (.cast (unboxed parameter) size)))
    (.sequence (largeCall "lean_nat_big_hash") (.return (some (.tempVariable t1 size))))

def code : Code where
  symbol := "lean_nat_hash"
  function := function

/-- The hash on every tagged input is the unboxed number itself. -/
theorem computes {p : CheckedProgram} {rt : Runtime.Interface} {n : Nat}
    (small : n < Source.Model.bound) :
    Computes p rt function [.long (taggedWord n)] (.long (UInt64.ofNat n)) := by
  refine computes_of_runs (List.pairwise_singleton _ _) ?_ rfl ?_
  · intro param member
    obtain rfl := List.mem_singleton.mp member
    constructor
  intro initial locals temps mem entry
  have read := argument (n := n) (id := cName "a") entry (.head _ _) temps
  exact ⟨mem, .ifThenElse (decision := true) (scalar_eval rfl read) rfl
    (.returnSome (.cast (unboxed_eval rfl read small) rfl) rfl)⟩

/-- The opaque literal hash on the exact scalar branch. -/
@[inline_row Lean.Literal.natHash]
theorem refines :
    Refines (.given ``Lean.Literal.natHash (immediate (fun n => .scalar (.uint64 (UInt64.ofNat n)))))
      Untied code :=
  onImmediate (answer := fun n => .long (UInt64.ofNat n))
    ⟨by decide +kernel, by decide +kernel, by simp [code]⟩ rfl (by passes)
    computes (fun _ _ _ => ⟨.uint64 _, trivial⟩)

end Hash
end CertiLean.Tactic.Header.Inline.NatWord
