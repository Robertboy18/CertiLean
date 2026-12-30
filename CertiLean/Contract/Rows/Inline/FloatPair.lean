/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.BitCast

/-!
# Reading both representations of two scalar arguments

The first input is still readable after the second is stored because the
parameter blocks of a Clight1 call are disjoint. Both bit casts therefore
read the original representations in the function's actual entry memory.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline.BitCast

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws
open CertiLean.EmitC

def pair (a b : Clight.Ident) (src result : Clight.CType) (body : Clight.Statement) :
    Clight.Function :=
  { unary a src result body with parameters := [(a, src), (b, src)] }

/-- Execute a call with two byte-preserving views of each parameter. -/
theorem SameBytes.computesPair {p : CheckedProgram} {rt : Runtime.Interface}
    {src dst result : Clight.CType} {x y u v answer : Concrete.Value}
    {a b : Clight.Ident} {body : Clight.Statement}
    (first : SameBytes src x dst u) (second : SameBytes src y dst v) (distinct : a ≠ b)
    (returns : ∀ locals temps m k,
      EvalExpr (clightModel p rt) locals temps m (.variable a src) x →
      EvalExpr (clightModel p rt) locals temps m (.variable b src) y →
      EvalExpr (clightModel p rt) locals temps m (read a src dst) u →
      EvalExpr (clightModel p rt) locals temps m (read b src dst) v →
      Reaches (Clight1FunctionEntry p rt) (pair a b src result body) locals m k
        (.executing (pair a b src result body) body k locals temps m) (.returned answer)) :
    Computes p rt (pair a b src result body) [x, y] answer := by
  intro initial
  obtain ⟨locals, temps, m, entry⟩ := functionEntry_nonempty p rt
    (pair a b src result body) [x, y] initial (by simp [pair, unary, distinct])
    (fun parameter member => by
      simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact byValueType_of_byValue first.source) rfl
  obtain ⟨final, free, kept⟩ := Memory.functionEntry_freeLocals p rt entry
  refine ⟨final, kept, fun k => ?_⟩
  have reads :
      EvalExpr (clightModel p rt) locals temps m (.variable a src) x ∧
      EvalExpr (clightModel p rt) locals temps m (read a src dst) u ∧
      EvalExpr (clightModel p rt) locals temps m (.variable b src) y ∧
      EvalExpr (clightModel p rt) locals temps m (read b src dst) v := by
    have separate : locals.BlocksInjective := (functionEntryLocalBlocksInjective p rt) entry
    cases entry with
    | intro _ _ _ binding _ =>
      change BindParameters _ _ _ [(a, src), (b, src)] [x, y] m at binding
      cases binding with
      | cons _ _ _ _ _ _ _ _ _ lookup store tail =>
        obtain ⟨left, bits⟩ := first.bound (temps := temps) separate lookup store tail
          (by simp [distinct])
        refine ⟨left, bits, ?_⟩
        cases tail with
        | cons _ _ _ _ _ _ _ _ _ lookup' store' done =>
          exact second.bound separate lookup' store' done List.not_mem_nil
  obtain ⟨left, leftBits, right, rightBits⟩ := reads
  obtain ⟨_, steps⟩ := returns locals temps m k left right leftBits rightBits final free
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps⟩

end CertiLean.Runtime.Header.Inline.BitCast
