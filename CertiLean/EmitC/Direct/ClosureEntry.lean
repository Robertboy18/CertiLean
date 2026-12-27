/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EmitC.Direct

/-!
# Calling conventions for closure entry points

The logical arity determines when a closure has all its arguments. It does
not always count the parameters of the C function used to enter the closure.
The large boxed case takes one pointer to the runtime's argument array.
-/

@[expose] public section

namespace CertiLean.EmitC.Direct

open Lean Lean.Compiler.LCNF

/-- An ordinary entry or one within the fixed arity limit uses the individual
non-void parameter types. -/
theorem FunctionInfo.argumentTypes_direct (i : FunctionInfo)
    (ordinary : i.boxedName = false ∨ i.signature.params.size ≤ LeanHeader.constants.closureMaxArgs) :
    i.argumentTypes = i.signature.params.toList.filterMapM fun p => do
      if Utf8.Expr.bytesIsVoid p.type then return none
      else return some (← ofImpureType p.type) := by
  rcases ordinary with plain | small
  · simp [argumentTypes, plain]
  · simp [argumentTypes, Nat.not_lt.mpr small]

/-- The pointer stored in a large boxed closure describes exactly the parameter
list emitted by the compiler. The size of the signature is unchanged. -/
theorem FunctionInfo.argumentTypes_packed (i : FunctionInfo)
    (ctx : Context) (d : Decl .impure) (same : i.signature.params.size = d.params.size)
    (abi : ctx.closureMaxArgs = LeanHeader.constants.closureMaxArgs)
    (box : i.boxedName = true) (large : ctx.closureMaxArgs < d.params.size) :
    i.argumentTypes = .ok [.pointer .leanObjectPointer] ∧
    ConstructorCorrespondence.emitDefinitionParameters ctx i d =
      .ok [⟨.pointer .leanObjectPointer, some "_args"⟩] := by
  have size : LeanHeader.constants.closureMaxArgs < i.signature.params.size := by
    rw [same, ← abi]
    exact large
  have nonempty : d.params.isEmpty = false :=
    Array.isEmpty_eq_false_iff.mpr (fun h => by simp [h] at large)
  constructor
  · simp [argumentTypes, box, size, Pure.pure, Except.pure]
  · simp [ConstructorCorrespondence.emitDefinitionParameters, nonempty, box, large, Pure.pure, Except.pure]

end CertiLean.EmitC.Direct
