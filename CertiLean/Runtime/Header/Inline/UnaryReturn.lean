/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Laws
public import CertiLean.Runtime.Header.Inline.Eval
public import CertiLean.Runtime.Header.Inline.UInt

/-!
# The run of a one-parameter header function

`unary_return_steps` covers `UIntHeaderClight.unaryFunction type returnType parameter expression`,
the Clight function with the single parameter `parameter : type`, no local variables or
temporaries, and the body `return expression;`. Its premises: `type` is passed by value, `argument`
is already cast to `type`, and the return statement returns `result` (`execStmt?`) for every
variable reader that gives `argument` for `parameter` at `type`, in every temporary environment and
memory. Then the call of the function on `argument` returns `result` in two silent steps of the
CompCert 3.18 Clight1 semantics (function entry and return), for every continuation, and keeps
every existing block.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC.UIntHeaderClight (unaryFunction)

/-- Enter a unary header helper and return its checked expression without changing caller blocks. -/
theorem unary_return_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {parameter : Clight.Ident} {type returnType : Clight.CType} {expression : Clight.Expr}
    {argument result : Value} (byValue : ClightSemantics.ByValueType type)
    (canonical : ClightSemantics.CastedValue (clightModel program runtime) type argument)
    (body : ∀ reader temps memory, reader parameter type = some argument →
      execStmt? (clightModel program runtime) reader returnType memory
        (.return (some expression)) temps = some (.returned result)) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      ClightSemantics.Steps (clightModel program runtime)
        (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (unaryFunction type returnType parameter expression))
          [argument] continuation initial) [runtime.emptyTrace, runtime.emptyTrace]
        (.returning result continuation.callContinuation final) := by
  classical
  let fn := unaryFunction type returnType parameter expression
  obtain ⟨locals, temps, memory, entry⟩ :=
    Laws.functionEntry_nonempty program runtime fn [argument] initial
      (by simp [fn, unaryFunction]) (by simpa [fn, unaryFunction] using byValue) rfl
  obtain ⟨block, lookup, load⟩ := entry.singletonParameterDereference rfl rfl
    ((Laws.byValueAssignment program runtime).byValueReadback byValue canonical)
  let reader (name : Clight.Ident) (requested : Clight.CType) : Option Value :=
    if name = parameter ∧ requested = type then some argument else none
  have sound : ∀ name requested value, reader name requested = some value →
      ClightSemantics.EvalExpr (clightModel program runtime) locals temps memory
        (.variable name requested) value := by
    intro name requested value read
    simp only [reader] at read
    split at read
    · next same =>
      obtain ⟨rfl, rfl⟩ := same
      cases read
      exact .lvalue (.local lookup) load
    · cases read
  have checked := body reader temps memory (by simp [reader])
  simp only [execStmt?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
  obtain ⟨value, evaluated, converted, cast, same⟩ := checked
  cases same
  obtain ⟨final, free, preserved⟩ := Memory.functionEntry_freeLocals program runtime entry
  exact ⟨final, preserved, fun _ => .cons (.internalFunction entry)
    (.single (.returnSome (evalExpr?_sound sound evaluated) cast free))⟩

end CertiLean.Runtime.Header.Inline
