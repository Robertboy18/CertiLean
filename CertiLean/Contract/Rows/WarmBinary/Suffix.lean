/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Int.ArithSmall

/-!
# The tail of a unary wrapper around a binary header function

The wrapper has one object parameter `arg`, and its second operand was read from a once cell into
the temporary `first`. `suffix` calls the binary function `callee` on `arg` and the local `saved`
into the temporary `second`, stores `second` in the local `result` and returns `result`. `suffix_returns` proves that the statements `save saved first` and `suffix`
return `.long c`. It needs the wrapper's parameter, locals and return type, `arg ≠ saved`, the call
target `callee` with two object parameters, and `Computes` of `callee` from `.long a` and `.long b`
to `.long c`, where `first` holds `.long b`. It holds for any words `a`, `b`, `c`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.WarmBinary

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain

/-- Names used by a unary wrapper that reads its second argument from a once cell. -/
structure Layout where
  arg : Clight.Ident
  saved : Clight.Ident
  result : Clight.Ident
  first : Clight.Ident
  second : Clight.Ident
  callee : Clight.Ident

/-- The object pointer type of the inline-header identifiers
(`Program.GeneratedMainInlineHeader.identifiers`), the type of the wrapper's parameter, locals and
result. -/
def ptr := InlineHeaderClight.objectPointerType Program.GeneratedMainInlineHeader.identifiers

/-- Assign the temporary `tmp` to the local variable `x`, both at type `ptr`. -/
def save (x tmp : Clight.Ident) : Clight.Statement :=
  .assign (.variable x ptr) (.tempVariable tmp ptr)

/-- After the initialization read, call the binary header and return its result. -/
def suffix (l : Layout) (callee : Clight.Function) : Clight.Statement :=
  .sequence (.sequence (.sequence .skip
    (.call (some l.second) (.variable l.callee (functionType callee))
      [.variable l.arg ptr, .variable l.saved ptr])) (save l.result l.second))
    (.sequence .skip (.return (some (.variable l.result ptr))))

variable {p : CheckedProgram} {r : Runtime.Interface} {fn callee : Clight.Function}

/-- The parameter reader recognizes the LP64 object pointer type. -/
theorem ptr_eq : Program.declarationTypeBEq ptr ptr = true := by decide +kernel

/-- The same continuation works for any words and any binary header that
computes the supplied result without assumptions on the caller memory. -/
theorem suffix_returns (l : Layout)
    (params : fn.parameters = [(l.arg, ptr)])
    (vars : fn.variables = [(l.saved, ptr), (l.result, ptr)])
    (ret : fn.returnType = ptr)
    (separate : l.arg ≠ l.saved)
    (target : CallTarget p fn l.callee callee)
    (types : callee.parameters.map Prod.snd = [ptr,ptr])
    (a b c : UInt64)
    (compute : Computes p r callee [.long a, .long b] (.long c))
    (temps : TempEnvironment (clightModel p r)) :
    CallsReturn p r fn (declaredParameterValue? fn.parameters [.long a])
      .skip [save l.saved l.first, suffix l callee] (temps.set l.first (.long b)) (.long c) := by
  have saved : (l.saved, ptr) ∈ fn.parameters ++ fn.variables := by simp [vars]
  have result : (l.result, ptr) ∈ fn.parameters ++ fn.variables := by simp [vars]
  have read : declaredParameterValue? (V := (clightModel p r).Value) fn.parameters
      [.long a] l.arg ptr = some (.long a) := by
    rw [params]
    exact declaredParameterValue?_cons_self _ _ ptr_eq
  refine .next (.assignDeclared (u := .long b) (v := .long b) saved (.pointer _ _)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next ?_))
  refine .sequence (.sequence (.sequence (.next (.call target ?_ compute (.next ?_)))))
  · intro m
    simp only [types, evalArgs?, evalExpr?, setDeclaredVariable, ite_eq_right separate, read,
      ite_true, ptr_eq]
    rfl
  refine .assignDeclared (u := .long c) (v := .long c) result (.pointer _ _)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) (.next (.sequence (.next ?_)))
  refine .tail (execStmt?_return_of_cast (model := clightModel p r) (u := Value.long c) ?_ ?_)
  · intro m
    simp [evalExpr?, setDeclaredVariable, ptr_eq]
  · intro m
    rw [ret]
    rfl

end CertiLean.Tactic.Header.WarmBinary
