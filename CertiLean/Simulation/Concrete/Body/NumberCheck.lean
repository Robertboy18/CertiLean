/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# The LCNF result types of number calls

The proof-taking conversion and the hash functions return a word. Each other operation
returns a tagged value or a pointer to a fresh MPZ object.
-/

namespace CertiLean.Source.Model.NumberOp

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- The word type of the operations that return an unboxed word. -/
def resultScalar : NumberOp → Option Name
  | .ofNatLT | .mixHash .w64 => some ``UInt64
  | .mixHash .w32 => some ``UInt32
  | _ => none

/-- A built integer has the object representation expected by the caller. -/
private theorem integer {s s' r i} {type : Expr} (typed : ExternResultType none type)
    (built : IntResult s i s' r) : GeneratedValueType r type := by
  rcases built with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact .tagged _ _ typed
  · exact .heap _ _ typed

/-- Every source step returns a value matching the type checked at its call site. -/
theorem generatedValueType {op : NumberOp} {arguments state finalState result} {type : Expr}
    (typed : ExternResultType op.resultScalar type)
    (step : op.Step arguments state finalState result) : GeneratedValueType result type := by
  cases op with
  | trailingZeros =>
    obtain ⟨_, _, -, -, -, evaluation⟩ := step
    cases evaluation with
    | natImmediate => exact .tagged _ _ typed
    | natMPZ => exact .heap _ _ typed
  | toInt => obtain ⟨_, -, result⟩ := step; exact integer typed result
  | negSucc => obtain ⟨_, _, _, -, -, -, result⟩ := step; exact integer typed result
  | ofNatLT =>
    obtain ⟨_, _, _, -, -, _, -, rfl⟩ := step
    have scalar : type = ImpureType.uint64 := typed
    subst scalar
    exact .scalar _
  | mixHash w =>
    obtain ⟨_, _, -, -, rfl⟩ := step
    cases w with
    | w64 =>
      obtain rfl : type = ImpureType.uint64 := typed
      exact .scalar _
    | w32 =>
      obtain rfl : type = ImpureType.uint32 := typed
      exact .scalar _

end CertiLean.Source.Model.NumberOp
