/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# The LCNF result types of number calls

The bounded conversions, hashes and platform flags return a word. Each other operation
returns a tagged value or a pointer to a fresh MPZ object.
-/

@[expose] public section

namespace CertiLean.Source.ScalarKind

open Lean
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- The impure type of the words of a kind. -/
def typeName : ScalarKind → Name
  | .uint8 => ``UInt8
  | .uint16 => ``UInt16
  | .uint32 => ``UInt32
  | .uint64 => ``UInt64
  | .usize => ``USize

/-- A word has the generated value type of its kind. -/
theorem generatedValueType (kind : ScalarKind) (word : kind.Word) :
    GeneratedValueType (.scalar (kind.scalar word)) (.const kind.typeName []) := by
  cases kind <;> exact .scalar _

end CertiLean.Source.ScalarKind

namespace CertiLean.Source.Model.NumberOp

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation

/-- The word type of the operations that return an unboxed word. -/
def resultScalar : NumberOp → Option Name
  | .ofNatLT w => some w.kind.typeName
  | .mixHash w => some w.kind.typeName
  | .platformFlag _ => some ``UInt8
  | .constant q => if q.isBool then some ``UInt8 else none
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
  | trailingZeros | natTrailingZeros =>
    obtain ⟨_, _, -, -, -, evaluation⟩ := step
    cases evaluation with
    | natImmediate => exact .tagged _ _ typed
    | natMPZ => exact .heap _ _ typed
  | toInt => obtain ⟨_, -, result⟩ := step; exact integer typed result
  | negSucc => obtain ⟨_, _, _, -, -, -, result⟩ := step; exact integer typed result
  | ofNatLT w =>
    obtain ⟨_, _, _, -, -, _, -, rfl⟩ := step
    obtain rfl : type = .const w.kind.typeName [] := typed
    exact w.kind.generatedValueType _
  | mixHash w =>
    obtain ⟨_, _, -, -, rfl⟩ := step
    obtain rfl : type = .const w.kind.typeName [] := typed
    exact w.kind.generatedValueType _
  | platformBits =>
    obtain ⟨-, -, rfl⟩ := step
    exact .tagged _ _ typed
  | platformFlag =>
    obtain ⟨-, -, rfl⟩ := step
    obtain rfl : type = .const ``UInt8 [] := typed
    exact .scalar _
  | constant q =>
    obtain ⟨-, -, rfl⟩ := step
    cases q
    all_goals first
      | exact .tagged _ _ typed
      | obtain rfl : type = .const ``UInt8 [] := typed; exact .scalar _

end CertiLean.Source.Model.NumberOp
