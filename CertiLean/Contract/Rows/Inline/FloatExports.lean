/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.FloatConvert
public import CertiLean.Contract.Rows.Inline.FloatConvert
public import CertiLean.Contract.Scalar.Export
public import CertiLean.Simulation.Concrete.Call.Header
import all Init.Data.Float.Float32

/-!
# The scalar float exports of the runtime

The ten C++ symbols in runtime/object.cpp have fourteen rows, since
the projections to the Lean models and the constructors from them use
the same symbols as the bit conversions. Each row implements an existing
`ScalarOp` step. The call runs the Clight lowering of the builtins and
bit casts in the body, with no external contracts.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Floats

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source (RowKind)
open CertiLean.Source.Model (ScalarOp)

/-- The normalized runtime function of each row. -/
def implementation : ScalarOp → Clight.Function
  | .floatToBits | .floatToModel => Format.double.toBits
  | .floatOfBits | .floatOfModel => Format.double.ofBits
  | .floatIsNaN => Format.double.predicate .nan
  | .floatIsFinite => Format.double.predicate .finite
  | .floatIsInf => Format.double.predicate .infinity
  | .float32ToBits | .float32ToModel => Format.single.toBits
  | .float32OfBits | .float32OfModel => Format.single.ofBits
  | .float32IsNaN => Format.single.predicate .nan
  | .float32IsFinite => Format.single.predicate .finite
  | .float32IsInf => Format.single.predicate .infinity

def exported (op : ScalarOp) : Code where
  symbol := op.symbol
  function := implementation op

/-- Every word has an actual call computing the model result. The
statement uses only the pure bit function from the scalar contract. -/
theorem computes {p : CheckedProgram} {rt : Runtime.Interface} (op : ScalarOp)
    (ws : RowKind.Words op.row.arguments) :
    Computes p rt (implementation op) (Header.rowValues op.row.arguments ws)
      (Header.rowValue op.row.result (Contract.ScalarExport.text op ws)) := by
  cases op with
  | floatToBits | floatToModel => exact Format.double.toBits_computes ws.1
  | floatOfBits | floatOfModel => exact Format.double.ofBits_computes ws.1
  | floatIsNaN => exact Format.double.predicate_computes .nan ws.1
  | floatIsFinite => exact Format.double.predicate_computes .finite ws.1
  | floatIsInf => exact Format.double.predicate_computes .infinity ws.1
  | float32ToBits | float32ToModel => exact Format.single.toBits_computes ws.1
  | float32OfBits | float32OfModel => exact Format.single.ofBits_computes ws.1
  | float32IsNaN => exact Format.single.predicate_computes .nan ws.1
  | float32IsFinite => exact Format.single.predicate_computes .finite ws.1
  | float32IsInf => exact Format.single.predicate_computes .infinity ws.1

private def sample : ScalarOp → List CertiLean.Runtime.Value
  | .floatOfBits | .floatOfModel => [.scalar (.uint64 0)]
  | .float32OfBits | .float32OfModel => [.scalar (.uint32 0)]
  | .floatToBits | .floatToModel | .floatIsNaN | .floatIsFinite | .floatIsInf =>
    [.scalar (.floatBits 0)]
  | .float32ToBits | .float32ToModel | .float32IsNaN | .float32IsFinite | .float32IsInf =>
    [.scalar (.float32Bits 0)]

private theorem covered (op : ScalarOp) :
    Covers (ScalarOp.table.Step op) Untied (exported op) := by
  have decodes : ∃ ws, RowKind.words? op.row.arguments (sample op) = some ws := by
    cases op <;> exact ⟨_, rfl⟩
  obtain ⟨ws, decoded⟩ := decodes
  refine Sample.covers (by cases op <;> decide +kernel) (by cases op <;> decide +kernel)
    Sample.untied ⟨sample op, _, .scalar (op.row.result.scalar (Contract.ScalarExport.text op ws)),
      ⟨rfl, ?_⟩, by cases op <;> passes⟩
  simp only [Source.Row.call, decoded, Option.bind_some, Contract.ScalarExport.eval_eq_text,
    Option.map_some]

/-- **All scalar float exports implement their source table.** The step
decodes the actual arguments, so the execution is tied to the operation
and its source words. No external classifier or cast contract is used. -/
@[inline_family ScalarOp.all ScalarOp.name]
theorem exported_refines (op : ScalarOp) :
    Refines (ScalarOp.table.Step op) Untied (exported op) := by
  refine refines_of_reads untied_keeps (fun taken => taken.1) ?_
    (by simp [exported]) (covered op)
  rintro p rt ids ghost _ _ _ args state final result ⟨_, called⟩ reserved a m vs _ _ related
  simp only [Source.Row.call, Option.bind_eq_some_iff, Option.map_eq_some_iff] at called
  obtain ⟨ws, decoded, output, value, rfl⟩ := called
  obtain rfl := Option.some.inj ((Contract.ScalarExport.eval_eq_text op ws).symm.trans value)
  obtain rfl := Header.argumentValues_of_words? decoded related
  exact ⟨_, (computes op ws).reads m, Header.rowValue_related a _ _⟩

end CertiLean.Tactic.Header.Inline.Floats
