/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Header.Inline.UIntDefinitions
import CertiLean.Contract.Rows.Inline.Strings
import CertiLean.Contract.Rows.Inline.ScalarArrays

/-!
# Compare the scalar Clight bodies with the installed lean.h

Render each integer-only body as a second C function. The harness compares the
return values on the same inputs, exhaustively for operands of at most one byte.
Unsupported statements in a selected function are errors. This checks compiled
examples, independently of the proofs of the Clight semantics.
-/

namespace CertiLean.Audit.HeaderBodies
open CertiLean.CompCert.V318 Clight CertiLean.EmitC.UIntHeaderClight

def integer : CType → Bool
  | .int .. | .long .. => true
  | _ => false

def width : CType → Nat
  | .int .ibool .. => 1
  | .int .i8 .. => 8
  | .int .i16 .. => 16
  | .int .i32 .. => 32
  | _ => 64

def ctype (ty : CType) : String :=
  match ty with
  | .int .ibool .. => "_Bool"
  | .int _ sign _ | .long sign _ =>
    (match sign with | .signed => "" | .unsigned => "u") ++ s!"int{width ty}_t"
  | _ => "unsupported_type"

def op : BinaryOperation → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .and => "&" | .or => "|" | .xor => "^" | .shiftLeft => "<<" | .shiftRight => ">>"
  | .equal => "==" | .notEqual => "!=" | .less => "<" | .greater => ">"
  | .lessEqual => "<=" | .greaterEqual => ">="

def expr : Expr → String
  | .constInt n t => s!"(({ctype t}){n}U)"
  | .constLong n t => s!"(({ctype t}){n}ULL)"
  | .tempVariable n _ | .variable n _ => s!"v{n.toNat}"
  | .unary u e _ =>
    let s := match u with
      | .notBool => "!" | .notInt => "~" | .neg => "-" | .absFloat => "unsupported_unary"
    s!"({s}{expr e})"
  | .binary b l r _ => s!"({expr l} {op b} {expr r})"
  | .cast e t => s!"(({ctype t}){expr e})"
  | .sizeOf t _ => s!"sizeof({ctype t})"
  | _ => "unsupported_expression"

def body : Statement → String
  | .skip => ";"
  | .sequence a b => body a ++ body b
  | .setTemp n v => s!"v{n.toNat} = {expr v};"
  | .assign l r => s!"{expr l} = {expr r};"
  | .loop b inc => "for (;;) {" ++ body b ++ body inc ++ "}"
  | .break => "break;"
  | .ifThenElse c a b => "if (" ++ expr c ++ ") {" ++ body a ++ "} else {" ++ body b ++ "}"
  | .return (some v) => s!"return {expr v};"
  | _ => "#error unsupported statement"

def binding (p : Ident × CType) : String := s!"{ctype p.2} v{p.1.toNat}"

open CertiLean.Tactic.Header.Inline CertiLean.Runtime.Header.Inline

/-- Use the offsets from the same rows that the Clight proofs consume. -/
def member (row : Code) (shape : ObjectBody.Shape) (name symbol : String) : IO String := do
  let [field] := row.fields | throw <| IO.userError row.symbol
  let ident := CertiLean.EmitC.LP64ClightContext.sourceIdentifier
  unless field.struct == ident shape.struct && field.name == ident name do
    throw <| IO.userError s!"unexpected field in {row.symbol}"
  let tag := match shape with
    | .array => "LeanArray"
    | .sarray => "LeanScalarArray"
    | .string => "LeanString"
  return s!"MEMBER({shape.struct}, {tag}, {name}, {field.offset}, {symbol});"

#eval show IO Unit from do
  let mut calls := #[]
  for d in definitions ++ strictDefinitions do
    let f := d.function fun s => FrontendHelpers.positiveAdvance .one (d.names.idxOf s)
    unless integer f.returnType && f.parameters.all (integer ·.2) do continue
    unless f.parameters.length == 1 || f.parameters.length == 2 do throw <| IO.userError d.symbol
    let some a := f.parameters.head? | throw <| IO.userError d.symbol
    let arity := f.parameters.length
    let args := if arity == 1 then "x" else "x,y"
    let bits := max (width a.2) (width (f.parameters.getLast?.getD a).2)
    let declarations := String.join ((f.variables ++ f.temporaries).map fun v => binding v ++ ";")
    let parameters := String.intercalate "," (f.parameters.map binding)
    IO.println <| "static " ++ ctype f.returnType ++ " model_" ++ d.symbol ++ "(" ++ parameters ++
      ") {" ++ declarations ++ body f.body ++ "}"
    calls := calls.push s!"COMPARE({d.symbol}, {arity}, {bits}, ({args}));"
  if calls.isEmpty then throw <| IO.userError "no integer bodies"
  calls := calls ++ #[
    ← member CertiLean.Tactic.Header.Inline.Array.usize .array "m_size" "lean_array_size",
    ← member CertiLean.Tactic.Header.Inline.Array.ugetBorrowed .array "m_data" "lean_array_cptr",
    ← member CertiLean.Tactic.Header.Inline.ScalarArray.usize .sarray "m_size" "lean_sarray_size",
    ← member (ScalarArray.get .byte .word) .sarray "m_data" "lean_sarray_cptr",
    ← member CertiLean.Tactic.Header.Inline.String.byteSize .string "m_size" "lean_string_size",
    ← member CertiLean.Tactic.Header.Inline.String.length .string "m_length" "lean_string_len",
    ← member CertiLean.Tactic.Header.Inline.String.getByte .string "m_data" "lean_string_cstr"]
  IO.println <| "int main(void) {\n" ++ String.intercalate "\n" calls.toList ++
    "\nprintf(\"%u header functions, %llu comparisons\\n\", bodies, checks); return 0; }"

end CertiLean.Audit.HeaderBodies
