import CertiLean.Contract.Answer
import CertiLean.Contract.Registry
import CertiLean.Tactic.Certify.Byte.WriteCalls

/-! Print the table of foreign calls (`Source.Model.foreignCalls`) as a C header for `calls.c`. Before the table there is
one comment for each row with the C types of its contract, `symbol|name|result|parameters`, which `sources.py` reads.
The rows at which other threads act (`ForeignCall.concurrent`), the calls on tasks and promises and those that start or
end work of the event loop, are called by `tasks.c`. `values.c` calls the typed primitives on numbers and kernel data. -/

open CertiLean.Source.Model CertiLean.CompCert.V318

/-- The bytes of a scalar in a constructor object. -/
def bytes : CertiLean.Source.ScalarKind → Nat
  | .uint8 => 1 | .uint16 => 2 | .uint32 => 4 | .uint64 => 8 | .usize => 8

/-- A shape as text: `#n` is the boxed number `n`, `<n` a boxed number below `n`, `wb<n` a scalar of `b` bytes below `n`,
`S` a string, `B` a byte array, `X` a handle (`X!` with an atomic count), `T` a task (`T!` with a second reference of
the task manager), `P` a promise (`P!` with an atomic count), `[l|s]` an array and `(t:fields;scalars)` a constructor.
A slash separates alternatives. -/
partial def shape : Shape → String
  | .nullary n => s!"#{n}" | .small n => s!"<{n}" | .scalar k n => s!"w{bytes k}<{n}"
  | .integer => "Z" | .natural => "N" | .text => "S" | .bytes => "B" | .external s => if s then "X!" else "X"
  | .array l e => s!"[{(l.map toString).getD "*"}|{shape e}]"
  | .node t fs sc =>
      s!"({t}:{" ".intercalate (fs.map shape)};{",".intercalate (sc.map fun (w, b) => s!"{w}<{b}")})"
  | .either a b => s!"{shape a}/{shape b}"
  | .task kept => if kept then "T!" else "T" | .promise shared => if shared then "P!" else "P"

/-- A parameter as text: `@` borrowed, `!` owned, `h` a handle, `g` an object that a new task takes over, `l` one that
the event loop takes over or the function releases, `t` a borrowed task and `d` borrowed inductive data. -/
def param : ForeignParam → String
  | .erased => "_" | .scalar k n => s!"w{bytes k}<{n}" | .borrowed s => s!"@{shape s}" | .owned s => s!"!{shape s}"
  | .handle _ => s!"h{CertiLean.Runtime.SpecialTag.external.encode}" | .given => "g" | .task => "t"
  | .borrowedData _ => "d"
  | .sent s => s!"l{shape s}"

/-- A C type of a contract. -/
def ctype : Clight.CType → String
  | .int .i8 .unsigned _ => "uint8_t" | .int .i8 .signed _ => "int8_t" | .int .i16 .unsigned _ => "uint16_t"
  | .int .i16 .signed _ => "int16_t" | .int .i32 .unsigned _ => "uint32_t" | .int .i32 .signed _ => "int32_t"
  | .long .unsigned _ => "uint64_t" | .long .signed _ => "int64_t" | .pointer .. => "lean_object*" | _ => "?"

#eval do
  for c in foreignCalls do
    let s := Concrete.Runtime.Contract.foreignSpec c
    IO.println s!"// {s.name}|{c.name}|{ctype s.result}|{",".intercalate (s.arguments.map ctype)}"
  let called := foreignCalls.filter fun c =>
    !(ForeignCall.concurrent c) && !Lean.Name.isPrefixOf `Lean c.name && !Lean.Name.isPrefixOf `UInt64 c.name
  for c in called do IO.println s!"extern lean_object* {c.symbol}();"
  IO.println "static const Row rows[] = {"
  for c in called do
    let params := ", ".intercalate ((c.visible.map fun p => s!"\"{param p}\"") ++ ["0"])
    IO.println s!"\{\"{c.name}\", (void*){c.symbol}, \{{params}}, \"{shape c.result}\"},"
  IO.println "};"

-- Check the full entries, including their rules. Comparing the external names alone
-- would allow a caller to substitute a different postcondition at the call site.
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.Tactic.Certify in
example : contract_rows% [ByteArray.copySlice, ByteArray.emptyWithCapacity, ByteArray.push] =
    [ByteWrite.entry .copySlice, ByteWrite.entry .empty, ByteWrite.entry .push] := rfl
