import CertiLean.Contract.Answer

/-! Print the table of foreign calls (`Source.Model.foreignCalls`) as a C header for `calls.c`. Before the table there is
one comment for each row with the C types of its contract, `symbol|name|result|parameters`, which `sources.py` reads. -/

open CertiLean.Source.Model CertiLean.CompCert.V318

/-- The bytes of a scalar in a constructor object. -/
def bytes : CertiLean.Source.ScalarKind → Nat
  | .uint8 => 1 | .uint16 => 2 | .uint32 => 4 | .uint64 => 8 | .usize => 8

/-- A shape as text: `#n` is the boxed number `n`, `<n` a boxed number below `n`, `wb<n` a scalar of `b` bytes below `n`,
`S` a string, `B` a byte array, `X` a handle (`X!` with an atomic count), `[l|s]` an array and `(t:fields;scalars)` a
constructor. A slash separates alternatives. -/
partial def shape : Shape → String
  | .nullary n => s!"#{n}" | .small n => s!"<{n}" | .scalar k n => s!"w{bytes k}<{n}"
  | .integer => "Z" | .natural => "N" | .text => "S" | .bytes => "B" | .external s => if s then "X!" else "X"
  | .array l e => s!"[{(l.map toString).getD "*"}|{shape e}]"
  | .node t fs sc =>
      s!"({t}:{" ".intercalate (fs.map shape)};{",".intercalate (sc.map fun (w, b) => s!"{w}<{b}")})"
  | .either a b => s!"{shape a}/{shape b}"

/-- A parameter as text: `@` borrowed, `!` owned, `h` a handle. -/
def param : ForeignParam → String
  | .erased => "_" | .scalar k n => s!"w{bytes k}<{n}" | .borrowed s => s!"@{shape s}" | .owned s => s!"!{shape s}"
  | .handle _ => s!"h{CertiLean.Runtime.SpecialTag.external.encode}"

/-- A C type of a contract. -/
def ctype : Clight.CType → String
  | .int .i8 .unsigned _ => "uint8_t" | .int .i8 .signed _ => "int8_t" | .int .i16 .unsigned _ => "uint16_t"
  | .int .i16 .signed _ => "int16_t" | .int .i32 .unsigned _ => "uint32_t" | .int .i32 .signed _ => "int32_t"
  | .long .unsigned _ => "uint64_t" | .long .signed _ => "int64_t" | .pointer .. => "lean_object*" | _ => "?"

#eval do
  for c in foreignCalls do
    let s := Concrete.Runtime.Contract.foreignSpec c
    IO.println s!"// {s.name}|{c.name}|{ctype s.result}|{",".intercalate (s.arguments.map ctype)}"
  for c in foreignCalls do IO.println s!"extern lean_object* {c.symbol}();"
  IO.println "static const Row rows[] = {"
  for c in foreignCalls do
    let params := ", ".intercalate ((c.visible.map fun p => s!"\"{param p}\"") ++ ["0"])
    IO.println s!"\{\"{c.name}\", (void*){c.symbol}, \{{params}}, \"{shape c.result}\"},"
  IO.println "};"
