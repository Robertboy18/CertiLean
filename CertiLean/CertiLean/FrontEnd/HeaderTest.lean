/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.FrontEnd.Header

/-!
# Tests of the header reader

The checks of `FrontEnd.Header` on its text and on small header texts (`#guard` for the checks that
pass, `#guard_msgs` for the axioms; one example each):
- the module is elaborated by Lean 4.35, and each block of `Header.text` (the blocks between empty
  lines) is a part of the `lean.h` of the toolchain that elaborates it, read at elaboration time;
- `source` expands `LEAN_LIKELY` and `LEAN_MAX_SMALL_NAT` in `lean_usize_to_nat` to the tokens of
  the text that `gcc -E` prints for that function (with `SIZE_MAX` from `platform`);
- the reader of the emitter's print (`FrontEnd.parse`) rejects the text, and the header reader
  reads its 5 typedefs and 27 functions;
- the header reader rejects an `#include` line, a macro that names itself, a `switch` and a member
  access (`->`), and the elaboration rejects a call of `__builtin_mul_overflow` and elaborates the
  same function without it;
- the axioms of the theorems of `FrontEnd.Header`.
-/

namespace CertiLean.FrontEnd.Header

open LeanCodegen.EmitC.Surface

#guard Lean.version.major == 4 && Lean.version.minor == 35

-- each block of `text` is a part of the `lean.h` of the toolchain (no output when it is)
#guard_msgs in
#eval show IO Unit from do
  let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain directory")
  let header ← IO.FS.readFile (root / "include" / "lean" / "lean.h")
  for block in (text.splitOn "\n\n").filter (· ≠ "") do
    if (header.splitOn block).length < 2 then
      throw (IO.userError s!"not a part of lean.h: {block}")

/-- The text that `gcc -E` prints for `lean_usize_to_nat` (`lean.h` of Lean 4.35, LP64). -/
def gccUsizeToNat : String :=
  "static inline lean_obj_res lean_usize_to_nat(size_t n) {
    if ((__builtin_expect((n <= ((18446744073709551615UL) >> 1)), 1)))
        return lean_box(n);
    else
        return lean_big_usize_to_nat(n);
}
"

/-- `xs` is a contiguous part of `ys`. -/
def contiguous (xs ys : List Read.Token) : Bool :=
  (List.range (ys.length + 1)).any fun i => xs.isPrefixOf (ys.drop i)

#guard match source chars, Read.lex gccUsizeToNat.toList with
  | .ok expanded, .ok printed => contiguous (layoutFree printed) expanded
  | _, _ => false

-- the reader of the emitter's print rejects the text; the header reader reads it
#guard (FrontEnd.parse text).toBool == false
#guard match source chars >>= parse with
  | .ok items => items.length == 32 && (definitions [] items).length == 27
  | .error _ => false
#guard functions.length == 27

-- still rejected: an `#include` line, a macro that names itself, a `switch`, a member access
#guard (source "#include <stdint.h>\n".toList).toBool == false
#guard (source "#define A A\nstatic inline int f(void) { return A; }\n".toList).toBool == false
#guard (source "static inline int f(int x) { switch (x) { default: return 0; } }\n".toList >>=
  parse).toBool == false
#guard (source "static inline int f(int * p) { return p->x; }\n".toList >>= parse).toBool == false

/-- The functions that the header reader reads from `s`; none when it rejects `s`. -/
def readOf (s : String) : List FunctionDefinition :=
  ((source s.toList >>= parse).toOption.map (definitions [])).getD []

-- the elaboration rejects a call of an overflow builtin and elaborates the function without it
#guard match readOf "static inline unsigned f(unsigned a, unsigned b, unsigned * r) {
    return __builtin_mul_overflow(a, b, r); }\n" with
  | [d] => (Elab.function (table false) (fun _ => none) d).isNone
  | _ => false
#guard match readOf "static inline unsigned f(unsigned a, unsigned b, unsigned * r) {
    return a; }\n" with
  | [d] => (Elab.function (table false) (fun _ => none) d).isSome
  | _ => false

/-- info: 'CertiLean.FrontEnd.Header.tokens_of_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tokens_of_parse
/-- info: 'CertiLean.FrontEnd.Header.functions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms functions_eq
/-- info: 'CertiLean.FrontEnd.Header.program_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_eq
/-- info: 'CertiLean.FrontEnd.Header.read_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_eq

end CertiLean.FrontEnd.Header
