/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Header

/-!
# Tests of the header reader

The checks of `FrontEnd.Header` on its text and on small header texts (`#guard` for the checks that
pass, `#guard_msgs` for the axioms; one example each):
- the module is elaborated by Lean 4.37, and each block of `Header.text` (the blocks between empty
  lines) is a part of the `lean.h` of the toolchain that elaborates it, read at elaboration time;
- `source` expands the text (with `SIZE_MAX` from `platform`) to the tokens of the text without its
  `#define` lines and with its one macro use, `LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT)` in
  `lean_usize_to_nat`, replaced by the text that `gcc -E` prints for it, so the typedefs and the 28
  functions are read as `gcc -E` prints them;
- macro replacement as `gcc -E -P` (GCC 11) prints it: an argument macro-replaced before it is
  substituted (`APPLY(PAIR)` with `PAIR` for `1, 2` calls `FIRST` with two arguments), a macro that
  names itself, directly or through another, replaced once (`A` stays `A`), a name from an argument
  not replaced within the replacement of its own macro (`F(F)(1)` is `F(1)`), and the empty
  argument list of a macro without parameters;
- the reader of the emitter's print (`FrontEnd.parse`) rejects the text, and the header reader
  reads its 5 typedefs and 28 functions;
- the header reader rejects an `#include` line, a macro call with another number of arguments than
  its macro has parameters, a `switch` and a member access (`->`), and the elaboration rejects a
  call of `__builtin_mul_overflow` and elaborates the same function without it;
- the axioms of the theorems of `FrontEnd.Header`, and of `text.toList_eq`, the equation of `text`
  to the list literal of its characters at which the kernel checks `functions_eq` (`chars` is
  `(platform ++ text).toList` by definition, so the checks of `text` and of `chars` concern one
  text).
-/

namespace CertiLean.FrontEnd.Header

open CertiLean.EmitC.Surface

#guard Lean.version.major == 4 && Lean.version.minor == 37 && Lean.version.patch == 0

-- each block of `text` is a part of the `lean.h` of the toolchain (no output when it is)
#guard_msgs in
#eval show IO Unit from do
  let some root := (← IO.appDir).parent | throw (IO.userError "no toolchain directory")
  let header ← IO.FS.readFile (root / "include" / "lean" / "lean.h")
  for block in (text.splitOn "\n\n").filter (· ≠ "") do
    if (header.splitOn block).length < 2 then
      throw (IO.userError s!"not a part of lean.h: {block}")

/-- The header text `a` expands to the tokens of the header text `b`. -/
def expandsTo (a b : String) : Bool :=
  match source a.toList, source b.toList with
  | .ok x, .ok y => x == y
  | _, _ => false

/-- The text that `gcc -E` prints for `LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT)` (LP64). -/
def gccLikely : String := "(__builtin_expect((n <= ((18446744073709551615UL) >> 1)), 1))"

-- the whole text: the text without its `#define` lines, its one macro use as `gcc -E` prints it
#guard (text.splitOn "LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT)").length == 2
#guard expandsTo (platform ++ text) (String.intercalate "\n" (((text.replace
    "LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT)" gccLikely).splitOn "\n").filter (!·.startsWith "#")))

-- macro replacement (each `b` is what `gcc -E -P` prints for `a`)
#guard expandsTo "#define PAIR 1, 2\n#define FIRST(x,y) x\n#define APPLY(x) FIRST(x)
static inline int f(void) { return APPLY(PAIR); }\n" "static inline int f(void) { return 1; }\n"
#guard expandsTo "#define A A\nstatic inline int f(void) { return A; }\n"
  "static inline int f(void) { return A; }\n"
#guard expandsTo "#define A B\n#define B A\nstatic inline int f(void) { return A; }\n"
  "static inline int f(void) { return A; }\n"
#guard expandsTo "#define F(x) x\nstatic inline int f(void) { return F(F)(1); }\n"
  "static inline int f(void) { return F(1); }\n"
#guard expandsTo "#define F() 7\nstatic inline int f(void) { return F(); }\n"
  "static inline int f(void) { return 7; }\n"

-- the reader of the emitter's print rejects the text; the header reader reads it
#guard (FrontEnd.parse text).toBool == false
#guard match source chars >>= parse with
  | .ok items => items.length == 33 && (definitions [] items).length == 28
  | .error _ => false
#guard functions.length == 28

-- still rejected: an `#include` line, a call with too few arguments, a `switch`, a member access
#guard (source "#include <stdint.h>\n".toList).toBool == false
#guard (source "#define FIRST(x,y) x
static inline int f(void) { return FIRST(1); }\n".toList).toBool == false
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
/-- info: 'CertiLean.FrontEnd.Header.text.toList_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms text.toList_eq
/-- info: 'CertiLean.FrontEnd.Header.functions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms functions_eq
/-- info: 'CertiLean.FrontEnd.Header.program_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_eq
/-- info: 'CertiLean.FrontEnd.Header.read_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_eq

end CertiLean.FrontEnd.Header
