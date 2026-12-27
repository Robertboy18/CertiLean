/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Witness
import CertiLeanAsm.FrontEnd.ReadTest
import CertiLean.Tactic.Certify.Record

/-!
# Tests of the elaboration on readings

`Elab` elaborates the readings (`parseChars`, `readFile`) of the C texts below, as the front-end
instances do, and each `#guard` checks the result by compiled code (no kernel; one example each):
* precedence: the readings of `return 1 + 2 * 3;` and of `return (1 + 2) * 3;` elaborate to the
  sum of `1` and a product and to the product of a sum and `3`, as C reads them;
* scopes: two blocks that each declare `_tmp_0` give the variables `_tmp_0` and `_tmp_0__1`, each
  use resolving to the declaration of its block; a declaration in an inner block of a name of the
  outer block gives a new variable, and the outer one is in scope again after the block; a block
  that declares a name twice is `none`; `swapTwice`, whose two self tail calls Lean 4.35 emits as
  two blocks that each declare `_tmp_0`, `_tmp_1` and `_tmp_2`, elaborates (with the globals of
  its Clight program) to a function whose variables are distinct;
* brace initializers: `uint8_t a[] = {x, y};` elaborates to the variable `a` of type `uint8_t[2]`
  and the assignments `a[0] = x;` and `a[1] = y;`; a brace initializer with fewer elements than its
  array (which CompCert completes with zeros) and one of a scalar are `none`;
* the embedding of Clight: `t = f(); return t + 1;` embeds to `return f() + 1;`, and the embedding
  is `none` at `t = f(); return t + t;` (two reads), at `t = f(); return 0;` (no read), at
  `t = f(); return x + t;` (a read of memory beside the call) and at `t = x; g(); return t;` (a
  call between the set and the read); an `if` whose branches set one temporary as SimplExpr
  translates `&&`, `||` and `?:` embeds to these (`f() && x`, `x || f()`, `x ? f() : 1`), and it
  is `none` when the branches set two temporaries, when a branch has another effect, at a constant
  other than SimplExpr's, and at a read of memory beside a call; the whole Clight program of
  `swapTwice`, whose `lean.h` comparisons set a temporary in this way, elaborates;
* calls of `lean.h` functions: a call elaborates at the type of the definition of its function in
  the Clight program. `optionOr0`, whose C text calls `lean_obj_tag`, `lean_ctor_get` and
  `lean_unbox`, elaborates with the globals of its Clight program at the inline-closure header,
  which defines these as internal functions, and is `none` with those of its Clight program
  without that header, which has no definition at the identifiers of `lean_obj_tag` and
  `lean_ctor_get`;
* the reader corpus: of the 10 function definitions of the C files of `ReadTest`, 7 elaborate with
  the globals of the Clight program of `swapTwice` (the one that passes 17 arguments in a local
  array with a brace initializer among them), whose header does not define `lean_ctor_get` and
  `lean_obj_tag`; the others call them. With the globals of the Clight program of `optionOr0`
  instead, all three elaborate: the two in the files `getOr0` and `body`, and the one of `clight`,
  which also calls `lean_is_exclusive`, defined at that header.
-/

namespace CertiLean.FrontEnd.ElabTest

open CertiLean.EmitC
open CompCert4Lean CompCert4Lean.Cfrontend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt

/-- Whether `a` and `b` have the same `Lean.Expr` (equality that compiled code decides). -/
def same {α} [Lean.ToExpr α] (a b : α) : Bool := Lean.toExpr a == Lean.toExpr b

/-- The Clight program without definitions. -/
def noProgram : Clight.program := ⟨[], [], .xH, [], _, rfl⟩

/-- The CompCert C function of the first function definition of the reading of `text`, with the
globals of the reading and of `q` in scope. -/
def elaborated (q : Clight.program) (text : String) : Option Csyntax.function := do
  let unit ← (parseChars text.toList).toOption
  let d ← (Elab.definitions unit).head?
  Elab.function (table false) (Elab.globals (table false) unit q) d

/-! ## Precedence -/

/-- The C type `int`. -/
abbrev int : Ctypes.type := Ctypes.type_int32s

/-- The integer constant `n` of type `int`. -/
def constant (n : Nat) : Csyntax.expr := .Eval (Elab.integer n int) int

/-- A function that returns `1 + 2 * 3`. -/
def sumText : String := "uint32_t f(uint32_t x){\nreturn 1 + 2 * 3;\n}\n"

/-- A function that returns `(1 + 2) * 3`. -/
def productText : String := "uint32_t f(uint32_t x){\nreturn (1 + 2) * 3;\n}\n"

#guard same ((elaborated noProgram sumText).map (·.fn_body))
  (some (.Sreturn (some (.Ebinop .Oadd (constant 1)
    (.Ebinop .Omul (constant 2) (constant 3) int) int))) : Option Csyntax.statement)

#guard same ((elaborated noProgram productText).map (·.fn_body))
  (some (.Sreturn (some (.Ebinop .Omul
    (.Ebinop .Oadd (constant 1) (constant 2) int) (constant 3) int))) : Option Csyntax.statement)

#guard !same (elaborated noProgram sumText) (elaborated noProgram productText)

/-! ## Scopes -/

/-- The C type `uint8_t`. -/
abbrev u8 : Ctypes.type := .Tint .I8 .Unsigned Ctypes.noattr

/-- The identifier of `name` (`xH` if the table has none). -/
def identOf (name : String) : positive := ((table false).ident name).getD .xH

/-- The variable `name` of type `uint8_t`. -/
def var (name : String) : Csyntax.expr := .Evar (identOf name) u8

/-- The read of the variable `name` of type `uint8_t`. -/
def get (name : String) : Csyntax.expr := .Evalof (var name) u8

/-- `l = r;` at type `uint8_t`. -/
def assign (l r : String) : Csyntax.statement := .Sdo (.Eassign (var l) (get r) u8)

/-- Two blocks that each declare `_tmp_0`, the shape of two tail-call blocks. -/
def twoBlocks : String :=
  "uint8_t g(uint8_t x, uint8_t y){\n{\nuint8_t _tmp_0 = y;\nx = _tmp_0;\n}\n\
  {\nuint8_t _tmp_0 = x;\ny = _tmp_0;\n}\nreturn x;\n}\n"

#guard (parseChars twoBlocks.toList).toOption.map Surface.TranslationUnit.render == some twoBlocks

#guard same (elaborated noProgram twoBlocks)
  (some { fn_return := u8, fn_callconv := Common.AST.cc_default
          fn_params := [(identOf "x", u8), (identOf "y", u8)]
          fn_vars := [(identOf "_tmp_0", u8), (identOf "_tmp_0__1", u8)]
          fn_body := Elab.sequence [Elab.sequence [assign "_tmp_0" "y", assign "x" "_tmp_0"],
            Elab.sequence [assign "_tmp_0__1" "x", assign "y" "_tmp_0__1"],
            .Sreturn (some (get "x"))] })

/-- An inner block that declares the name `a` of the outer block. -/
def innerBlock : String :=
  "uint8_t h(uint8_t x, uint8_t y){\nuint8_t a = x;\n{\nuint8_t a = y;\ny = a;\n}\nx = a;\n\
  return x;\n}\n"

#guard same (elaborated noProgram innerBlock)
  (some { fn_return := u8, fn_callconv := Common.AST.cc_default
          fn_params := [(identOf "x", u8), (identOf "y", u8)]
          fn_vars := [(identOf "a", u8), (identOf "a__1", u8)]
          fn_body := Elab.sequence [assign "a" "x",
            Elab.sequence [assign "a__1" "y", assign "y" "a__1"], assign "x" "a",
            .Sreturn (some (get "x"))] })

/-- A block that declares `a` twice. -/
def twice : String := "uint8_t r(uint8_t x){\nuint8_t a = x;\nuint8_t a = x;\nreturn a;\n}\n"

#guard (parseChars twice.toList).toOption.isSome
#guard (elaborated noProgram twice).isNone

/-- Two self tail calls in two branches, each of which Lean 4.35 emits as a block that declares
`_tmp_0`, `_tmp_1` and `_tmp_2` (`emitTailCall`: an argument is a parameter that an earlier one
overwrites). -/
def swapTwice (x y : UInt8) : Nat → UInt8
  | 0 => x
  | n + 1 => if n % 2 == 0 then swapTwice y x n else swapTwice (y + 1) x n

certilean_record swapTwice

/-- The unit of the C file of `swapTwice`. -/
def swapUnit : Surface.TranslationUnit := unitOf swapTwice.certified.record false

/-- The Clight program of the C file of `swapTwice`, with the CompCert helpers, the header and the
declarations of the initializers. -/
def swapProgram : Clight.program :=
  Entry.clight (fun input _ _ => Declarations.extend input
      ((Declarations.initializers swapTwice.certified.record).getD []))
    (Entry.target swapTwice.certified.record 0 false false)

/-- The CompCert C function of `swapTwice`: the elaboration of its definition in the reading of its
C file, with the globals of the reading and of `swapProgram` in scope. -/
def swapFunction : Option Csyntax.function := do
  let reading ← (parseChars swapUnit.render.toList).toOption
  let d ← (Elab.definitions reading).find? (·.name.endsWith "swapTwice")
  Elab.function (table false) (Elab.globals (table false) reading swapProgram) d

-- the text declares `_tmp_0` in two blocks
#guard (swapUnit.render.splitOn " _tmp_0 = ").length == 3

#guard (swapFunction.map fun f =>
  let xs := f.fn_vars.map (·.1)
  xs.eraseDups.length == xs.length &&
    ["_tmp_0", "_tmp_1", "_tmp_2", "_tmp_0__1", "_tmp_1__1", "_tmp_2__1"].all
      (xs.contains <| identOf ·)) == some true

/-! ## The embedding of Clight -/

/-- The identifiers of the Clight tests: the functions `f` and `g`, the temporaries `t` and `u`,
the variable `x`. -/
def fId : positive := .xO .xH
def gId : positive := .xI .xH
def tId : positive := .xH
def uId : positive := .xO (.xO .xH)
def xId : positive := .xI (.xO .xH)

/-- The type of `int f(void)`. -/
def fType : Ctypes.type := .Tfunction [] int Common.AST.cc_default

/-- The Clight function `int (void)` of body `body`, with the variable `x` and the temporaries
`t` and `u`. -/
def clightFunction (body : Clight.statement) : Clight.function :=
  { fn_return := int, fn_callconv := Common.AST.cc_default, fn_params := [],
    fn_vars := [(xId, int)], fn_temps := [(tId, int), (uId, int)], fn_body := body }

/-- `t = f();`. -/
def setCall : Clight.statement := .Scall (some tId) (.Evar fId fType) []

/-- The read of `t`, of `u` and of `x`, and the constants `0` and `1`. -/
def readT : Clight.expr := .Etempvar tId int
def readU : Clight.expr := .Etempvar uId int
def readX : Clight.expr := .Evar xId int
def zero : Clight.expr := .Econst_int (Lib.Integers.Int.repr (Z.of_nat 0)) int
def one : Clight.expr := .Econst_int (Lib.Integers.Int.repr (Z.of_nat 1)) int

/-- `return a;`. -/
def ret (a : Clight.expr) : Clight.statement := .Sreturn (some a)

/-- The embedding of `body`. -/
def embedded (body : Clight.statement) : Option Csyntax.statement :=
  (Elab.embedFunction (clightFunction body)).map (·.fn_body)

/-- `f()` in CompCert C. -/
def callF : Csyntax.expr := .Ecall (.Evalof (.Evar fId fType) fType) .Enil int

-- `t = f(); return t + 1;` is `return f() + 1;`
#guard same (embedded (.Ssequence setCall (ret (.Ebinop .Oadd readT one int))))
  (some (.Sreturn (some (.Ebinop .Oadd callF
    (.Eval (.Vint (Lib.Integers.Int.repr (Z.of_nat 1))) int) int))))

-- `t = f(); u = t + 1; return u;` is `return f() + 1;`
#guard same (embedded (.Ssequence setCall
    (.Ssequence (.Sset uId (.Ebinop .Oadd readT one int)) (ret readU))))
  (some (.Sreturn (some (.Ebinop .Oadd callF
    (.Eval (.Vint (Lib.Integers.Int.repr (Z.of_nat 1))) int) int))))

-- `t = f(); return t + t;`: two reads
#guard (embedded (.Ssequence setCall (ret (.Ebinop .Oadd readT readT int)))).isNone

-- `t = f(); return 0;`: no read
#guard (embedded (.Ssequence setCall (ret zero))).isNone

-- `t = f(); return x + t;`: a read of `x` beside the call
#guard (embedded (.Ssequence setCall (ret (.Ebinop .Oadd readX readT int)))).isNone

-- `t = f(); u = x; return t + u;`: a read of `x` beside the call
#guard (embedded (.Ssequence setCall
    (.Ssequence (.Sset uId readX) (ret (.Ebinop .Oadd readT readU int))))).isNone

-- `t = x; g(); return t;`: a call between the set and the read
#guard (embedded (.Ssequence (.Sset tId readX)
    (.Ssequence (.Scall none (.Evar gId fType) []) (ret readT)))).isNone

-- `t = f(); if (1) return t; else return 0;`: a binding into a branch
#guard (embedded (.Ssequence setCall (.Sifthenelse one (ret readT) (ret zero)))).isNone

/-- `_Bool`, unsigned as in the `lean.h` bodies of the Clight programs. -/
def unsignedBool : Ctypes.type := .Tint .IBool .Unsigned Ctypes.noattr

/-- The read of `x` in CompCert C. -/
def valueX : Csyntax.expr := .Evalof (.Evar xId int) int

-- `t = f(); if (t) u = (_Bool) x; else u = 0; return u;` is `return f() && x;`
#guard same (embedded (.Ssequence setCall (.Ssequence
    (.Sifthenelse readT (.Sset uId (.Ecast readX unsignedBool)) (.Sset uId zero)) (ret readU))))
  (some (.Sreturn (some (.Eseqand callF valueX int))))

-- `if (x) u = 1; else { t = f(); u = (_Bool) t; } return u;` is `return x || f();`
#guard same (embedded (.Ssequence
    (.Sifthenelse readX (.Sset uId one)
      (.Ssequence setCall (.Sset uId (.Ecast readT Ctypes.type_bool))))
    (ret readU)))
  (some (.Sreturn (some (.Eseqor valueX callF int))))

-- `if (x) { t = f(); u = (int) t; } else u = (int) 1; return u;` is `return x ? f() : 1;`
#guard same (embedded (.Ssequence
    (.Sifthenelse readX (.Ssequence setCall (.Sset uId (.Ecast readT int)))
      (.Sset uId (.Ecast one int)))
    (ret readU)))
  (some (.Sreturn (some (.Econdition valueX callF
    (.Eval (.Vint (Lib.Integers.Int.repr (Z.of_nat 1))) int) int))))

-- `if (x) t = (_Bool) x; else u = 0; return u;`: two temporaries
#guard (embedded (.Ssequence
    (.Sifthenelse readX (.Sset tId (.Ecast readX unsignedBool)) (.Sset uId zero))
    (ret readU))).isNone

-- `if (x) { g(); u = (_Bool) x; } else u = 0; return u;`: a call in a branch
#guard (embedded (.Ssequence
    (.Sifthenelse readX
      (.Ssequence (.Scall none (.Evar gId fType) []) (.Sset uId (.Ecast readX unsignedBool)))
      (.Sset uId zero))
    (ret readU))).isNone

-- `if (x) u = 0; else u = (_Bool) x; return u;`: not a translation of SimplExpr
#guard (embedded (.Ssequence
    (.Sifthenelse readX (.Sset uId zero) (.Sset uId (.Ecast readX unsignedBool)))
    (ret readU))).isNone

-- `t = f(); if (x) u = (_Bool) x; else u = 0; return t + u;`: a read of `x` beside the call
#guard (embedded (.Ssequence setCall (.Ssequence
    (.Sifthenelse readX (.Sset uId (.Ecast readX unsignedBool)) (.Sset uId zero))
    (ret (.Ebinop .Oadd readT readU int))))).isNone

/-- The CompCert C program of the C file of `swapTwice` within `swapProgram`. -/
def swapElaborated : Option Csyntax.program := do
  Elab.program (table false) (← (parseChars swapUnit.render.toList).toOption) swapProgram

#guard swapElaborated.isSome

/-! ## Brace initializers -/

/-- An array of unknown length declared with a brace initializer, then read at an index. -/
def braced : String := "uint8_t b(uint8_t x, uint8_t y){\nuint8_t a[] = {x, y};\nreturn a[1];\n}\n"

/-- The C type `uint8_t[2]`. -/
abbrev pair : Ctypes.type := .Tarray u8 (Z.of_nat 2) Ctypes.noattr

/-- The location `a[k]` of the array `a` of type `uint8_t[2]`. -/
def element (k : Nat) : Csyntax.expr :=
  Elab.index (.Evalof (.Evar (identOf "a") pair) pair) (constant k) u8

#guard (parseChars braced.toList).toOption.map Surface.TranslationUnit.render == some braced

#guard same (elaborated noProgram braced)
  (some { fn_return := u8, fn_callconv := Common.AST.cc_default
          fn_params := [(identOf "x", u8), (identOf "y", u8)]
          fn_vars := [(identOf "a", pair)]
          fn_body := Elab.sequence [Elab.sequence [.Sdo (.Eassign (element 0) (get "x") u8),
              .Sdo (.Eassign (element 1) (get "y") u8)],
            .Sreturn (some (.Evalof (element 1) u8))] })

/-- A brace initializer with fewer elements than its array. -/
def short : String := "uint8_t b(uint8_t x, uint8_t y){\nuint8_t a[3] = {x, y};\nreturn a[1];\n}\n"

#guard (parseChars short.toList).toOption.isSome
#guard (elaborated noProgram short).isNone

/-- A brace initializer of a scalar. -/
def scalar : String := "uint8_t b(uint8_t x){\nuint8_t a = {x};\nreturn a;\n}\n"

#guard (parseChars scalar.toList).toOption.isSome
#guard (elaborated noProgram scalar).isNone

/-! ## Calls of `lean.h` functions -/

/-- The value of an `Option UInt8`, or `0`. -/
def optionOr0 : Option UInt8 → UInt8
  | some x => x
  | none => 0

certilean_record optionOr0

/-- The Clight program of the C file of `optionOr0` with the declarations of the initializers, at
the inline-closure header (`c = true`) or without it. -/
def optionProgram (c : Bool) : Clight.program :=
  Entry.clight (fun input _ _ => Declarations.extend input
      ((Declarations.initializers optionOr0.certified.record).getD []))
    (Entry.target optionOr0.certified.record 0 c false)

/-- The CompCert C function of `optionOr0`: the elaboration of its definition in the reading of its
C file at the flag `c`, with the globals of the reading and of `optionProgram c` in scope. -/
def optionFunction (c : Bool) : Option Csyntax.function := do
  let reading ← (parseChars (unitOf optionOr0.certified.record c).render.toList).toOption
  let d ← (Elab.definitions reading).find? (·.name.endsWith "optionOr0")
  Elab.function (table c) (Elab.globals (table c) reading (optionProgram c)) d

-- the text calls `lean_obj_tag`, `lean_ctor_get` and `lean_unbox`
#guard ["lean_obj_tag(", "lean_ctor_get(", "lean_unbox("].all fun s =>
  (((unitOf optionOr0.certified.record true).render.splitOn s).length > 1 : Bool)

#guard (optionFunction true).isSome
#guard (optionFunction false).isNone

/-! ## The reader corpus -/

/-- The number of function definitions in the function section of the C file `text` and the
number of them that elaborate, with the globals of the section and of `q` in scope, under the
table of the flag `c`. -/
def corpus (c : Bool) (q : Clight.program) (text : String) : Option (Nat × Nat) := do
  let file ← (readFile text).toOption
  let g := Elab.globals (table c) file.functions q
  let ds := Elab.definitions file.functions
  return (ds.length, (ds.filter fun d => (Elab.function (table c) g d).isSome).length)

#guard [ReadTest.promised, ReadTest.getOr0, ReadTest.body, ReadTest.reservedNumbers,
    ReadTest.groundHook, ReadTest.closureParameter, ReadTest.clight, ReadTest.sx].map
      (corpus false swapProgram) ==
  [some (0, 0), some (1, 0), some (2, 1), some (2, 2), some (0, 0), some (3, 3), some (1, 0),
    some (1, 1)]

#guard [ReadTest.getOr0, ReadTest.body, ReadTest.clight].map (corpus true (optionProgram true)) ==
  [some (1, 1), some (2, 2), some (1, 1)]

end CertiLean.FrontEnd.ElabTest
