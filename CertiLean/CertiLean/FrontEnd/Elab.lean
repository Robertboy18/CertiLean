/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Translate
import LeanCodegen.ToClight.Basic
import CompCert4Lean.Cfrontend.Csyntax

/-!
# Elaboration of C in the syntax of Lean's emitter into CompCert C

The front end that `transf_c_program` starts from is CompCert C (`Csyntax`). This module gives a C
translation unit in the syntax of LeanCodegen's emitter (`LeanCodegen.EmitC.Surface`) its meaning as
a CompCert C program, as CompCert's elaborator gives it (`C2C`, after its `Unblock` and `Rename`
passes). It is trusted, like CompCert's parser and elaborator: nothing here is proved. Its output is
checked only through the compiler: `FrontEnd.Split.compiles_of` takes the SimplExpr image of the
elaborated program and asks that it lowers (`FrontEnd.Split.generated`) to the same RTL program as
the Clight program of the pipeline.

What it reads is the tree, and only its structure: it reads no type annotation of the tree and
treats `.local` and `.global` names alike (it resolves every name in scope and computes every type
itself). It follows the tree: a binary operation is the operation of the tree's node on the
meanings of its operands, whatever the precedence of the operators, and parentheses are dropped.
So it gives the meaning of a C text when the tree is the reading of that text by the reader
(`FrontEnd.parseChars`), whose parse follows C's precedence and associativity
(`Read.Parse`): the tree of a reading has the structure that C gives the text. The tree of the
emitter itself need not have it (`Surface.Expr.render` prints a binary operation without
parentheses around its operands, so the text of a tree can have another structure than the tree);
the front-end instances elaborate readings.

The meaning, construct by construct, on every tree (`none` on the constructs listed last):
* types: `_Bool` is `Tint IBool Unsigned`, `char`, `int`, `long`, `long long`, the fixed-width and
  floating types are `Tint`, `Tlong` and `Tfloat` at the widths of the target, `size_t` the
  unsigned type of pointer width, `lean_object` and the named types are read from the `Table`,
  pointers, arrays of known length and function types are `Tpointer`, `Tarray` and `Tfunction`
  (a function type without a prototype has the calling convention `cc_unproto`);
* expressions, each with its C type computed from its operands (`rvalue`): a name read as a value
  is `Evalof (Evar x ty) ty` at the identifier `x` and the type `ty` of the declaration that the
  name resolves to (below), an integer constant `Eval` of its word (`Vlong` at a 64-bit type,
  `Vint` otherwise) at the type of its value and suffix, a call `Ecall` at the result type of the
  function, a cast `Ecast`, `&e` is `Eaddrof` of the location of `e`, the unary operators
  `Onotbool`, `Onotint`, `Oneg`, the binary operators the `Cop` operator of the same name, `&&`
  and `||` are `Eseqand` and `Eseqor`, `sizeof` is `Esizeof` at `size_t`, `a[i]` is `*(a + i)`
  (`Ederef (Ebinop Oadd a i (Tpointer ty))`), and parentheses are dropped;
* scopes, as in C (C11 6.2.1) and CompCert's `Unblock` and `Rename`: a local declaration is in
  scope from its declarator (its initializer included) to the end of its block, where a block is
  a braced block, the arms of a `switch` together, each branch of an `if`, the body of a `while`,
  and the body of a function with its parameters; a name resolves to the innermost local
  declaration in scope, then to the unit's declarations, then to the definitions of the Clight
  program; every local declaration is a variable of `fn_vars`, in the order of the text, under
  the identifier of its name unless a parameter, an earlier variable or a global has that
  identifier, and then under the identifier of the first `name__k` (`k = 1, 2, …`) that none has
  (`rename`); a name declared twice in one block is `none`;
* statements: an expression statement is `Sdo`, `l = r;` is `Sdo (Eassign l r (typeof l))`, the
  declaration of an automatic variable is the assignment of its initializer to the variable
  (`Sskip` without one), that of an array with a brace initializer of expressions the sequence of
  the assignments `x[k] = e_k;` of its elements in order, at `int` constants `k` (CompCert's
  `Unblock`), the array of unknown length completed to the number of the elements; a block is the
  right-nested sequence of its statements with the empty statements dropped (CompCert's
  `Cutil.sseq`), `if`, `switch`, `while`, `return`, `goto` and labels are `Sifthenelse`,
  `Sswitch`, `Swhile`, `Sreturn`, `Sgoto` and `Slabel`;
* function definitions: the result type, the default calling convention, the named parameters,
  the variables of its declarations and the body.
String literals, static and extern local declarations, nested and designated initializers, a
brace initializer of a scalar or of an array of another length and unnamed parameters elaborate to
`none`.

`program` builds the whole CompCert C program from a Clight program `q` (the program that
`Translate.program` gives, whose composites, public names and main it keeps): each internal function
that the unit defines is its elaboration, every other internal function (the adapted `lean.h` bodies
and the entry wrapper) is the embedding `embedFunction` of its Clight into CompCert C, and the
external functions (CompCert's runtime helpers among them) and the globals are those of `q`. In the
embedding a value is its `Eval`, a variable read is `Evalof`, an assignment and a call without
result are `Sdo`, `t = e` (`Sset`, or a call with a result) binds the temporary `t` to the
expression, which replaces the read of `t` that follows, and an `if (c)` whose two branches only set
one temporary `t` binds `t` to `c && r`, `c || r` or `c ? r1 : r2` (`Eseqand`, `Eseqor`,
`Econdition`) when the branches are those that SimplExpr makes of it: `t = (_Bool) r;` and `t = 0;`,
`t = 1;` and `t = (_Bool) r;`, `t = (ty) r1;` and `t = (ty) r2;` (`condition`). That is the meaning
of the Clight only when every temporary that is set is read exactly once, the temporaries in the
order they were set, before any other effect, and when no call in the expression that results is an
operand beside one that calls or reads memory (CompCert C evaluates the operands of a node in either
order, but those of `&&`, `||` and `?:` in order): `embedFunction` checks this and is `none`
otherwise (and on a builtin and a loop).
-/

namespace CertiLean.FrontEnd.Elab

open LeanCodegen LeanCodegen.EmitC
open CompCert4Lean CompCert4Lean.Cfrontend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt

/-- The tables that the elaboration reads: the target (integer and pointer widths), the
identifier of each C name, the type of each named type and the type of `lean_object`. -/
structure Table where
  target : Surface.TargetModel
  ident : String → Option positive
  named : String → Option Ctypes.type
  leanObject : Ctypes.type

/-- The tables of a lowering context: its target, its identifiers, its named types and its
`lean_object` type, each through `Translate`. -/
def Table.ofContext (c : ToClight.Context) : Table where
  target := c.target
  ident name := (c.identifier name).map Translate.ident
  named name := (c.namedType name).map Translate.type
  leanObject := Translate.type c.leanObjectType

/-- `signed` is `Signed`, `unsigned` is `Unsigned`. -/
def signedness : Surface.Signedness → Ctypes.signedness
  | .signed => .Signed
  | .unsigned => .Unsigned

/-- The calling convention of a function type without a prototype. -/
def unprototyped : Common.AST.calling_convention :=
  { Common.AST.cc_default with cc_unproto := true }

mutual

/-- The CompCert C type of a C type. -/
def type (t : Table) : Surface.CType → Option Ctypes.type
  | .void => some .Tvoid
  | .bool => some (.Tint .IBool .Unsigned Ctypes.noattr)
  | .char s => some (.Tint .I8 (signedness s) Ctypes.noattr)
  | .int s => some (.Tint .I32 (signedness s) Ctypes.noattr)
  | .long s => some (if t.target.integers.longBits = 64 then .Tlong (signedness s) Ctypes.noattr
      else .Tint .I32 (signedness s) Ctypes.noattr)
  | .longLong s => some (.Tlong (signedness s) Ctypes.noattr)
  | .uint8 => some (.Tint .I8 .Unsigned Ctypes.noattr)
  | .uint16 => some (.Tint .I16 .Unsigned Ctypes.noattr)
  | .uint32 => some (.Tint .I32 .Unsigned Ctypes.noattr)
  | .uint64 => some (.Tlong .Unsigned Ctypes.noattr)
  | .size => some (if t.target.pointerBits = 64 then .Tlong .Unsigned Ctypes.noattr
      else .Tint .I32 .Unsigned Ctypes.noattr)
  | .float32 => some (.Tfloat .F32 Ctypes.noattr)
  | .float64 => some (.Tfloat .F64 Ctypes.noattr)
  | .leanObject => some t.leanObject
  | .named name => t.named name
  | .pointer e => return .Tpointer (← type t e) Ctypes.noattr
  | .array _ none => none
  | .array e (some n) => return .Tarray (← type t e) (Z.of_nat n) Ctypes.noattr
  | .function r args => return .Tfunction (← types t args) (← type t r) Common.AST.cc_default
  | .unprototypedFunction r => return .Tfunction [] (← type t r) unprototyped

/-- The CompCert C types of a list of C types. -/
def types (t : Table) : List Surface.CType → Option (List Ctypes.type)
  | [] => some []
  | a :: as => return (← type t a) :: (← types t as)

end

/-- The unary operators: `!`, `~`, `-` are `Onotbool`, `Onotint`, `Oneg`. -/
def unop : Surface.UnaryOperation → Cop.unary_operation
  | .logicalNot => .Onotbool
  | .bitwiseNot => .Onotint
  | .negate => .Oneg

/-- The binary operation `op` on `l` and `r` at type `ty`: `Eseqand` and `Eseqor` for `&&` and
`||`, otherwise `Ebinop` of the `Cop` operator of the same name. -/
def binary (op : Surface.BinaryOperation) (l r : Csyntax.expr) (ty : Ctypes.type) :
    Csyntax.expr :=
  match op with
  | .add => .Ebinop .Oadd l r ty
  | .subtract => .Ebinop .Osub l r ty
  | .multiply => .Ebinop .Omul l r ty
  | .divide => .Ebinop .Odiv l r ty
  | .modulo => .Ebinop .Omod l r ty
  | .shiftLeft => .Ebinop .Oshl l r ty
  | .shiftRight => .Ebinop .Oshr l r ty
  | .bitwiseAnd => .Ebinop .Oand l r ty
  | .bitwiseOr => .Ebinop .Oor l r ty
  | .bitwiseXor => .Ebinop .Oxor l r ty
  | .equal => .Ebinop .Oeq l r ty
  | .notEqual => .Ebinop .One l r ty
  | .less => .Ebinop .Olt l r ty
  | .lessEqual => .Ebinop .Ole l r ty
  | .greater => .Ebinop .Ogt l r ty
  | .greaterEqual => .Ebinop .Oge l r ty
  | .logicalAnd => .Eseqand l r ty
  | .logicalOr => .Eseqor l r ty

/-- The value of the integer constant `n` at type `ty`: `Vlong` at a 64-bit type, `Vint`
otherwise. -/
def integer (n : Nat) : Ctypes.type → Common.Values.val
  | .Tlong _ _ => .Vlong (Lib.Integers.Int64.repr (Z.of_nat n))
  | _ => .Vint (Lib.Integers.Int.repr (Z.of_nat n))

/-- The location `a[i]`, that is `*(a + i)`, of element type `ty`. -/
def index (a i : Csyntax.expr) (ty : Ctypes.type) : Csyntax.expr :=
  .Ederef (.Ebinop .Oadd a i (.Tpointer ty Ctypes.noattr)) ty

/-! ## Types of expressions

The types are those of C (CompCert's `Ctyping`), computed from the operands: the tree's own type
annotations are not read, so a tree whose annotations are placeholders elaborates as well. -/

/-- The globals in scope: the type of the global that an identifier names. -/
abbrev Globals := positive → Option Ctypes.type

/-- The names in scope: the identifier and the type of the declaration that the identifier of a
name resolves to (a local declaration can have another identifier than its name, `rename`). -/
abbrev Scope := positive → Option (positive × Ctypes.type)

/-- The result type of a call through an expression of type `ty`, a function or a pointer to
one. -/
def resultType : Ctypes.type → Option Ctypes.type
  | .Tfunction _ r _ | .Tpointer (.Tfunction _ r _) _ => some r
  | _ => none

/-- The element type of a pointer or an array. -/
def elementType : Ctypes.type → Option Ctypes.type
  | .Tpointer e _ | .Tarray e _ _ => some e
  | _ => none

/-- Whether a value of type `ty` can be tested (`Cop.classify_bool`). -/
def testable (ty : Ctypes.type) : Bool :=
  match Cop.classify_bool ty with
  | .bool_default => false
  | _ => true

/-- The type of the usual arithmetic conversions of `ty1` and `ty2` (`Cop.binarith_type`). -/
def arithmetic (ty1 ty2 : Ctypes.type) : Option Ctypes.type :=
  match Cop.classify_binarith ty1 ty2 with
  | .bin_default => none
  | c => some (Cop.binarith_type c)

/-- The type of the usual arithmetic conversions of two integer types. -/
def integral (ty1 ty2 : Ctypes.type) : Option Ctypes.type :=
  match Cop.classify_binarith ty1 ty2 with
  | .bin_case_i s => some (.Tint .I32 s Ctypes.noattr)
  | .bin_case_l s => some (.Tlong s Ctypes.noattr)
  | _ => none

/-- The type of a unary operation on an operand of type `ty`: `int` for `!`, the promoted
operand type for `~` and `-`. -/
def unaryType (op : Surface.UnaryOperation) (ty : Ctypes.type) : Option Ctypes.type :=
  match op, Cop.classify_notint ty, Cop.classify_neg ty with
  | .logicalNot, _, _ => if testable ty then some Ctypes.type_int32s else none
  | .bitwiseNot, .notint_case_i s, _ => some (.Tint .I32 s Ctypes.noattr)
  | .bitwiseNot, .notint_case_l s, _ => some (.Tlong s Ctypes.noattr)
  | .negate, _, .neg_case_i s => some (.Tint .I32 s Ctypes.noattr)
  | .negate, _, .neg_case_l s => some (.Tlong s Ctypes.noattr)
  | .negate, _, .neg_case_f => some (.Tfloat .F64 Ctypes.noattr)
  | .negate, _, .neg_case_s => some (.Tfloat .F32 Ctypes.noattr)
  | _, _, _ => none

/-- The type of a binary operation on operands of types `ty1` and `ty2`: a pointer to the element
type for pointer arithmetic, the signed integer of pointer width for the difference of two
pointers, the usual arithmetic conversions for the arithmetic operators, the promoted left
operand for the shifts and `int` for the comparisons, `&&` and `||`. -/
def binaryType (t : Table) (op : Surface.BinaryOperation) (ty1 ty2 : Ctypes.type) :
    Option Ctypes.type :=
  match op with
  | .add =>
      match Cop.classify_add ty1 ty2 with
      | .add_case_pi e _ | .add_case_pl e | .add_case_ip _ e | .add_case_lp e =>
          some (.Tpointer e Ctypes.noattr)
      | .add_default => arithmetic ty1 ty2
  | .subtract =>
      match Cop.classify_sub ty1 ty2 with
      | .sub_case_pi e _ | .sub_case_pl e => some (.Tpointer e Ctypes.noattr)
      | .sub_case_pp _ => some (if t.target.pointerBits = 64 then .Tlong .Signed Ctypes.noattr
          else Ctypes.type_int32s)
      | .sub_default => arithmetic ty1 ty2
  | .multiply | .divide => arithmetic ty1 ty2
  | .modulo | .bitwiseAnd | .bitwiseOr | .bitwiseXor => integral ty1 ty2
  | .shiftLeft | .shiftRight =>
      match Cop.classify_shift ty1 ty2 with
      | .shift_case_ii s | .shift_case_il s => some (.Tint .I32 s Ctypes.noattr)
      | .shift_case_li s | .shift_case_ll s => some (.Tlong s Ctypes.noattr)
      | .shift_default => none
  | .equal | .notEqual | .less | .lessEqual | .greater | .greaterEqual =>
      match Cop.classify_cmp ty1 ty2 with
      | .cmp_default => (arithmetic ty1 ty2).map fun _ => Ctypes.type_int32s
      | _ => some Ctypes.type_int32s
  | .logicalAnd | .logicalOr =>
      if testable ty1 && testable ty2 then some Ctypes.type_int32s else none

mutual

/-- The CompCert C expression of a C expression read as a value, in the scope `s`: a name is
`Evalof (Evar x ty) ty` at the declaration `(x, ty)` that `s` resolves it to, an integer constant
has the type of its suffix and value (`Surface.integerLiteralType`), a call the result type of the
function. -/
def rvalue (t : Table) (s : Scope) : Surface.Expr → Option Csyntax.expr
  | .local name _ | .global name _ => do
      let (x, ty) ← s (← t.ident name)
      return .Evalof (.Evar x ty) ty
  | .integer n suffix _ => do
      let ty ← type t (← Surface.integerLiteralType t.target.integers n suffix)
      return .Eval (integer n ty) ty
  | .string _ _ => none
  | .call f args _ => do
      let f ← rvalue t s f
      return .Ecall f (← rvalues t s args) (← resultType (Csyntax.typeof f))
  | .cast ty e => return .Ecast (← rvalue t s e) (← type t ty)
  | .addressOf e _ => do
      let l ← lvalue t s e
      return .Eaddrof l (.Tpointer (Csyntax.typeof l) Ctypes.noattr)
  | .unary op e _ => do
      let e ← rvalue t s e
      return .Eunop (unop op) e (← unaryType op (Csyntax.typeof e))
  | .binary op l r _ | .binaryCompact op l r _ => do
      let l ← rvalue t s l
      let r ← rvalue t s r
      return binary op l r (← binaryType t op (Csyntax.typeof l) (Csyntax.typeof r))
  | .sizeOf m _ => return .Esizeof (← type t m) (← type t .size)
  | .subscript a i _ => do
      let a ← rvalue t s a
      let ty ← elementType (Csyntax.typeof a)
      return .Evalof (index a (← rvalue t s i) ty) ty
  | .parenthesized e => rvalue t s e

/-- The CompCert C location of a C expression used as an lvalue in the scope `s`: a name (the
variable of the declaration that `s` resolves it to), an element or a parenthesized lvalue. -/
def lvalue (t : Table) (s : Scope) : Surface.Expr → Option Csyntax.expr
  | .local name _ | .global name _ => do
      let (x, ty) ← s (← t.ident name)
      return .Evar x ty
  | .subscript a i _ => do
      let a ← rvalue t s a
      return index a (← rvalue t s i) (← elementType (Csyntax.typeof a))
  | .parenthesized e => lvalue t s e
  | _ => none

/-- The CompCert C argument list of a list of C expressions read as values in the scope `s`. -/
def rvalues (t : Table) (s : Scope) : List Surface.Expr → Option Csyntax.exprlist
  | [] => some .Enil
  | e :: es => return .Econs (← rvalue t s e) (← rvalues t s es)

end

/-- The right-nested sequence of a list of statements without its empty statements
(CompCert's `Cutil.sseq`, as its `Unblock` pass builds a block). -/
def sequence : List Csyntax.statement → Csyntax.statement
  | [] => .Sskip
  | s :: rest =>
      match s, sequence rest with
      | .Sskip, r => r
      | s, .Sskip => s
      | s, r => .Ssequence s r

/-! ## Block scopes

CompCert's elaborator gives each declaration its own identifier (a name and a stamp), lifts every
local declaration of a function to its variables (`Unblock`), and then gives each lifted declaration
whose name is already taken a fresh name (`Rename`, after `Unblock` in `Parse.ml`), so that the
lifted variables stay apart and each use keeps the declaration it resolves to in C. `Env` carries
the declarations in scope and the variables declared so far through the body. -/

/-- The state of the elaboration of a function body: `scope`, the local declarations in scope,
innermost first, each the identifier of its name, the identifier of its variable and its type;
`block`, the identifiers of the names declared in the innermost block (for the outermost block of
the body, its parameters too); `vars`, the variables declared so far, latest first. -/
structure Env where
  scope : List (positive × positive × Ctypes.type)
  block : List positive
  vars : List (positive × Ctypes.type)

/-- The scope of `e` within the globals `g`: the innermost local declaration of `e`, then `g`. -/
def Env.resolve (e : Env) (g : Globals) : Scope := fun x =>
  match e.scope.lookup x with
  | some d => some d
  | none => (g x).map ((x, ·))

/-- `e` at the start of an inner block: no name declared in the block yet. -/
def Env.enter (e : Env) : Env := { e with block := [] }

/-- `e` after an inner block that ended in `inner`: the scope of `e`, the variables of `inner`. -/
def Env.leave (e inner : Env) : Env := { e with vars := inner.vars }

/-- The identifier of the first of `name__k`, `name__(k+1)`, … among the next `n` that `taken`
does not hold of. -/
def firstFree (t : Table) (taken : positive → Bool) (name : String) : Nat → Nat → Option positive
  | 0, _ => none
  | n + 1, k => do
      let y ← t.ident (name ++ "__" ++ toString k)
      if taken y then firstFree t taken name n (k + 1) else some y

/-- The identifier of the variable of a new local declaration of `name`, whose identifier is `x`,
beside the parameters `ps`, the variables of `e` and the globals `g` (CompCert's `Rename`): `x` if
none of them has it, otherwise that of the first of `name__1`, `name__2`, … that none has, among
the first `n + 1` for `n` parameters and variables (`none` if all of them are taken, which takes
a global among them). -/
def rename (t : Table) (g : Globals) (ps : List positive) (e : Env) (name : String)
    (x : positive) : Option positive :=
  let taken y := ps.contains y || e.vars.any (·.1 == y) || (g y).isSome
  if taken x then firstFree t taken name (ps.length + e.vars.length + 1) 1 else some x

/-- The declared type `ty` completed by the initializer `init`: an array of unknown length with a
brace initializer has the number of its elements (C11 6.7.9 §22). -/
def complete : Surface.CType → Option Surface.Initializer → Surface.CType
  | .array e none, some (.list vs) | .array e none, some (.listWith _ vs) =>
      .array e (some vs.length)
  | ty, _ => ty

/-- The assignments `a[k] = v_k;`, `k = i, i + 1, …`, of the expressions `vs` of a brace
initializer to the elements of type `ty` of the array read as `a`, in the scope `s`, each index an
`int` constant (CompCert's `Unblock`); `none` at a nested or designated initializer. -/
def elements (t : Table) (s : Scope) (a : Csyntax.expr) (ty : Ctypes.type) :
    Nat → List Surface.Initializer → Option (List Csyntax.statement)
  | _, [] => some []
  | i, .expression v :: vs => do
      let l := index a (.Eval (integer i Ctypes.type_int32s) Ctypes.type_int32s) ty
      return .Sdo (.Eassign l (← rvalue t s v) ty) :: (← elements t s a ty (i + 1) vs)
  | _, _ => none

mutual

/-- The CompCert C statement of a C statement from the environment `e` (with the parameters `ps`
and the globals `g`), with the environment after it: a declaration adds its variable to the
innermost block (`none` if the block declares the name already) and is the assignment of its
initializer (of the elements of a brace initializer), in the scope that includes it; a braced
block, each branch of an `if`, the body of a `while` and the arms of a `switch` together are inner
blocks; a label and an unbraced sequence are in the enclosing block. -/
def statement (t : Table) (g : Globals) (ps : List positive) :
    Env → Surface.Statement → Option (Csyntax.statement × Env)
  | e, .skip => some (.Sskip, e)
  | e, .expression v => return (.Sdo (← rvalue t (e.resolve g) v), e)
  | e, .assign l r => do
      let l ← lvalue t (e.resolve g) l
      return (.Sdo (.Eassign l (← rvalue t (e.resolve g) r) (Csyntax.typeof l)), e)
  | e, .declare .automatic declared name init => do
      let x ← t.ident name
      guard !(e.block.contains x)
      let ty ← type t (complete declared init)
      let y ← rename t g ps e name x
      let e := { scope := (x, y, ty) :: e.scope, block := x :: e.block, vars := (y, ty) :: e.vars }
      match init with
      | none => return (.Sskip, e)
      | some (.expression v) =>
          return (.Sdo (.Eassign (.Evar y ty) (← rvalue t (e.resolve g) v) ty), e)
      | some (.list vs) | some (.listWith _ vs) => do
          let .array elem (some n) := complete declared init | none
          guard (n = vs.length)
          let assigned ← elements t (e.resolve g) (.Evalof (.Evar y ty) ty) (← type t elem) 0 vs
          return (sequence assigned, e)
      | some (.designated _ _) => none
  | _, .declare _ _ _ _ => none
  | e, .block body | e, .codeBlock body => do
      let (body, inner) ← statements t g ps e.enter body
      return (sequence body, e.leave inner)
  | e, .sequence body => do
      let (body, e) ← statements t g ps e body
      return (sequence body, e)
  | e, .ifThenElse _ c s1 s2 => do
      let c ← rvalue t (e.resolve g) c
      let (a, e1) ← statement t g ps e.enter s1
      let (b, e2) ← statement t g ps (e.leave e1).enter s2
      return (.Sifthenelse c a b, e.leave e2)
  | e, .switch d cases => do
      let d ← rvalue t (e.resolve g) d
      let (cases, inner) ← arms t g ps e.enter cases
      return (.Sswitch d cases, e.leave inner)
  | e, .whileLoop c body => do
      let c ← rvalue t (e.resolve g) c
      let (body, inner) ← statement t g ps e.enter body
      return (.Swhile c body, e.leave inner)
  | e, .return none => some (.Sreturn none, e)
  | e, .return (some v) => return (.Sreturn (some (← rvalue t (e.resolve g) v)), e)
  | e, .goto l => return (.Sgoto (← t.ident l), e)
  | e, .label l body => do
      let (body, e) ← statements t g ps e body
      return (.Slabel (← t.ident l) (sequence body), e)

/-- The CompCert C statements of a list of C statements, in order, each from the environment that
the one before leaves. -/
def statements (t : Table) (g : Globals) (ps : List positive) :
    Env → List Surface.Statement → Option (List Csyntax.statement × Env)
  | e, [] => some ([], e)
  | e, st :: ss => do
      let (a, e) ← statement t g ps e st
      let (b, e) ← statements t g ps e ss
      return (a :: b, e)

/-- The labeled statements of the arms of a `switch`, all in one block: `case n` is `some n`,
`default` is `none`, each body its sequence. -/
def arms (t : Table) (g : Globals) (ps : List positive) :
    Env → List (Option Nat × List Surface.Statement) →
      Option (Csyntax.labeled_statements × Env)
  | e, [] => some (.LSnil, e)
  | e, (n, body) :: rest => do
      let (body, e) ← statements t g ps e body
      let (rest, e) ← arms t g ps e rest
      return (.LScons (n.map Z.of_nat) (sequence body) rest, e)

end

/-- A named parameter with its type. -/
def parameter (t : Table) (p : Surface.Parameter) : Option (positive × Ctypes.type) := do
  return (← t.ident (← p.name), ← type t p.type)

/-- The CompCert C function of a C function definition, with the globals `g` in scope: its result
type, the default calling convention, its parameters, the variables of its declarations in the
order of the text and its body, elaborated from the parameters as the declarations of the
outermost block. -/
def function (t : Table) (g : Globals) (d : Surface.FunctionDefinition) :
    Option Csyntax.function := do
  let params ← d.parameters.mapM (parameter t)
  let ps := params.map (·.1)
  let (body, e) ← statements t g ps ⟨params.map fun (x, ty) => (x, x, ty), ps, []⟩ d.body
  return { fn_return := ← type t d.result
           fn_callconv := Common.AST.cc_default
           fn_params := params
           fn_vars := e.vars.reverse
           fn_body := sequence body }

/-- The function definitions of a translation unit, in order (the items outside conditionals). -/
def definitions (u : Surface.TranslationUnit) : List Surface.FunctionDefinition :=
  u.items.filterMap fun
    | .functionDefinition d => some d
    | _ => none

/-- The type of a function with result `r` and parameters `ps`: prototyped unless `ps` is the
empty clause `()` (`Surface.FunctionDeclaration.prototyped`). -/
def functionType (t : Table) (r : Surface.CType) (ps : List Surface.Parameter)
    (style : Surface.EmptyParameterStyle) : Option Ctypes.type :=
  match ps, style with
  | [], .unspecified => return .Tfunction [] (← type t r) unprototyped
  | _, _ => return .Tfunction (← types t (ps.map (·.type))) (← type t r) Common.AST.cc_default

/-- The global that a top-level item declares, with its type. -/
def declaration (t : Table) : Surface.ExternalItem → Option (positive × Ctypes.type)
  | .functionDeclaration d =>
      return (← t.ident d.name, ← functionType t d.result d.parameters d.emptyParameterStyle)
  | .functionDefinition d =>
      return (← t.ident d.name, ← functionType t d.result d.parameters d.emptyParameterStyle)
  | .globalDefinition d => return (← t.ident d.name, ← type t d.type)
  | _ => none

/-- The globals in scope in the unit `u` within the Clight program `q`: a name has the type of its
first declaration in `u` (the items outside conditionals), otherwise the type of its definition
in `q` (the names of `lean.h` and of the other modules). -/
def globals (t : Table) (u : Surface.TranslationUnit) (q : Clight.program) : Globals := fun x =>
  match (u.items.filterMap (declaration t)).lookup x, q.prog_defs.lookup x with
  | some ty, _ => some ty
  | none, some (.Gfun f) => some (Clight.type_of_fundef f)
  | none, some (.Gvar v) => some v.gvar_info
  | none, none => none

/-! ## The embedding of the definitions that are not emitted C

A Clight temporary has no CompCert C counterpart: the embedding replaces the read of a temporary
by the expression it was set to. That keeps the meaning of the Clight when each temporary that is
set is read once, the temporaries in the order they were set, before any other effect (an
assignment, a call, a jump or the end of a branch), and when CompCert C evaluates the expression
that results in the order of the Clight: no call in it is an operand beside an operand that calls
or reads memory, as in `f() + x`, whose two operands CompCert C evaluates in either order. The
embedding checks both: it threads the bindings not yet read, each read consumes the first one,
every statement with an effect must consume all of them, and its expression must be `ordered`. -/

/-- The temporaries set and not yet read, each with the expression it stands for, in the order of
the sets. -/
abbrev Bindings := List (positive × Csyntax.expr)

mutual

/-- The CompCert C expression of a Clight expression read as a value, from the bindings `σ`, with
the bindings left after it (the operands from left to right, as SimplExpr evaluates them): a
constant is `Eval`, a variable `Evalof (Evar x ty) ty`, a dereference and a field read `Evalof`
of their location, a temporary the expression of the first binding, which it consumes (`none` if
the first binding is not one of this temporary). -/
def embed : Bindings → Clight.expr → Option (Csyntax.expr × Bindings)
  | σ, .Econst_int n ty => some (.Eval (.Vint n) ty, σ)
  | σ, .Econst_float f ty => some (.Eval (.Vfloat f) ty, σ)
  | σ, .Econst_single f ty => some (.Eval (.Vsingle f) ty, σ)
  | σ, .Econst_long n ty => some (.Eval (.Vlong n) ty, σ)
  | σ, .Evar x ty => some (.Evalof (.Evar x ty) ty, σ)
  | (y, v) :: σ, .Etempvar x _ => if y == x then some (v, σ) else none
  | [], .Etempvar _ _ => none
  | σ, .Ederef a ty => do
      let (a, σ) ← embed σ a
      return (.Evalof (.Ederef a ty) ty, σ)
  | σ, .Efield a f ty => do
      let (a, σ) ← embedLocation σ a
      return (.Evalof (.Efield a f ty) ty, σ)
  | σ, .Eaddrof a ty => do
      let (a, σ) ← embedLocation σ a
      return (.Eaddrof a ty, σ)
  | σ, .Eunop op a ty => do
      let (a, σ) ← embed σ a
      return (.Eunop op a ty, σ)
  | σ, .Ebinop op a b ty => do
      let (a, σ) ← embed σ a
      let (b, σ) ← embed σ b
      return (.Ebinop op a b ty, σ)
  | σ, .Ecast a ty => do
      let (a, σ) ← embed σ a
      return (.Ecast a ty, σ)
  | σ, .Esizeof m ty => some (.Esizeof m ty, σ)
  | σ, .Ealignof m ty => some (.Ealignof m ty, σ)

/-- The CompCert C location of a Clight lvalue from the bindings `σ`, with the bindings left after
it: a variable, a dereference or a field. -/
def embedLocation : Bindings → Clight.expr → Option (Csyntax.expr × Bindings)
  | σ, .Evar x ty => some (.Evar x ty, σ)
  | σ, .Ederef a ty => do
      let (a, σ) ← embed σ a
      return (.Ederef a ty, σ)
  | σ, .Efield a f ty => do
      let (a, σ) ← embedLocation σ a
      return (.Efield a f ty, σ)
  | _, _ => none

end

/-- The CompCert C argument list of Clight arguments from the bindings `σ`, from left to right,
with the bindings left after them. -/
def embedArguments : Bindings → List Clight.expr → Option (Csyntax.exprlist × Bindings)
  | σ, [] => some (.Enil, σ)
  | σ, a :: as => do
      let (a, σ) ← embed σ a
      let (as, σ) ← embedArguments σ as
      return (.Econs a as, σ)

/-- The accesses of two operands of one node, which CompCert C evaluates in either order: `none`
if one calls a function and the other calls or reads memory. -/
def siblings : Bool × Bool → Bool × Bool → Option (Bool × Bool)
  | (c1, r1), (c2, r2) =>
      if (c1 && (c2 || r2)) || (c2 && r1) then none else some (c1 || c2, r1 || r2)

mutual

/-- Whether the evaluation of an embedded expression calls a function and whether it reads
memory (a function designator is no read), `none` if it has a node with an operand that calls
and another that calls or reads (`siblings`), whose order CompCert C leaves open, or a construct
that the embedding does not make. The operands of `&&`, `||` and `?:` are evaluated in order,
the first before the others, so that any accesses may meet there. -/
def accesses : Csyntax.expr → Option (Bool × Bool)
  | .Eval _ _ | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ => some (false, false)
  | .Evalof (.Evar _ (.Tfunction _ _ _)) _ => some (false, false)
  | .Evalof l _ => return ((← accesses l).1, true)
  | .Ederef a _ | .Efield a _ _ | .Eaddrof a _ | .Eunop _ a _ | .Ecast a _ => accesses a
  | .Ebinop _ a b _ | .Eassign a b _ => do siblings (← accesses a) (← accesses b)
  | .Eseqand a b _ | .Eseqor a b _ => do
      let (c1, r1) ← accesses a
      let (c2, r2) ← accesses b
      return (c1 || c2, r1 || r2)
  | .Econdition a b c _ => do
      let (c1, r1) ← accesses a
      let (c2, r2) ← accesses b
      let (c3, r3) ← accesses c
      return (c1 || c2 || c3, r1 || r2 || r3)
  | .Ecall f args _ => do
      let _ ← siblings (← accesses f) (← accessesAll args)
      return (true, true)
  | _ => none

/-- The accesses of the arguments of a call, which CompCert C evaluates in any order. -/
def accessesAll : Csyntax.exprlist → Option (Bool × Bool)
  | .Enil => some (false, false)
  | .Econs a as => do siblings (← accesses a) (← accessesAll as)

end

/-- Whether CompCert C evaluates the calls of an embedded expression in one order with its other
accesses (`accesses`). -/
def ordered (e : Csyntax.expr) : Bool := (accesses e).isSome

/-- The CompCert C expression that SimplExpr translates, read as a value, to `if (c)` with a
fresh temporary set to `v1` in the first branch and to `v2` in the second, and then the read of
the temporary: `c && r` (`Eseqand`) at `(_Bool) r` and the constant `0` of type `ty`, `c || r`
(`Eseqor`) at the constant `1` of type `ty` and `(_Bool) r`, `c ? r1 : r2` (`Econdition`) at
`(ty) r1` and `(ty) r2`; `none` otherwise. A cast to `_Bool` of either signedness counts, since
its meaning is the same (`Cop.classify_cast` reads only the size). -/
def condition (c : Csyntax.expr) : Csyntax.expr → Csyntax.expr → Option Csyntax.expr
  | .Ecast r (.Tint .IBool _ _), .Eval (.Vint n) ty =>
      if n = Lib.Integers.Int.zero then some (.Eseqand c r ty) else none
  | .Eval (.Vint n) ty, .Ecast r (.Tint .IBool _ _) =>
      if n = Lib.Integers.Int.one then some (.Eseqor c r ty) else none
  | .Ecast r1 ty1, .Ecast r2 ty2 => if ty1 = ty2 then some (.Econdition c r1 r2 ty1) else none
  | _, _ => none

/-- `s1` then `s2`, without the skips (`Cutil.sseq`). -/
def andThen : Csyntax.statement → Csyntax.statement → Csyntax.statement
  | .Sskip, s => s
  | s, .Sskip => s
  | s1, s2 => .Ssequence s1 s2

mutual

/-- The CompCert C statement of a Clight statement from the bindings `σ`, with the bindings after
it: `Sset t e` is a skip that binds `t` to the expression (`none` if `t` is bound already); an
assignment is `Sdo (Eassign …)`, a call without result `Sdo (Ecall …)`, a call with result `t` a
skip that binds `t` to the call; an `if (c)` whose branches each embed to a skip that binds the
same temporary `t` (not bound already), to `v1` and to `v2`, is a skip that binds `t` to the
`condition c v1 v2`; these, `if`, `switch` and `return` must consume every binding in their
expressions, and their expression must be `ordered`; `break`, `continue`, `return;`, `goto` and
a label take no bindings; each branch and each arm starts with none and ends with none (or with
the one binding above); `none` on a builtin and a loop. -/
def embedStatement : Bindings → Clight.statement → Option (Csyntax.statement × Bindings)
  | σ, .Sskip => some (.Sskip, σ)
  | σ, .Sassign l r => do
      let (l', σ) ← embedLocation σ l
      let (r, σ) ← embed σ r
      let e := Csyntax.expr.Eassign l' r (Clight.typeof l)
      guard (σ.isEmpty && ordered e)
      return (.Sdo e, [])
  | σ, .Sset x v => do
      let (v, σ) ← embed σ v
      guard !(σ.any (·.1 == x))
      return (.Sskip, σ.concat (x, v))
  | σ, .Scall r f args => do
      let (f', σ) ← embed σ f
      let (args, σ) ← embedArguments σ args
      let call := Csyntax.expr.Ecall f' args (← resultType (Clight.typeof f))
      guard (σ.isEmpty && ordered call)
      match r with
      | none => return (.Sdo call, [])
      | some x => return (.Sskip, [(x, call)])
  | σ, .Ssequence s1 s2 => do
      let (a, σ) ← embedStatement σ s1
      let (b, σ) ← embedStatement σ s2
      return (andThen a b, σ)
  | σ, .Sifthenelse c s1 s2 => do
      let (c, σ) ← embed σ c
      let (a, σ1) ← embedStatement [] s1
      let (b, σ2) ← embedStatement [] s2
      match a, σ1, b, σ2 with
      | .Sskip, [(x, v1)], .Sskip, [(y, v2)] =>
          guard (x == y && !(σ.any (·.1 == x)))
          return (.Sskip, σ.concat (x, ← condition c v1 v2))
      | _, _, _, _ =>
          guard (σ.isEmpty && ordered c && σ1.isEmpty && σ2.isEmpty)
          return (.Sifthenelse c a b, [])
  | [], .Sbreak => some (.Sbreak, [])
  | [], .Scontinue => some (.Scontinue, [])
  | [], .Sreturn none => some (.Sreturn none, [])
  | σ, .Sreturn (some v) => do
      let (v, σ) ← embed σ v
      guard (σ.isEmpty && ordered v)
      return (.Sreturn (some v), [])
  | σ, .Sswitch v cases => do
      let (v, σ) ← embed σ v
      guard (σ.isEmpty && ordered v)
      return (.Sswitch v (← embedCases cases), [])
  | [], .Slabel l s => do
      let (s, σ) ← embedStatement [] s
      return (.Slabel l s, σ)
  | [], .Sgoto l => some (.Sgoto l, [])
  | _, _ => none

/-- The CompCert C labeled statements of Clight labeled statements, each from no bindings to
none. -/
def embedCases : Clight.labeled_statements → Option Csyntax.labeled_statements
  | .LSnil => some .LSnil
  | .LScons c s rest => do
      let (s, σ) ← embedStatement [] s
      guard σ.isEmpty
      return .LScons c s (← embedCases rest)

end

/-- The CompCert C function of a Clight function, its body embedded from no bindings to none (its
temporaries are gone: SimplExpr makes its own); `none` where the body breaks the condition of the
embedding. -/
def embedFunction (f : Clight.function) : Option Csyntax.function := do
  let (body, σ) ← embedStatement [] f.fn_body
  guard σ.isEmpty
  return { fn_return := f.fn_return, fn_callconv := f.fn_callconv, fn_params := f.fn_params,
           fn_vars := f.fn_vars, fn_body := body }

/-- The CompCert C definition of the Clight definition `(i, d)` with the globals `g` in scope: the
elaboration of the function definition of `u` named `i` if there is one, otherwise the embedding
of `d` (an external function and a global variable are themselves). -/
def definition (t : Table) (u : Surface.TranslationUnit) (g : Globals)
    (d : positive × Common.AST.globdef (Ctypes.fundef Clight.function) Ctypes.type) :
    Option (positive × Common.AST.globdef Csyntax.fundef Ctypes.type) :=
  match (definitions u).find? (fun e => t.ident e.name == some d.1), d.2 with
  | some e, _ => return (d.1, .Gfun (.Internal (← function t g e)))
  | none, .Gfun (.Internal f) => return (d.1, .Gfun (.Internal (← embedFunction f)))
  | none, .Gfun (.External ef args r cc) => some (d.1, .Gfun (.External ef args r cc))
  | none, .Gvar v => some (d.1, .Gvar v)

/-- The CompCert C program of the unit `u` within the Clight program `q`: the definitions of `q`,
each through `definition` with the globals of `u` and `q` in scope, with the composites, the
composite environment, the public names and the main of `q`. -/
def program (t : Table) (u : Surface.TranslationUnit) (q : Clight.program) :
    Option Csyntax.program := do
  return { prog_defs := ← q.prog_defs.mapM (definition t u (globals t u q))
           prog_public := q.prog_public
           prog_main := q.prog_main
           prog_types := q.prog_types
           prog_comp_env := q.prog_comp_env
           prog_comp_env_eq := q.prog_comp_env_eq }

end CertiLean.FrontEnd.Elab
