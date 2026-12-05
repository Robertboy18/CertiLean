/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Clight
import CompCert4Lean.Cfrontend.Clight

/-!
# From LeanCodegen's CompCert 3.18 Clight to CompCert4Lean's Clight

Total, structurally recursive functions from the Clight syntax of LeanCodegen
(`LeanCodegen.CompCert.V318.Clight`, a transcription of CompCert 3.18) to the Clight syntax of
CompCert4Lean (a port of CompCert 3.17), constructor for constructor. They mirror the Rocq bridge
`audit/compcert/LeanClightRepresentation.v`, which translates the same syntax into CompCert itself.
The functions are defined for all programs. Each is structurally recursive or not recursive, so
the kernel can evaluate it; the check at the end evaluates `program` on a program with a composite
(`CertiLean.Answer` evaluates it on `int main(void) { return 42; }`).
Only definitions are given; no simulation is proved here.

Representation:
* identifiers: our `Positive` (`one`, `bit0`, `bit1`) is their `positive` (`xH`, `xO`, `xI`);
* integers: `Int` (array lengths, bitfield widths, switch cases, `memcpy` arguments, `Init_space`
  sizes, address offsets, variadic counts) maps to `Z` by `zOfInt`; `Nat` (`alignas` exponents) maps
  to `N`;
* integer and floating constants and init data: the raw bits `b : UInt32` or `UInt64` become
  `Int.repr (Z.of_nat b.toNat)` or `Int64.repr (Z.of_nat b.toNat)`, floats `Float.of_bits` and
  `Float32.of_bits` of those words, and address offsets `Ptrofs.repr`, as in the Rocq bridge;
* strings (external-function names, annotation and assembly texts, clobbers): their UTF-8 bytes,
  as a Rocq byte string, as in `RocqEncoding.renderString`;
* attributes, calling conventions, signatures, memory chunks, external functions, functions, global
  variables and definitions, composites and members: field for field and constructor for
  constructor;
* programs: `prog_public` is the translated `publicNames`, `prog_main` the translated `main`.
Every construct of either syntax has its counterpart. On values every map is injective except
`Ptrofs.repr`, which reduces address offsets modulo `2 ^ 64`, as in the Rocq bridge.

`program` takes a `Clight.ProgramInput`, the arguments of CompCert's `make_program`, and builds
the program as `make_program` does, with the composite environment of CompCert4Lean's
`build_composite_env` on the translated composite definitions. A `Concrete.CheckedProgram` `c`
translates as `program c.input`: its other fields are LeanCodegen's own composite environment
and the proof that LeanCodegen's layout check produced it, and CompCert4Lean's program carries
its own environment and proof instead.
-/

namespace CertiLean.Translate

open LeanCodegen.CompCert.V318
open CompCert4Lean
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (N positive zOfInt posOfNat)

/-- An identifier: `one`, `bit0`, `bit1` are `xH`, `xO`, `xI`. -/
def ident : Clight.Positive → positive
  | .one => .xH
  | .bit0 p => .xO (ident p)
  | .bit1 p => .xI (ident p)

/-- A natural number as a Rocq `N` (`N.of_nat`). -/
def natN : Nat → N
  | 0 => .N0
  | n + 1 => .Npos (posOfNat (n + 1))

/-- The 32-bit word of a bit pattern: `Int.repr` of its unsigned value. -/
def int32 (b : UInt32) : Lib.Integers.int :=
  Lib.Integers.Int.repr (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat b.toNat)

/-- The 64-bit word of a bit pattern: `Int64.repr` of its unsigned value. -/
def int64 (b : UInt64) : Lib.Integers.int64 :=
  Lib.Integers.Int64.repr (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat b.toNat)

/-- The double with a bit pattern: `Float.of_bits` of its word. -/
def float (b : UInt64) : Lib.Floats.float :=
  Lib.Floats.Float.of_bits (int64 b)

/-- The single with a bit pattern: `Float32.of_bits` of its word. -/
def single (b : UInt32) : Lib.Floats.float32 :=
  Lib.Floats.Float32.of_bits (int32 b)

/-- A string as the Rocq byte string of its UTF-8 bytes. -/
def str (s : String) : Foundation.RocqString.Rocq.Coq.Strings.String.string :=
  s.toUTF8.data.toList.foldr .String .EmptyString

/-- Signedness: `signed`, `unsigned` are `Signed`, `Unsigned`. -/
def signedness : Clight.Signedness → Cfrontend.Ctypes.signedness
  | .signed => .Signed
  | .unsigned => .Unsigned

/-- Integer sizes: `i8`, `i16`, `i32`, `ibool` are `I8`, `I16`, `I32`, `IBool`. -/
def intsize : Clight.IntSize → Cfrontend.Ctypes.intsize
  | .i8 => .I8
  | .i16 => .I16
  | .i32 => .I32
  | .ibool => .IBool

/-- Float sizes: `f32`, `f64` are `F32`, `F64`. -/
def floatsize : Clight.FloatSize → Cfrontend.Ctypes.floatsize
  | .f32 => .F32
  | .f64 => .F64

/-- Type attributes: the volatile flag, and the `alignas` exponent as an `N`. -/
def attr (a : Clight.Attr) : Cfrontend.Ctypes.attr where
  attr_volatile := a.volatile
  attr_alignas := a.alignAs.map natN

/-- Calling conventions, field for field, the variadic count as a `Z`. -/
def cc (c : Clight.CallingConvention) : Common.AST.calling_convention where
  cc_vararg := c.varArg.map zOfInt
  cc_unproto := c.unprototyped
  cc_structret := c.structReturn

mutual

/-- C types, constructor for constructor (`Tvoid`, `Tint`, ..., `Tunion`). -/
def type : Clight.CType → Cfrontend.Ctypes.type
  | .void => .Tvoid
  | .int s g a => .Tint (intsize s) (signedness g) (attr a)
  | .long g a => .Tlong (signedness g) (attr a)
  | .float s a => .Tfloat (floatsize s) (attr a)
  | .pointer t a => .Tpointer (type t) (attr a)
  | .array t n a => .Tarray (type t) (zOfInt n) (attr a)
  | .function ts r c => .Tfunction (types ts) (type r) (cc c)
  | .struct i a => .Tstruct (ident i) (attr a)
  | .union i a => .Tunion (ident i) (attr a)

/-- A list of C types, element by element (`List.map type`, written so that it recurses
structurally with `type`). -/
def types : List Clight.CType → List Cfrontend.Ctypes.type
  | [] => []
  | t :: ts => type t :: types ts

end

/-- Unary operators: `notBool`, `notInt`, `neg`, `absFloat` are `Onotbool`, `Onotint`, `Oneg`,
`Oabsfloat`. -/
def unop : Clight.UnaryOperation → Cfrontend.Cop.unary_operation
  | .notBool => .Onotbool
  | .notInt => .Onotint
  | .neg => .Oneg
  | .absFloat => .Oabsfloat

/-- Binary operators, in the order of both syntaxes (`add` is `Oadd`, ..., `greaterEqual` is
`Oge`). -/
def binop : Clight.BinaryOperation → Cfrontend.Cop.binary_operation
  | .add => .Oadd
  | .sub => .Osub
  | .mul => .Omul
  | .div => .Odiv
  | .mod => .Omod
  | .and => .Oand
  | .or => .Oor
  | .xor => .Oxor
  | .shiftLeft => .Oshl
  | .shiftRight => .Oshr
  | .equal => .Oeq
  | .notEqual => .One
  | .less => .Olt
  | .greater => .Ogt
  | .lessEqual => .Ole
  | .greaterEqual => .Oge

/-- Expressions, constructor for constructor; constants through `int32`, `int64`, `float` and
`single`. -/
def expr : Clight.Expr → Cfrontend.Clight.expr
  | .constInt b t => .Econst_int (int32 b) (type t)
  | .constFloat b t => .Econst_float (float b) (type t)
  | .constSingle b t => .Econst_single (single b) (type t)
  | .constLong b t => .Econst_long (int64 b) (type t)
  | .variable i t => .Evar (ident i) (type t)
  | .tempVariable i t => .Etempvar (ident i) (type t)
  | .dereference e t => .Ederef (expr e) (type t)
  | .addressOf e t => .Eaddrof (expr e) (type t)
  | .unary o e t => .Eunop (unop o) (expr e) (type t)
  | .binary o l r t => .Ebinop (binop o) (expr l) (expr r) (type t)
  | .cast e t => .Ecast (expr e) (type t)
  | .field e i t => .Efield (expr e) (ident i) (type t)
  | .sizeOf m t => .Esizeof (type m) (type t)
  | .alignOf m t => .Ealignof (type m) (type t)

/-- The machine types of annotations: `int`, `float`, `long`, `single`, `any32`, `any64` are
`Tint`, `Tfloat`, `Tlong`, `Tsingle`, `Tany32`, `Tany64`. -/
def typ : Clight.LowType → Common.AST.typ
  | .int => .Tint
  | .float => .Tfloat
  | .long => .Tlong
  | .single => .Tsingle
  | .any32 => .Tany32
  | .any64 => .Tany64

/-- The argument and result types of signatures, constructor for constructor (`bool` is
`Xbool`, ..., `pointer` is `Xptr`, `void` is `Xvoid`). -/
def xtype : Clight.ExternalType → Common.AST.xtype
  | .bool => .Xbool
  | .int8Signed => .Xint8signed
  | .int8Unsigned => .Xint8unsigned
  | .int16Signed => .Xint16signed
  | .int16Unsigned => .Xint16unsigned
  | .int => .Xint
  | .float => .Xfloat
  | .long => .Xlong
  | .single => .Xsingle
  | .pointer => .Xptr
  | .any32 => .Xany32
  | .any64 => .Xany64
  | .void => .Xvoid

/-- Signatures, field for field. -/
def sig (s : Clight.Signature) : Common.AST.signature where
  sig_args := s.arguments.map xtype
  sig_res := xtype s.result
  sig_cc := cc s.callingConvention

/-- Memory chunks, constructor for constructor (`bool` is `Mbool`, ..., `any64` is `Many64`). -/
def chunk : Clight.MemoryChunk → Common.AST.memory_chunk
  | .bool => .Mbool
  | .int8Signed => .Mint8signed
  | .int8Unsigned => .Mint8unsigned
  | .int16Signed => .Mint16signed
  | .int16Unsigned => .Mint16unsigned
  | .int32 => .Mint32
  | .int64 => .Mint64
  | .float32 => .Mfloat32
  | .float64 => .Mfloat64
  | .any32 => .Many32
  | .any64 => .Many64

/-- External functions, constructor for constructor (`external` is `EF_external`, ...,
`debug` is `EF_debug`), names and texts through `str`. -/
def ef : Clight.ExternalFunction → Common.AST.external_function
  | .external n s => .EF_external (str n) (sig s)
  | .builtin n s => .EF_builtin (str n) (sig s)
  | .runtime n s => .EF_runtime (str n) (sig s)
  | .volatileLoad c => .EF_vload (chunk c)
  | .volatileStore c => .EF_vstore (chunk c)
  | .malloc => .EF_malloc
  | .free => .EF_free
  | .memcpy n a => .EF_memcpy (zOfInt n) (zOfInt a)
  | .annotation k t ts => .EF_annot (ident k) (str t) (ts.map typ)
  | .annotationValue k t a => .EF_annot_val (ident k) (str t) (typ a)
  | .inlineAssembly t s cl => .EF_inline_asm (str t) (sig s) (cl.map str)
  | .debug k t ts => .EF_debug (ident k) (ident t) (ts.map typ)

mutual

/-- Statements, constructor for constructor (`skip` is `Sskip`, ..., `goto` is `Sgoto`). -/
def statement : Clight.Statement → Cfrontend.Clight.statement
  | .skip => .Sskip
  | .assign l r => .Sassign (expr l) (expr r)
  | .setTemp i e => .Sset (ident i) (expr e)
  | .call r f es => .Scall (r.map ident) (expr f) (es.map expr)
  | .builtin r f ts es => .Sbuiltin (r.map ident) (ef f) (types ts) (es.map expr)
  | .sequence s t => .Ssequence (statement s) (statement t)
  | .ifThenElse c s t => .Sifthenelse (expr c) (statement s) (statement t)
  | .loop s t => .Sloop (statement s) (statement t)
  | .break => .Sbreak
  | .continue => .Scontinue
  | .return e => .Sreturn (e.map expr)
  | .switch e ls => .Sswitch (expr e) (labeled ls)
  | .label i s => .Slabel (ident i) (statement s)
  | .goto i => .Sgoto (ident i)

/-- Labeled statements of a `switch`: `nil` is `LSnil`, `cons` is `LScons`, the case value
as a `Z`. -/
def labeled : Clight.LabeledStatements → Cfrontend.Clight.labeled_statements
  | .nil => .LSnil
  | .cons v s ls => .LScons (v.map zOfInt) (statement s) (labeled ls)

end

/-- A typed identifier (a parameter, local variable or temporary). -/
def typed (x : Clight.Ident × Clight.CType) : positive × Cfrontend.Ctypes.type :=
  (ident x.1, type x.2)

/-- Internal functions, field for field. -/
def function (f : Clight.Function) : Cfrontend.Clight.function where
  fn_return := type f.returnType
  fn_callconv := cc f.callingConvention
  fn_params := f.parameters.map typed
  fn_vars := f.variables.map typed
  fn_temps := f.temporaries.map typed
  fn_body := statement f.body

/-- Function definitions: `internal` is `Internal`, `external` is `External`. -/
def fundef : Clight.Fundef → Cfrontend.Ctypes.fundef Cfrontend.Clight.function
  | .internal f => .Internal (function f)
  | .external e ts r c => .External (ef e) (types ts) (type r) (cc c)

/-- Initialization data, constructor for constructor, values through `int32`, `int64`,
`single` and `float`, offsets through `Ptrofs.repr`. -/
def init : Clight.InitData → Common.AST.init_data
  | .int8 b => .Init_int8 (int32 b)
  | .int16 b => .Init_int16 (int32 b)
  | .int32 b => .Init_int32 (int32 b)
  | .int64 b => .Init_int64 (int64 b)
  | .float32 b => .Init_float32 (single b)
  | .float64 b => .Init_float64 (float b)
  | .space n => .Init_space (zOfInt n)
  | .addressOf i o => .Init_addrof (ident i) (Lib.Integers.Ptrofs.repr (zOfInt o))

/-- Global variables, field for field. -/
def globvar (v : Clight.GlobVar Clight.CType) : Common.AST.globvar Cfrontend.Ctypes.type where
  gvar_info := type v.info
  gvar_init := v.initializers.map init
  gvar_readonly := v.readonly
  gvar_volatile := v.volatile

/-- Global definitions: `function` is `Gfun`, `variable` is `Gvar`. -/
def globdef :
    Clight.GlobDef →
      Common.AST.globdef (Cfrontend.Ctypes.fundef Cfrontend.Clight.function)
        Cfrontend.Ctypes.type
  | .function f => .Gfun (fundef f)
  | .variable v => .Gvar (globvar v)

/-- Structs and unions: `struct` is `Struct`, `union` is `Union`. -/
def su : Clight.StructOrUnion → Cfrontend.Ctypes.struct_or_union
  | .struct => .Struct
  | .union => .Union

/-- Composite members: `plain` is `Member_plain`, `bitfield` is `Member_bitfield`. -/
def member : Clight.Member → Cfrontend.Ctypes.member
  | .plain i t => .Member_plain (ident i) (type t)
  | .bitfield i s g a w p =>
      .Member_bitfield (ident i) (intsize s) (signedness g) (attr a) (zOfInt w) p

/-- Composite definitions, field for field. -/
def composite (c : Clight.CompositeDefinition) : Cfrontend.Ctypes.composite_definition :=
  .Composite (ident c.name) (su c.kind) (c.members.map member) (attr c.attr)

/-- The program of a `Clight.ProgramInput`, built as CompCert's `make_program` builds it: the
translated definitions, `prog_public` the translated `publicNames`, `prog_main` the translated
`main`, `prog_types` the translated composites, and the composite environment that
`build_composite_env` computes from them, with its equation; the `.Error` of
`build_composite_env` when it fails (a duplicate or incomplete composite). -/
def program (p : Clight.ProgramInput) : Common.Errors.res Cfrontend.Clight.program :=
  match h : Cfrontend.Ctypes.build_composite_env (p.compositeTypes.map composite) with
  | .OK ce =>
      .OK
        { prog_defs := p.definitions.map fun d => (ident d.1, globdef d.2)
          prog_public := p.publicNames.map ident
          prog_main := ident p.main
          prog_types := p.compositeTypes.map composite
          prog_comp_env := ce
          prog_comp_env_eq := h }
  | .Error e => .Error e

/-! ## Checks -/

-- `program`, and so every function it uses, depends on no axioms but these three.
/-- info: 'CertiLean.Translate.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms program

/-- `struct s { int x; } g;` with `int main(void) { return g.x; }`: `s` is 2, `x` is 3, `g` is 4,
`main` is 1. -/
private def field : Clight.ProgramInput where
  compositeTypes :=
    [{ name := .bit0 .one
       kind := .struct
       members := [.plain (.bit1 .one) (.int .i32 .signed {})]
       attr := {} }]
  definitions :=
    [(.bit0 (.bit0 .one), .variable
      { info := .struct (.bit0 .one) {}
        initializers := [.space 4]
        readonly := false
        volatile := false }),
     (.one, .function (.internal
      { returnType := .int .i32 .signed {}
        callingConvention := {}
        parameters := []
        variables := []
        temporaries := []
        body := .return (some (.field (.variable (.bit0 (.bit0 .one)) (.struct (.bit0 .one) {}))
          (.bit1 .one) (.int .i32 .signed {}))) }))]
  publicNames := [.one]
  main := .one

/-- The kernel evaluates `build_composite_env` on the composite of `field` and `program field`
succeeds. -/
example : ∃ q, program field = .OK q := ⟨_, rfl⟩

end CertiLean.Translate
