/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/AST.v, cfrontend/Ctypes.v, cfrontend/Cop.v, cfrontend/Clight.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import Init

/-!
# CompCert 3.18 Clight syntax

The abstract syntax CompCert 3.18 uses in `common/AST.v`, `cfrontend/Ctypes.v`,
`cfrontend/Cop.v` and `cfrontend/Clight.v`: CompCert's `positive` identifiers with their
injective natural-number encoding, C types, unary and binary operators, expressions with
`Expr.typeOf`, external-function signatures and memory chunks, statements and labeled
statements, functions, global definitions, composite definitions, and `ProgramInput`,
the arguments accepted by `Ctypes.make_program`. Fixed-width integers and floating
constants are represented by their bit patterns; nothing here relates these encodings to
CompCert's integer and floating-point libraries.

The module also defines the two sequencing shapes generated code takes:
`Statement.makeSeq` (CompCert's left-associated `SimplExpr.makeseq`) and
`Statement.sourceSeq` (the right-associated form left when `Unblock` removes a C block),
with lemmas about appending and about when the result is not `skip`. The
`FrontendHelpers` namespace adds successor and offset arithmetic on positive identifiers
(`positiveSucc`, `positiveAdvance`) and their injectivity facts.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-- Coq's `positive`, used by CompCert for every identifier. -/
inductive Positive where
  | one
  | bit0 (rest : Positive)
  | bit1 (rest : Positive)
  deriving Repr

/-- Whether two positive identifiers have the same bits, by structural recursion: the form that compiled code runs
(`Positive.sameBits_eq`). -/
def Positive.sameBitsCompiled : Positive → Positive → Bool
  | .one, .one => true
  | .bit0 left, .bit0 right => sameBitsCompiled left right
  | .bit1 left, .bit1 right => sameBitsCompiled left right
  | _, _ => false

/-- Whether two positive identifiers have the same bits, from the lowest bit on, up to the first bit in which they differ.
It is written with the recursor: a kernel evaluation takes two recursor steps for each bit that it compares, and does
not compute the bits after the first difference. -/
noncomputable def Positive.sameBits (left : Positive) : Positive → Bool :=
  Positive.rec (motive := fun _ => Positive → Bool)
    (Positive.rec (motive := fun _ => Bool) true (fun _ _ => false) (fun _ _ => false))
    (fun _ next => Positive.rec (motive := fun _ => Bool) false (fun rest _ => next rest) (fun _ _ => false))
    (fun _ next => Positive.rec (motive := fun _ => Bool) false (fun _ _ => false) (fun rest _ => next rest)) left

/-- Compiled code compares the bits by `Positive.sameBitsCompiled`. -/
@[csimp]
theorem Positive.sameBits_eq : @Positive.sameBits = @Positive.sameBitsCompiled := by
  funext left right
  induction left generalizing right with
  | one => cases right <;> rfl
  | bit0 left same | bit1 left same =>
      cases right with
      | one => rfl
      | bit0 right | bit1 right => first | exact same right | rfl

/-- `Positive.sameBits` decides the equality of positive identifiers. -/
theorem Positive.sameBits_iff {left right : Positive} : left.sameBits right = true ↔ left = right := by
  induction left generalizing right with
  | one => cases right <;> simp [Positive.sameBits]
  | bit0 left same | bit1 left same =>
      cases right with
      | one => simp [Positive.sameBits]
      | bit0 right | bit1 right =>
          first
            | exact (same (right := right)).trans (by simp)
            | simp [Positive.sameBits]

/-- The equality of positive identifiers, decided by `Positive.sameBits`. -/
instance : DecidableEq Positive := fun left right =>
  match same : left.sameBits right with
  | true => isTrue (Positive.sameBits_iff.mp same)
  | false => isFalse fun equal => Bool.false_ne_true (same.symm.trans (Positive.sameBits_iff.mpr equal))

/-- The natural-number value of a positive identifier. -/
def Positive.toNat : Positive → Nat
  | .one => 1
  | .bit0 rest => 2 * rest.toNat
  | .bit1 rest => 2 * rest.toNat + 1

/-- `Positive.toNat` is never zero. -/
theorem Positive.toNat_pos (value : Positive) :
    0 < value.toNat := by
  induction value <;> simp_all [Positive.toNat]

/-- The natural-number encoding of positive identifiers is injective. -/
theorem Positive.toNat_injective :
    Function.Injective Positive.toNat := by
  intro left right equal
  induction left generalizing right with
  | one =>
      cases right with
      | one =>
          rfl
      | bit0 rest =>
          simp only [Positive.toNat] at equal
          have positive := Positive.toNat_pos rest
          omega
      | bit1 rest =>
          simp only [Positive.toNat] at equal
          have positive := Positive.toNat_pos rest
          omega
  | bit0 left inductionHypothesis =>
      cases right with
      | one =>
          simp only [Positive.toNat] at equal
          have positive := Positive.toNat_pos left
          omega
      | bit0 right =>
          simp only [Positive.toNat] at equal
          have restEqual :
              left.toNat = right.toNat := by
            omega
          congr
          exact inductionHypothesis restEqual
      | bit1 right =>
          simp only [Positive.toNat] at equal
          omega
  | bit1 left inductionHypothesis =>
      cases right with
      | one =>
          simp only [Positive.toNat] at equal
          have positive := Positive.toNat_pos left
          omega
      | bit0 right =>
          simp only [Positive.toNat] at equal
          omega
      | bit1 right =>
          simp only [Positive.toNat] at equal
          have restEqual :
              left.toNat = right.toNat := by
            omega
          congr
          exact inductionHypothesis restEqual

/--
Identifiers of variables, temporaries, functions, labels and composites: positives, as in
CompCert.
-/
abbrev Ident := Positive

/-- The signedness of a C integer type: `signed` or `unsigned`. -/
inductive Signedness where
  | signed
  | unsigned
  deriving Repr, DecidableEq

/-- The size of a C integer type other than `long`: 8, 16 or 32 bits, or `_Bool` (`ibool`). -/
inductive IntSize where
  | i8
  | i16
  | i32
  | ibool
  deriving Repr, DecidableEq

/-- The size of a C floating type: 32-bit `float` (`f32`) or 64-bit `double` (`f64`). -/
inductive FloatSize where
  | f32
  | f64
  deriving Repr, DecidableEq

/--
Type attributes: the `volatile` qualifier and an optional `_Alignas`, where `alignAs = some n`
requests alignment `2 ^ n`.
-/
structure Attr where
  volatile : Bool := false
  alignAs : Option Nat := none
  deriving Repr, DecidableEq

/-- The empty attribute set: not volatile, no `_Alignas`. -/
def noAttr : Attr := {}

/--
The calling-convention flags of a function type: `varArg` (`some` for a variadic function),
`unprototyped`, and `structReturn`.
-/
structure CallingConvention where
  varArg : Option Int := none
  unprototyped : Bool := false
  structReturn : Bool := false
  deriving Repr, DecidableEq

/-- The calling convention with all flags off: not variadic, prototyped, no struct return. -/
def defaultCallingConvention : CallingConvention := {}

/--
The C types of Clight (`cfrontend/Ctypes.v`): `void`, integer types other than `long` with size and
signedness, `long`, floating types, pointers, arrays with a length, function types with argument
types, result type and calling convention, and struct and union types named by identifier. Every
constructor except `void` and `function` carries attributes.
-/
inductive CType where
  | void
  | int (size : IntSize) (signedness : Signedness) (attr : Attr)
  | long (signedness : Signedness) (attr : Attr)
  | float (size : FloatSize) (attr : Attr)
  | pointer (element : CType) (attr : Attr)
  | array (element : CType) (length : Int) (attr : Attr)
  | function
      (arguments : List CType)
      (result : CType)
      (callingConvention : CallingConvention)
  | struct (name : Ident) (attr : Attr)
  | union (name : Ident) (attr : Attr)
  deriving Repr

/--
The Clight unary operators: boolean not (`!`), bitwise not (`~`), negation, and floating-point
absolute value.
-/
inductive UnaryOperation where
  | notBool
  | notInt
  | neg
  | absFloat
  deriving Repr

/--
The Clight binary operators: the arithmetic operators, the bitwise and/or/xor, the two shifts, and the
six comparisons.
-/
inductive BinaryOperation where
  | add
  | sub
  | mul
  | div
  | mod
  | and
  | or
  | xor
  | shiftLeft
  | shiftRight
  | equal
  | notEqual
  | less
  | greater
  | lessEqual
  | greaterEqual
  deriving Repr

/--
The Clight expression syntax. Integer and floating constants carry the exact
bit pattern transported to CompCert by the bridge.
-/
inductive Expr where
  | constInt (bits : UInt32) (type : CType)
  | constFloat (bits : UInt64) (type : CType)
  | constSingle (bits : UInt32) (type : CType)
  | constLong (bits : UInt64) (type : CType)
  | variable (name : Ident) (type : CType)
  | tempVariable (name : Ident) (type : CType)
  | dereference (pointer : Expr) (type : CType)
  | addressOf (value : Expr) (type : CType)
  | unary (operation : UnaryOperation) (value : Expr) (type : CType)
  | binary
      (operation : BinaryOperation)
      (left right : Expr)
      (type : CType)
  | cast (value : Expr) (type : CType)
  | field (value : Expr) (name : Ident) (type : CType)
  | sizeOf (measuredType resultType : CType)
  | alignOf (measuredType resultType : CType)
  deriving Repr

/--
The type annotation of an expression: the `CType` stored in its constructor (for `sizeOf` and
`alignOf`, the result type).
-/
def Expr.typeOf : Expr → CType
  | .constInt _ type
  | .constFloat _ type
  | .constSingle _ type
  | .constLong _ type
  | .variable _ type
  | .tempVariable _ type
  | .dereference _ type
  | .addressOf _ type
  | .unary _ _ type
  | .binary _ _ _ type
  | .cast _ type
  | .field _ _ type
  | .sizeOf _ type
  | .alignOf _ type => type

/--
The machine value types used in annotation and debug builtins: 32-bit integer (`int`), 64-bit
float (`float`), 64-bit integer (`long`), 32-bit float (`single`), and `any32`/`any64`.
-/
inductive LowType where
  | int
  | float
  | long
  | single
  | any32
  | any64

/--
The argument and result types of an external-function `Signature`: `bool`, signed and unsigned
8- and 16-bit integers, 32-bit `int`, `float`, `long`, `single`, `pointer`, `any32`, `any64`, and
`void`.
-/
inductive ExternalType where
  | bool
  | int8Signed
  | int8Unsigned
  | int16Signed
  | int16Unsigned
  | int
  | float
  | long
  | single
  | pointer
  | any32
  | any64
  | void

/--
The signature of an external function: argument types, result type, and calling convention
(by default `defaultCallingConvention`).
-/
structure Signature where
  arguments : List ExternalType
  result : ExternalType
  callingConvention : CallingConvention := defaultCallingConvention

/--
The memory chunks of loads and stores: `bool`, signed and unsigned 8- and 16-bit integers, 32- and
64-bit integers, 32- and 64-bit floats, and `any32`/`any64`.
-/
inductive MemoryChunk where
  | bool
  | int8Signed
  | int8Unsigned
  | int16Signed
  | int16Unsigned
  | int32
  | int64
  | float32
  | float64
  | any32
  | any64

/--
The targets of an external call or builtin: named external functions, builtins and runtime
functions with their signatures, volatile loads and stores of a chunk, `malloc`, `free`, `memcpy` with
size and alignment, annotations, inline assembly, and debug information.
-/
inductive ExternalFunction where
  | external (name : String) (signature : Signature)
  | builtin (name : String) (signature : Signature)
  | runtime (name : String) (signature : Signature)
  | volatileLoad (chunk : MemoryChunk)
  | volatileStore (chunk : MemoryChunk)
  | malloc
  | free
  | memcpy (size alignment : Int)
  | annotation
      (kind : Positive)
      (text : String)
      (arguments : List LowType)
  | annotationValue
      (kind : Positive)
      (text : String)
      (argument : LowType)
  | inlineAssembly
      (text : String)
      (signature : Signature)
      (clobbers : List String)
  | debug
      (kind : Positive)
      (text : Ident)
      (arguments : List LowType)

mutual

  /--
  Clight statements (`cfrontend/Clight.v`): `skip`, assignment through an lvalue, assignment of a
  temporary, function call, builtin call, sequence, conditional, `loop body increment` (an infinite loop
  that runs `increment` after each `body`), `break`, `continue`, `return`, `switch`, label, and `goto`.
  -/
  inductive Statement where
    | skip
    | assign (left right : Expr)
    | setTemp (name : Ident) (value : Expr)
    | call
        (result : Option Ident)
        (function : Expr)
        (arguments : List Expr)
    | builtin
        (result : Option Ident)
        (function : ExternalFunction)
        (typeArguments : List CType)
        (arguments : List Expr)
    | sequence (first second : Statement)
    | ifThenElse
        (condition : Expr)
        (thenBranch elseBranch : Statement)
    | loop (body increment : Statement)
    | break
    | continue
    | return (value : Option Expr)
    | switch (discriminant : Expr) (cases : LabeledStatements)
    | label (name : Ident) (body : Statement)
    | goto (name : Ident)

  /--
  The cases of a `switch`: a list of bodies, each labeled `some n` (`case n:`) or `none`
  (`default:`).
  -/
  inductive LabeledStatements where
    | nil
    | cons
        (value : Option Int)
        (body : Statement)
        (tail : LabeledStatements)

end

/--
Left-associated sequencing from an accumulator: `makeSeqFrom s [a, b]` is
`sequence (sequence s a) b`. `makeSeq` (CompCert 3.18 `SimplExpr.makeseq`) starts it from `skip`.
-/
def Statement.makeSeqFrom : Statement → List Statement → Statement
  | result, [] => result
  | result, head :: tail =>
      makeSeqFrom (.sequence result head) tail

/--
CompCert 3.18 `SimplExpr.makeseq`: `makeSeqFrom` started from `skip`, so `makeSeq [a, b]` is
`sequence (sequence skip a) b`.
-/
def Statement.makeSeq (statements : List Statement) : Statement :=
  makeSeqFrom .skip statements

/--
Left-associated sequencing over a nonempty statement list cannot produce
`skip`, regardless of the initial accumulator.
-/
theorem Statement.makeSeqFrom_ne_skip_of_nonempty
    (initial : Statement)
    (statements : List Statement)
    (hnonempty : statements ≠ []) :
    Statement.makeSeqFrom initial statements ≠ .skip := by
  induction statements generalizing initial with
  | nil =>
      exact (hnonempty rfl).elim
  | cons statement statements inductionHypothesis =>
      cases statements with
      | nil =>
          simp only [Statement.makeSeqFrom]
          intro impossible
          cases impossible
      | cons next rest =>
          rw [Statement.makeSeqFrom]
          exact
            inductionHypothesis
              (.sequence initial statement)
              (by simp)

/-- `makeSeq` of a nonempty statement list is not `skip`. -/
theorem Statement.makeSeq_ne_skip_of_nonempty
    (statements : List Statement)
    (hnonempty : statements ≠ []) :
    Statement.makeSeq statements ≠ .skip :=
  Statement.makeSeqFrom_ne_skip_of_nonempty .skip statements hnonempty

/--
The right-associated sequencing produced when CompCert's `Unblock` pass
removes a C block. Empty statements are discarded by `Cutil.sseq`.
-/
def Statement.sourceSequence (left right : Statement) : Statement :=
  match left, right with
  | .skip, result
  | result, .skip => result
  | _, _ => .sequence left right

/--
Right-associated sequencing of a statement list with `sourceSequence`, which drops the entries
that are `skip`; the empty list gives `skip`.
-/
def Statement.sourceSeq : List Statement → Statement
  | [] => .skip
  | head :: tail => sourceSequence head (sourceSeq tail)

/-- `sourceSeq` of a one-element list is that statement. -/
@[simp]
theorem Statement.sourceSeq_singleton
    (statement : Statement) :
    Statement.sourceSeq [statement] = statement := by
  cases statement <;>
    rfl

/-- `sourceSequence left right` is `skip` exactly when `left` and `right` are both `skip`. -/
theorem Statement.sourceSequence_eq_skip_iff
    (left right : Statement) :
    Statement.sourceSequence left right = .skip ↔
      left = .skip ∧ right = .skip := by
  cases left <;> cases right <;>
    simp [Statement.sourceSequence]

/--
A statement-list prefix erased entirely by `Cutil.sseq` can be removed from
the front of a larger generated source sequence.
-/
theorem Statement.sourceSeq_append_of_left_skip
    (left right : List Statement)
    (hleft :
      Statement.sourceSeq left = .skip) :
    Statement.sourceSeq (left ++ right) =
      Statement.sourceSeq right := by
  induction left with
  | nil =>
      rfl
  | cons statement left inductionHypothesis =>
      have hparts :
          statement = .skip ∧
            Statement.sourceSeq left = .skip :=
        (Statement.sourceSequence_eq_skip_iff
          statement (Statement.sourceSeq left)).mp (by
            simpa only [Statement.sourceSeq] using hleft)
      rcases hparts with ⟨rfl, htail⟩
      simpa only [List.cons_append, Statement.sourceSeq,
        Statement.sourceSequence] using
          inductionHypothesis htail

/--
A nonempty executable suffix keeps an appended generated source sequence from
being erased by `Cutil.sseq`, regardless of the statements before it.
-/
theorem Statement.sourceSeq_append_ne_skip_of_right
    (left right : List Statement)
    (hright :
      Statement.sourceSeq right ≠ .skip) :
    Statement.sourceSeq (left ++ right) ≠ .skip := by
  induction left with
  | nil =>
      simpa only [List.nil_append] using hright
  | cons statement left inductionHypothesis =>
      simp only [List.cons_append, Statement.sourceSeq]
      intro hsequence
      have htail :
          Statement.sourceSeq (left ++ right) = .skip :=
        (Statement.sourceSequence_eq_skip_iff
          statement
          (Statement.sourceSeq (left ++ right))).mp hsequence |>.2
      exact inductionHypothesis htail

/--
A nonempty executable prefix keeps an appended generated source sequence from
being erased by `Cutil.sseq`, independently of the statements after it.
-/
theorem Statement.sourceSeq_append_ne_skip_of_left
    (left right : List Statement)
    (hleft :
      Statement.sourceSeq left ≠ .skip) :
    Statement.sourceSeq (left ++ right) ≠ .skip := by
  induction left with
  | nil =>
      exact (hleft rfl).elim
  | cons statement left inductionHypothesis =>
      simp only [List.cons_append, Statement.sourceSeq]
      intro hsequence
      have hparts :
          statement = .skip ∧
            Statement.sourceSeq (left ++ right) = .skip :=
        (Statement.sourceSequence_eq_skip_iff
          statement
          (Statement.sourceSeq (left ++ right))).mp hsequence
      have htail :
          Statement.sourceSeq left ≠ .skip := by
        intro tailSkip
        exact hleft <| by
          simp only [Statement.sourceSeq, hparts.1, tailSkip,
            Statement.sourceSequence]
      exact inductionHypothesis htail hparts.2

/--
A non-skip head keeps a generated source sequence non-skip, independently of
its remaining statements.
-/
theorem Statement.sourceSeq_cons_ne_skip_of_head
    (statement : Statement)
    (statements : List Statement)
    (hstatement : statement ≠ .skip) :
    Statement.sourceSeq (statement :: statements) ≠ .skip := by
  simp only [Statement.sourceSeq]
  intro hsequence
  exact hstatement <|
    (Statement.sourceSequence_eq_skip_iff
      statement
      (Statement.sourceSeq statements)).mp hsequence |>.1

/--
Appending a label makes a generated source sequence nonempty, regardless of
whether preceding statements are erased by `sourceSequence`.
-/
theorem Statement.sourceSeq_append_label_ne_skip
    (statements : List Statement)
    (identifier : Ident)
    (body : Statement) :
    Statement.sourceSeq
      (statements ++ [.label identifier body]) ≠ .skip := by
  induction statements with
  | nil =>
      simp only [List.nil_append, Statement.sourceSeq_singleton]
      intro impossible
      contradiction
  | cons statement statements inductionHypothesis =>
      simp only [List.cons_append, Statement.sourceSeq]
      intro sequenceSkip
      have tailSkip :
          Statement.sourceSeq
              (statements ++ [.label identifier body]) =
            .skip :=
        (Statement.sourceSequence_eq_skip_iff
          statement
          (Statement.sourceSeq
            (statements ++ [.label identifier body]))).mp sequenceSkip |>.2
      exact inductionHypothesis tailSkip

/--
A Clight internal function: return type, calling convention, parameters, local variables (which
live in memory), temporaries, and body.
-/
structure Function where
  returnType : CType
  callingConvention : CallingConvention
  parameters : List (Ident × CType)
  variables : List (Ident × CType)
  temporaries : List (Ident × CType)
  body : Statement

/--
A function definition: an internal `Function`, or an external function with its argument types,
result type and calling convention.
-/
inductive Fundef where
  | internal (function : Function)
  | external
      (function : ExternalFunction)
      (arguments : List CType)
      (result : CType)
      (callingConvention : CallingConvention)

/--
The initializer items of a global variable: integer and floating constants by bit pattern (8- and
16-bit values held in a `UInt32`), `space n` (n zero bytes), and `addressOf name offset` (the address
of a global plus a byte offset).
-/
inductive InitData where
  | int8 (bits : UInt32)
  | int16 (bits : UInt32)
  | int32 (bits : UInt32)
  | int64 (bits : UInt64)
  | float32 (bits : UInt32)
  | float64 (bits : UInt64)
  | space (bytes : Int)
  | addressOf (name : Ident) (offset : Int)

/--
A global variable: its information `info` (the C type, in a Clight program), its initializers, and
its `readonly` and `volatile` flags.
-/
structure GlobVar (Info : Type) where
  info : Info
  initializers : List InitData
  readonly : Bool
  volatile : Bool

/-- A global definition of a Clight program: a function or a variable. -/
inductive GlobDef where
  | function (definition : Fundef)
  | variable (definition : GlobVar CType)

/-- Whether a composite type is a `struct` or a `union`. -/
inductive StructOrUnion where
  | struct
  | union

/--
A member of a struct or union: a plain field with its type, or a bit field with its integer size,
signedness, attributes, width, and padding flag.
-/
inductive Member where
  | plain (name : Ident) (type : CType)
  | bitfield
      (name : Ident)
      (size : IntSize)
      (signedness : Signedness)
      (attr : Attr)
      (width : Int)
      (padding : Bool)

/-- The definition of a struct or union: its name, kind, members, and attributes. -/
structure CompositeDefinition where
  name : Ident
  kind : StructOrUnion
  members : List Member
  attr : Attr

/--
The proof-relevant inputs to CompCert 3.18's `Ctypes.make_program`.

CompCert's `make_program` builds the `Clight.program`, with its checked composite
environment, from these fields.
-/
structure ProgramInput where
  compositeTypes : List CompositeDefinition
  definitions : List (Ident × GlobDef)
  publicNames : List Ident
  main : Ident

end CertiLean.CompCert.V318.Clight

namespace CertiLean.CompCert.V318.FrontendHelpers

open Clight

/-- Successor on positive binary identifiers (CompCert's `Pos.succ`). -/
def positiveSucc : Positive → Positive
  | .one => .bit0 .one
  | .bit0 rest => .bit1 rest
  | .bit1 rest => .bit0 (positiveSucc rest)

/-- Advance a positive identifier by a natural-number offset. -/
def positiveAdvance (value : Positive) : Nat → Positive
  | 0 => value
  | offset + 1 => positiveSucc (positiveAdvance value offset)

/-- `positiveSucc` adds one to the natural-number value. -/
theorem positiveSucc_toNat (value : Positive) :
    (positiveSucc value).toNat = value.toNat + 1 := by
  induction value with
  | one =>
      rfl
  | bit0 rest =>
      rfl
  | bit1 rest inductionHypothesis =>
      simp only [positiveSucc, Positive.toNat, inductionHypothesis]
      omega

/-- `positiveAdvance value offset` has natural-number value `value.toNat + offset`. -/
theorem positiveAdvance_toNat
    (value : Positive)
    (offset : Nat) :
    (positiveAdvance value offset).toNat =
      value.toNat + offset := by
  induction offset with
  | zero =>
      rfl
  | succ offset inductionHypothesis =>
      simp only [positiveAdvance, positiveSucc_toNat,
        inductionHypothesis]
      omega

/-- For a fixed start `value`, `positiveAdvance value` is injective in the offset. -/
theorem positiveAdvance_injective
    (value : Positive) :
    Function.Injective (positiveAdvance value) := by
  intro left right equality
  have valuesEqual :=
    congrArg Positive.toNat equality
  simp only [positiveAdvance_toNat] at valuesEqual
  omega

end CertiLean.CompCert.V318.FrontendHelpers

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.CompCert.V318.Clight.Expr.typeOf CertiLean.CompCert.V318.Clight.Statement.makeSeq
