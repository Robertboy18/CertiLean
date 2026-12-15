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

import Init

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

namespace CertiLean.CompCert.V318.Clight

/-- Coq's `positive`, used by CompCert for every identifier. -/
inductive Positive where
  | one
  | bit0 (rest : Positive)
  | bit1 (rest : Positive)
  deriving Repr, DecidableEq

/-- The natural-number value of a positive identifier. -/
def Positive.toNat : Positive → Nat
  | .one => 1
  | .bit0 rest => 2 * rest.toNat
  | .bit1 rest => 2 * rest.toNat + 1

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

abbrev Ident := Positive

/-- The signedness of a C integer type: `signed` or `unsigned`. -/
inductive Signedness where
  | signed
  | unsigned
  deriving Repr, DecidableEq

inductive IntSize where
  | i8
  | i16
  | i32
  | ibool
  deriving Repr, DecidableEq

inductive FloatSize where
  | f32
  | f64
  deriving Repr, DecidableEq

structure Attr where
  volatile : Bool := false
  alignAs : Option Nat := none
  deriving Repr, DecidableEq

def noAttr : Attr := {}

structure CallingConvention where
  varArg : Option Int := none
  unprototyped : Bool := false
  structReturn : Bool := false
  deriving Repr, DecidableEq

def defaultCallingConvention : CallingConvention := {}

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

inductive UnaryOperation where
  | notBool
  | notInt
  | neg
  | absFloat
  deriving Repr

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

inductive LowType where
  | int
  | float
  | long
  | single
  | any32
  | any64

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

structure Signature where
  arguments : List ExternalType
  result : ExternalType
  callingConvention : CallingConvention := defaultCallingConvention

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

  inductive LabeledStatements where
    | nil
    | cons
        (value : Option Int)
        (body : Statement)
        (tail : LabeledStatements)

end

/-- CompCert 3.18 `SimplExpr.makeseq`: left-associated with an initial skip. -/
def Statement.makeSeqFrom : Statement → List Statement → Statement
  | result, [] => result
  | result, head :: tail =>
      makeSeqFrom (.sequence result head) tail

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

/-- `makeSeq` over a nonempty statement list is executable. -/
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

def Statement.sourceSeq : List Statement → Statement
  | [] => .skip
  | head :: tail => sourceSequence head (sourceSeq tail)

@[simp]
theorem Statement.sourceSeq_singleton
    (statement : Statement) :
    Statement.sourceSeq [statement] = statement := by
  cases statement <;>
    rfl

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

structure Function where
  returnType : CType
  callingConvention : CallingConvention
  parameters : List (Ident × CType)
  variables : List (Ident × CType)
  temporaries : List (Ident × CType)
  body : Statement

inductive Fundef where
  | internal (function : Function)
  | external
      (function : ExternalFunction)
      (arguments : List CType)
      (result : CType)
      (callingConvention : CallingConvention)

inductive InitData where
  | int8 (bits : UInt32)
  | int16 (bits : UInt32)
  | int32 (bits : UInt32)
  | int64 (bits : UInt64)
  | float32 (bits : UInt32)
  | float64 (bits : UInt64)
  | space (bytes : Int)
  | addressOf (name : Ident) (offset : Int)

structure GlobVar (Info : Type) where
  info : Info
  initializers : List InitData
  readonly : Bool
  volatile : Bool

inductive GlobDef where
  | function (definition : Fundef)
  | variable (definition : GlobVar CType)

inductive StructOrUnion where
  | struct
  | union

inductive Member where
  | plain (name : Ident) (type : CType)
  | bitfield
      (name : Ident)
      (size : IntSize)
      (signedness : Signedness)
      (attr : Attr)
      (width : Int)
      (padding : Bool)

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
