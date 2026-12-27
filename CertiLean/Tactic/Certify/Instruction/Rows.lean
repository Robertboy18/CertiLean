/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CstrToNat
public import CertiLean.EndToEnd.Closing
public import CertiLean.Simulation.Concrete.Data.GeneratedClosures
public import CertiLean.Simulation.Concrete.Layers.StringAllocation
public import CertiLean.Simulation.Concrete.UnsignedToNat

/-!
# Instruction rows: the `lean.h` functions that the C file calls for instructions

The header rows of the call route (`Calls.HeaderNode`) are keyed by the C symbol of a Lean
`@[extern]` function. For a `Nat` literal the emitter selects `lean_unsigned_to_nat` below `2 ^ 32`,
`lean_uint64_to_nat` on `[2 ^ 32, 2 ^ 64)`, and `lean_cstr_to_nat` from `2 ^ 64` on. A string literal
calls `lean_mk_string_unchecked`, a partial application `lean_alloc_closure` and `lean_closure_set`, an
application `lean_apply_1`, and `box`, `unbox`, `inc` and `dec` are `lean_box`, `lean_unbox`,
`lean_inc_ref` and `lean_dec`. For each symbol in `instructionRows` (which does not include the
word wrapper), the table records where its call
takes its transition in the Clight model of the program of a `Closing.Input` (`RowSource`: a body
that the program defines, the rules of a runtime layer, and whether the dispatcher of the total correctness
claim stacks that layer), its value on the call route's values, and the theorems that give that
transition. A row with no theorem is a missing fact. The names of the theorems are checked when this
module is elaborated.

The first row is proved here for every program on the call route:

* `lp64UnsignedToNatFunction`: the Clight function of `lean_unsigned_to_nat` over the LP64
  identifiers, the value of the closed term `lp64UnsignedToNatFunction?`, which the kernel
  evaluates (`lp64UnsignedToNatFunction?_isSome`);
* `lp64UnsignedToNatFunction_eq`: it is the `lean_unsigned_to_nat` of the literal header of every
  certificate (`unsignedToNatFunction_eq`: the body names only `n`, the fresh identifier `0` and
  `lean_usize_to_nat`, whose identifiers every two identifier certificates share);
* `Closing.Input.unsignedToNat_mem`: the program of every input defines it at the LP64 identifier
  of `lean_unsigned_to_nat`, as the header's function (`unsignedToNatMember`, kept by
  `Program.Certificate.headerDefinition_mem`); the lowered file does not define it;
* `Closing.Input.unsignedToNat_computes`: at every runtime interface, its call on every `UInt32`
  value `.int value` `Computes` the tagged `Nat` `.long (taggedWord value.toNat)`
  (`Clight1Literal.literalUnsignedToNat_computes` at the input's certificate and literal header).

`lean_unsigned_to_nat` is the body of the Clight1 header, so its call is internal and silent at
every runtime interface, as `lean_usize_to_nat`'s is (`Closing.Input.usizeToNat_mem`).

The row of `lean_mk_string_unchecked` names `exists_stringAllocationMemory_of_literal` (on a
generated string literal the call returns, with the memory effect `stringAllocationMemory`, and the
fresh string's `m_data` holds the literal's UTF-8 bytes) and `Includes.string` (a runtime with the
calls of the string layer has one on each literal). The row of `lean_cstr_to_nat` names its contract
and `ContractLayer.IncludesOf.cstrToNat` (a runtime that meets the contract has a call on the digits
of each number). The dispatcher stacks neither, so the `dispatcher` of the two rows is `false`.

The call route takes the first row (`Calls.instructionNodes`: a call of `lean_unsigned_to_nat` is
a leaf of its call graph, by `Closing.Input.unsignedToNat_mem` and
`Closing.Input.unsignedToNat_computes`); no route takes another row yet. The rows of the closure
layers (`lean_alloc_closure`, `lean_closure_set`, `lean_apply_1`) name the model of this tree, which
follows Lean 4.37's `lean_apply_1`: it reads the function and the fixed arguments, frees the closure
(or runs `lean_dec_ref` on it) and then makes the call.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.InstructionRows

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- **`lean_unsigned_to_nat` is the same over every certified identifiers.** Over every two literal
slices of identifiers of a context that resolve their C names
(`LiteralInlineClight.IdentifierCertificate`), the Clight1 body of `lean_unsigned_to_nat`
(`Clight1.LiteralHeader.unsignedToNatFunction`) is the same: it names only the identifiers of `n`,
of the fresh temporary `0` and of `lean_usize_to_nat`. -/
theorem unsignedToNatFunction_eq {context : ToClight.Context}
    {ids₁ ids₂ : LiteralInlineClight.Identifiers}
    (identified₁ : LiteralInlineClight.IdentifierCertificate context ids₁)
    (identified₂ : LiteralInlineClight.IdentifierCertificate context ids₂) :
    Clight1.LiteralHeader.unsignedToNatFunction context ids₁ =
      Clight1.LiteralHeader.unsignedToNatFunction context ids₂ := by
  have parameter : ids₁.parameter = ids₂.parameter :=
    Option.some.inj
      (identified₁.parameterIdentifier_eq.symm.trans identified₂.parameterIdentifier_eq)
  have first : ids₁.firstCallTemporary = ids₂.firstCallTemporary :=
    Option.some.inj (identified₁.firstCallTemporaryIdentifier_eq.symm.trans
      identified₂.firstCallTemporaryIdentifier_eq)
  have usize : ids₁.usizeToNat = ids₂.usizeToNat :=
    Option.some.inj
      (identified₁.usizeToNatIdentifier_eq.symm.trans identified₂.usizeToNatIdentifier_eq)
  simp only [Clight1.LiteralHeader.unsignedToNatFunction, LiteralInlineClight.unsignedToNatFunction,
    LiteralInlineClight.usizeToNatFunctionExpression, parameter, first, usize]

/-- The Clight function of `lean_unsigned_to_nat`: `Clight1.LiteralHeader.unsignedToNatFunction`
over the LP64 identifiers of the literal slice (`LiteralInlineClight.identifiers`). It is the
function of the literal header of every certificate (`lp64UnsignedToNatFunction?_eq`), and a closed
term that the kernel evaluates. -/
def lp64UnsignedToNatFunction? : Option Clight.Function :=
  match LiteralInlineClight.identifiers LP64ClightContext.context with
  | .ok ids => some (Clight1.LiteralHeader.unsignedToNatFunction LP64ClightContext.context ids)
  | _ => none

/-- The LP64 identifiers of the literal slice resolve, so `lp64UnsignedToNatFunction?` has a
function. -/
theorem lp64UnsignedToNatFunction?_isSome : lp64UnsignedToNatFunction?.isSome = true := by
  decide

/-- The Clight function of `lean_unsigned_to_nat` over the LP64 identifiers of the literal slice:
the function of `lp64UnsignedToNatFunction?` (`lp64UnsignedToNatFunction?_isSome`). -/
def lp64UnsignedToNatFunction : Clight.Function :=
  lp64UnsignedToNatFunction?.get lp64UnsignedToNatFunction?_isSome

/-- **`lp64UnsignedToNatFunction?` is the `lean_unsigned_to_nat` of every literal header.** For every
literal header `header` of the LP64 context, `lp64UnsignedToNatFunction?` is the header's
`lean_unsigned_to_nat` (`unsignedToNatFunction_eq` at the LP64 identifiers and the header's). -/
theorem lp64UnsignedToNatFunction?_eq {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader) :
    lp64UnsignedToNatFunction? =
      some (Clight1.LiteralHeader.unsignedToNatFunction LP64ClightContext.context
        header.literalIds) := by
  obtain ⟨ids, literal⟩ :
      ∃ ids, LiteralInlineClight.identifiers LP64ClightContext.context = .ok ids := ⟨_, rfl⟩
  rw [lp64UnsignedToNatFunction?, literal]
  exact congrArg some (unsignedToNatFunction_eq
    (LiteralInlineClight.identifierCertificate_of_identifiers _ _ literal)
    header.inline.literalIdentifiers)

/-- **`lp64UnsignedToNatFunction` is the `lean_unsigned_to_nat` of every literal header** of the
LP64 context (`lp64UnsignedToNatFunction?_eq`). -/
theorem lp64UnsignedToNatFunction_eq {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader) :
    lp64UnsignedToNatFunction =
      Clight1.LiteralHeader.unsignedToNatFunction LP64ClightContext.context header.literalIds :=
  Option.some.inj ((Option.some_get lp64UnsignedToNatFunction?_isSome).trans
    (lp64UnsignedToNatFunction?_eq header))

/-- The literal header's identifier of `lean_unsigned_to_nat` is its LP64 identifier. -/
theorem sourceIdentifier_unsignedToNat {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader) :
    LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat" = header.literalIds.unsignedToNat := by
  have resolved := header.inline.literalIdentifiers.unsignedToNatIdentifier_eq
  change
    some (LP64ClightContext.sourceIdentifier LiteralInlineClight.unsignedToNatName) =
      some header.literalIds.unsignedToNat at resolved
  exact Option.some.inj resolved

/-- The program of every input defines `lean_unsigned_to_nat` (at its LP64 identifier) as the
function `lp64UnsignedToNatFunction`: the header's `lean_unsigned_to_nat`
(`Clight1.LiteralRuntimeHeader.InlineBoundaryCertificate.unsignedToNatMember`, from the header of either
stage, `Closing.Input.headerCertificates`), which the assembled program keeps
(`Program.Certificate.headerDefinition_mem`). The lowered file does not define it. -/
theorem _root_.CertiLean.EndToEnd.Closing.Input.unsignedToNat_mem (input : Closing.Input) :
    (LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat",
        .function (.internal lp64UnsignedToNatFunction)) ∈
      input.program.input.definitions := by
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [lp64UnsignedToNatFunction_eq header, sourceIdentifier_unsignedToNat header]
  exact input.programCertificate.headerDefinition_mem header.inline.unsignedToNatMember

/-- **`lean_unsigned_to_nat` computes `lean_box(value)` in every program of the call route.** For
every input, at every runtime interface and for every `UInt32` value `value`, the call of the
program's `lean_unsigned_to_nat` (`lp64UnsignedToNatFunction`, `Closing.Input.unsignedToNat_mem`) on
`.int value` `Computes` `.long (taggedWord value.toNat)`
(`Clight1Literal.literalUnsignedToNat_computes` at the input's certificate and literal header). It
is silent: the call is internal, with no external call. -/
theorem _root_.CertiLean.EndToEnd.Closing.Input.unsignedToNat_computes (input : Closing.Input)
    (runtime : Runtime.Interface) (value : UInt32) :
    CertiLean.Runtime.Header.Inline.Computes input.program runtime lp64UnsignedToNatFunction
      [.int value] (.long (taggedWord value.toNat)) := by
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [lp64UnsignedToNatFunction_eq header]
  exact Clight1Literal.literalUnsignedToNat_computes input.programCertificate input.program rfl
    header runtime value

/-- Where the call of a C symbol takes its transition in the Clight model of a program of the call
route. -/
inductive RowSource where
  /-- The program defines the function: a body of the Clight1 header or of the lowered file. -/
  | body
  /-- An external call, answered by the rules `rules` (the `Call` inductive of a runtime layer, or a
  contract);
  `dispatcher` says whether `EndToEnd.dispatcher`, the runtime interface of the total correctness claim of
  the module route, stacks that layer. -/
  | layer (rules : Name) (dispatcher : Bool)
  /-- An external call that no runtime layer answers. -/
  | unanswered
  /-- A symbol that the Clight1 header neither defines nor declares. -/
  | notInHeader

/-- One `lean.h` function that the C file calls for an instruction: its C symbol, where its call
takes its transition (`RowSource`), its value on the call route's values, and the theorems that
give that transition (none: the fact is missing). -/
structure InstructionRow where
  symbol : String
  source : RowSource
  meaning : String
  theorems : List Name

/-- The instruction rows, in this order: the literal chain of `Int` comparisons, the closures, the
string and large literals, then the other `lean.h` functions that the toolchain's C of a goal
calls. The source of a row is that of the symbol in a program lowered under the Clight1 header
(`Config.lp64`, the call route's). -/
def instructionRows : List InstructionRow := [
  { symbol := "lean_unsigned_to_nat", source := .body
    meaning := "a `Nat` literal below 2 ^ 32: `.int n` to the tagged `Nat` `lean_box n`"
    theorems := [``Closing.Input.unsignedToNat_computes, ``Closing.Input.unsignedToNat_mem,
      ``Clight1Literal.literalUnsignedToNat_computes] },
  { symbol := "lean_dec", source := .layer ``RefCountRuntimeLayer.Call true
    meaning := "`dec` of a tagged scalar: no effect, the memory unchanged"
    theorems := [``RefCountRuntimeLayer.exists_taggedDec_transition,
      ``dataRuntimeIncludes_dispatcher, ``externalsFunctional_dispatcher] },
  { symbol := "lean_is_scalar", source := .layer ``IsScalarRuntimeLayer.Call true
    meaning := "1 on a tagged scalar, 0 on a heap object; the lowered unit declares it (the Clight1 \
      header does not)"
    theorems := [``IsScalarRuntimeLayer.tagged_external, ``IsScalarRuntimeLayer.heap_external,
      ``dataRuntimeIncludes_dispatcher] },
  { symbol := "lean_unbox", source := .unanswered
    meaning := "the payload `n` of the tagged scalar `lean_box n`; the Clight1 header declares it \
      without a body and no layer of the dispatcher has a rule for it (the inline-closure header \
      defines its body)"
    theorems := [] },
  { symbol := "lean_nat_to_int", source := .body
    meaning := "a small `Nat` to the `Int` of the same tagged word; its lowered body calls \
      `lean_is_scalar` and `lean_unbox`"
    theorems := [] },
  { symbol := "lean_int_dec_eq", source := .body
    meaning := "`decide (a = b)` on two `Int`s; on scalars its lowered body calls `lean_is_scalar`"
    theorems := [] },
  { symbol := "lean_int_dec_le", source := .body
    meaning := "`decide (a ≤ b)` on two `Int`s; on scalars its lowered body calls `lean_is_scalar` \
      and `lean_unbox`"
    theorems := [] },
  { symbol := "lean_int_dec_lt", source := .body
    meaning := "`decide (a < b)` on two `Int`s; on scalars its lowered body calls `lean_is_scalar` \
      and `lean_unbox`"
    theorems := [] },
  { symbol := "lean_box", source := .body
    meaning := "the tagged scalar `2 * n + 1` of `n`"
    theorems := [] },
  { symbol := "lean_alloc_closure", source := .layer ``ClosureRuntimeLayer.Call true
    meaning := "a fresh closure block of a function pointer, its arity and its number of fixed \
      arguments"
    theorems := [``ClosureRuntimeLayer.Includes.allocation, ``closureRuntimeIncludes_dispatcher,
      ``externalsFunctional_dispatcher_closures] },
  { symbol := "lean_closure_set", source := .layer ``ClosureRuntimeLayer.Call true
    meaning := "the store of a fixed argument of a closure block"
    theorems := [``ClosureRuntimeLayer.Includes.setter, ``closureRuntimeIncludes_dispatcher] },
  { symbol := "lean_apply_1", source := .layer ``ClosureApplicationRuntimeLayer.Call false
    meaning := "the run of the closure's function on its fixed arguments and the argument, after \
      the release of the closure"
    theorems := [``ClosureApplicationRuntimeLayer.exclusive_external,
      ``externalsFunctional_applyDispatcher] },
  { symbol := "lean_inc_ref", source := .layer ``RefCountRuntimeLayer.Call true
    meaning := "the count of a heap object, plus one"
    theorems := [``RefCountRuntimeLayer.exists_incrementMemory] },
  { symbol := "lean_dec_ref", source := .layer ``RefCountRuntimeLayer.Call true
    meaning := "the count of a heap object, minus one, or its release"
    theorems := [``RefCountRuntimeLayer.exists_heapDec_transition] },
  { symbol := "lean_mk_string_unchecked", source := .layer ``StringRuntimeLayer.Call false
    meaning := "a fresh string object of a C string literal"
    theorems := [``exists_stringAllocationMemory_of_literal, ``Includes.string] },
  { symbol := "lean_cstr_to_nat", source := .layer ``Contract.cstrToNatEntry false
    meaning := "a `Nat` literal from 2 ^ 64 on, from its decimal C string"
    theorems := [``ContractLayer.IncludesOf.cstrToNat] },
  { symbol := "lean_inc", source := .layer ``RefCountRuntimeLayer.Call true
    meaning := "no effect on a tagged scalar; the count of a heap object, plus one"
    theorems := [``RefCountRuntimeLayer.Call.taggedInc, ``RefCountRuntimeLayer.Call.heapInc,
      ``dataRuntimeIncludes_dispatcher] },
  { symbol := "lean_inc_n", source := .layer ``RefCountRuntimeLayer.Call true
    meaning := "no effect on a tagged scalar; the count of a heap object, plus `n`"
    theorems := [``RefCountRuntimeLayer.Call.taggedIncN, ``RefCountRuntimeLayer.Call.heapIncN,
      ``dataRuntimeIncludes_dispatcher] },
  { symbol := "lean_inc_ref_n", source := .layer ``RefCountRuntimeLayer.Call true
    meaning := "the count of a heap object, plus `n`"
    theorems := [``RefCountRuntimeLayer.Call.heapIncN, ``dataRuntimeIncludes_dispatcher] },
  { symbol := "lean_alloc_ctor", source := .layer ``ConstructorRuntimeLayer.Call true
    meaning := "a fresh constructor block of a tag, a number of object fields and a scalar size \
      within the bounds of `lean.h`"
    theorems := [``ConstructorRuntimeLayer.Call.allocation, ``dataRuntimeIncludes_dispatcher] },
  { symbol := "lean_ctor_set", source := .layer ``ConstructorRuntimeLayer.Call true
    meaning := "the store of an object field of a constructor block"
    theorems := [``ConstructorRuntimeLayer.Call.setter, ``dataRuntimeIncludes_dispatcher] },
  { symbol := "lean_unbox_uint32", source := .unanswered
    meaning := "the `UInt32` of a tagged scalar; the Clight1 header declares it without a body and \
      no layer of the dispatcher has a rule for it (the inline-closure header defines its body)"
    theorems := [] },
  { symbol := "lean_dec_ref_known", source := .unanswered
    meaning := "`lean_dec_ref` of an object of a known kind; the Clight1 header declares it \
      without a body and no layer of the dispatcher has a rule for it"
    theorems := [] },
  { symbol := "lean_ctor_get", source := .notInHeader
    meaning := "the object field of a constructor block (the inline-closure header defines its \
      body)"
    theorems := [] },
  { symbol := "lean_obj_tag", source := .notInHeader
    meaning := "the tag of an object or of a tagged scalar (the inline-closure header defines its \
      body)"
    theorems := [] },
  { symbol := "lean_is_exclusive", source := .notInHeader
    meaning := "whether the count of a heap object is 1 (the inline-closure header defines its \
      body)"
    theorems := [] }]

end CertiLean.Tactic.Certify.InstructionRows
