/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.ListInduction
import CertiLean.EmitC.Types
import CertiLean.Tactic.LoweringCases

/-!
# Rendered text of emitted statements

The C text the emitter writes for individual operations, stated directly as strings,
each with a theorem that the Surface C produced by `Direct` renders to exactly that
text. The module covers reference-count increments and decrements
(`emittedIncrement`, `emittedDecrement`), scalar-field updates, let assignments,
literal values and literal lets, the boxed zero object, constructor allocation and its
`lean_ctor_set` initialization for scalar and reference constructors, `reset` with its
field releases, `reuse` with and without a header update, and function references in
their ordinary, simple-ground and closed-term modes. `statement_renderAll_append` splits
rendered statement lists at appends.
-/

namespace CertiLean.EmitC.ConstructorCorrespondence

open Lean

open Lean.Compiler.LCNF

/-- The C text of an increment of `value` by `count`: `lean_inc(value);` when `count = 1`, else
`lean_inc_n(value, count);`, using the `lean_inc_ref` and `lean_inc_ref_n` variants when `check` is false. -/
def emittedIncrement
    (value : String) (count : Nat) (check : Bool) : String :=
  if count = 1 then
    Correspondence.call
      (if check then "lean_inc" else "lean_inc_ref")
      [value] ++ ";\n"
  else
    Correspondence.call
      (if check then "lean_inc_n" else "lean_inc_ref_n")
      [value, toString count] ++ ";\n"

/-- The C text of a decrement of `value`: `lean_dec_ref_known(value, n);` when `objects = some n`, else
`lean_dec(value);`, or `lean_dec_ref(value);` when `check` is false. -/
def emittedDecrement
    (value : String) (check : Bool) (objects : Option Nat) : String :=
  match objects with
  | some objectCount =>
      Correspondence.call
        "lean_dec_ref_known" [value, toString objectCount] ++ ";\n"
  | none =>
      Correspondence.call
        (if check then "lean_dec" else "lean_dec_ref")
        [value] ++ ";\n"

/-- If `fvarId` is the object local `value` and `Direct.emitIncrement` succeeds, the statement renders as
`emittedIncrement` of the rendered `value` with `count` and `check`. -/
theorem emitIncrement_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {value : Surface.Expr}
    {statement : Surface.Statement}
    (hobjectLocal : context.objectLocal fvarId = .ok value)
    (hemitted :
      Direct.emitIncrement context fvarId count check = .ok statement) :
    statement.render =
      emittedIncrement value.render count check := by
  lowering_cases hemitted [Direct.emitIncrement, hobjectLocal] with countOne countExpression
  · subst hemitted
    simp [emittedIncrement, hcountOne]
  · subst hemitted
    simp [emittedIncrement, hcountOne, Surface.IntegerSuffix.render,
      Correspondence.integerLiteral_render (context := context) hcountExpression]

/-- `Direct.emitDecrement` succeeds only when `count = 1`. -/
theorem emitDecrement_count_eq_one
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {statement : Surface.Statement}
    (hemitted :
      Direct.emitDecrement context fvarId count check objects =
        .ok statement) :
    count = 1 := by
  by_cases hcount : count = 1
  · exact hcount
  · have hcondition : count != 1 := bne_iff_ne.mpr hcount
    simp only [Direct.emitDecrement, hcondition, ite_true] at hemitted
    change
      Except.error (Direct.Error.decrementCount count) =
        Except.ok statement
      at hemitted
    cases hemitted

/-- If `fvarId` is the local `value` and `Direct.emitDecrement` succeeds, the statement renders as `emittedDecrement` of
the rendered `value` with `check` and `objects`. -/
theorem emitDecrement_render
    {context : Direct.Context}
    {fvarId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {value : Surface.Expr}
    {statement : Surface.Statement}
    (hlocal : context.local fvarId = .ok value)
    (hemitted :
      Direct.emitDecrement context fvarId count check objects =
        .ok statement) :
    statement.render =
      emittedDecrement value.render check objects := by
  have hcount := emitDecrement_count_eq_one hemitted
  subst count
  cases objects with
  | none =>
      lowering_cases hemitted [Direct.emitDecrement, hlocal]
      subst hemitted
      simp [emittedDecrement]
  | some objectCount =>
      lowering_cases hemitted [Direct.emitDecrement, hlocal] with countOne countExpression
      subst hemitted
      simp [emittedDecrement, Surface.IntegerSuffix.render,
        Correspondence.integerLiteral_render (context := context) hcountExpression]

/-- The C text `operation(object, offset, value);` of a scalar-field update. -/
def scalarUpdate
    (operation object offset value : String) : String :=
  Correspondence.call operation [object, offset, value] ++ ";\n"

/-- If `objectId` and `valueId` are the locals `object` and `value`, `type` selects the setter `operation`, and the
offset expression emits, a successful `Direct.emitScalarUpdate` renders as `scalarUpdate` of `operation`, the rendered
`object`, the pinned offset text `emittedOffsetExpression wordIndex offset` and the rendered `value`. -/
theorem emitScalarUpdate_render
    {context : Direct.Context}
    {objectId valueId : FVarId}
    {wordIndex offset : Nat}
    {type : Expr}
    {object value offsetExpression : Surface.Expr}
    {operation : String}
    {statement : Surface.Statement}
    (hobject : context.local objectId = .ok object)
    (hvalue : context.local valueId = .ok value)
    (hoperation : Direct.scalarUpdateName? type = some operation)
    (hoffset :
      Direct.offsetExpression context wordIndex offset =
        .ok offsetExpression)
    (hemitted :
      Direct.emitScalarUpdate
          context objectId wordIndex offset valueId type =
        .ok statement) :
    statement.render =
      scalarUpdate
        operation object.render
          (Correspondence.emittedOffsetExpression wordIndex offset)
          value.render := by
  lowering_cases hemitted [Direct.emitScalarUpdate, hobject, hvalue, hoperation, hoffset]
  subst hemitted
  simp [scalarUpdate, Correspondence.offsetExpression_render hoffset]

/-- The C text `name = value;` assigning `value` to the C name of the binder of `declaration`. -/
def assignment
    (declaration : LetDecl .impure) (value : String) : String :=
  Direct.binderName declaration.binderName ++ " = " ++ value ++ ";\n"

/-- A successful `Direct.assignment declaration value` renders as `assignment declaration` of the rendered `value`. -/
theorem assignment_render
    {declaration : LetDecl .impure}
    {value : Surface.Expr}
    {statement : Surface.Statement}
    (hemitted :
      Direct.assignment declaration value = .ok statement) :
    statement.render =
      assignment declaration value.render := by
  lowering_cases hemitted [Direct.assignment] with type
  subst hemitted
  simp [assignment, Surface.Statement.render, Surface.Expr.render]

/-- The C text of an LCNF literal value: the decimal value for 8-, 16- and 32-bit integers, with suffix `ULL` for
`uint64` and also a `(size_t)` cast for `usize`; a `Nat` value `n` below `UInt32.size` as `lean_unsigned_to_nat(nu)`, a
larger one below `UInt64.size` as `lean_uint64_to_nat(nULL)`, otherwise as `lean_cstr_to_nat` of
its quoted digits; a string as `lean_mk_string_unchecked` of the quoted string, its
UTF-8 byte size and its length. -/
def literalValue : LitValue → String
  | .uint8 value =>
      toString value.toNat
  | .uint16 value =>
      toString value.toNat
  | .uint32 value =>
      toString value.toNat
  | .uint64 value =>
      toString value.toNat ++ "ULL"
  | .usize value =>
      "(" ++ ("(size_t)" ++ (toString value.toNat ++ "ULL)"))
  | .nat value =>
      if value < UInt32.size then
        Correspondence.call
          "lean_unsigned_to_nat" [toString value ++ "u"]
      else if value < UInt64.size then
        Correspondence.call
          "lean_uint64_to_nat" [toString value ++ "ULL"]
      else
        Correspondence.call
          "lean_cstr_to_nat" [Surface.quoteString (toString value)]
  | .str value =>
      Correspondence.call
        "lean_mk_string_unchecked"
        [Surface.quoteString value, toString value.utf8ByteSize,
          toString value.length]

/-- A literal value emitted by `Direct.emitLiteralValue` renders as `literalValue literal`. -/
theorem emitLiteralValue_render
    {context : Direct.Context}
    {literal : LitValue}
    {value : Surface.Expr}
    (hemitted :
      Direct.emitLiteralValue context literal = .ok value) :
    value.render = literalValue literal := by
  cases literal with
  | uint8 literal =>
      have hliteral :=
        Correspondence.integerLiteral_render hemitted
      simpa [literalValue, Surface.IntegerSuffix.render] using
        hliteral
  | uint16 literal =>
      have hliteral :=
        Correspondence.integerLiteral_render hemitted
      simpa [literalValue, Surface.IntegerSuffix.render] using
        hliteral
  | uint32 literal =>
      have hliteral :=
        Correspondence.integerLiteral_render hemitted
      simpa [literalValue, Surface.IntegerSuffix.render] using
        hliteral
  | uint64 literal =>
      have hliteral :=
        Correspondence.integerLiteral_render hemitted
      simpa [literalValue, Surface.IntegerSuffix.render] using
        hliteral
  | usize literal =>
      lowering_cases hemitted [Direct.emitLiteralValue] with integer
      subst hemitted
      simp [literalValue, Surface.Expr.render, Surface.CType.render, Surface.IntegerSuffix.render,
        Correspondence.integerLiteral_render hinteger, String.append_assoc]
  | nat literal =>
      by_cases hsmall : literal < UInt32.size
      · cases hliteral :
            Direct.integerLiteral context literal .unsigned with
        | error error =>
            simp only [Direct.emitLiteralValue, hsmall, ite_eq_left,
              hliteral] at hemitted
            change Except.error error = Except.ok value at hemitted
            cases hemitted
        | ok integer =>
            simp only [Direct.emitLiteralValue, hsmall, ite_eq_left,
              hliteral] at hemitted
            injection hemitted with hequal
            rw [← hequal]
            have hinteger :=
              Correspondence.integerLiteral_render hliteral
            simp [literalValue, hsmall,
              Surface.IntegerSuffix.render, hinteger]
      · by_cases hword : literal < UInt64.size
        · cases hliteral : Direct.integerLiteral context literal .unsignedLongLong with
          | error error =>
              simp [Direct.emitLiteralValue, hsmall, hword, hliteral, bind, Except.bind] at hemitted
          | ok integer =>
              simp [Direct.emitLiteralValue, hsmall, hword, hliteral, bind, Except.bind,
                pure, Except.pure] at hemitted
              subst value
              simp [literalValue, hsmall, hword, Correspondence.integerLiteral_render hliteral,
                Surface.IntegerSuffix.render]
        · simp only [Direct.emitLiteralValue, hsmall, hword, ite_false] at hemitted
          injection hemitted with hequal
          rw [← hequal]
          simp [literalValue, hsmall, hword, Surface.Expr.render]
  | str literal =>
      lowering_cases hemitted [Direct.emitLiteralValue] with bytes length
      subst hemitted
      simp [literalValue, Surface.Expr.render, Surface.IntegerSuffix.render,
        Correspondence.integerLiteral_render hbytes, Correspondence.integerLiteral_render hlength]

/-- The statements of a successful `Direct.emitLiteral` render as the `assignment` of `literalValue literal` to
`declaration`. -/
theorem emitLiteral_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {literal : LitValue}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitLiteral context declaration literal =
        .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (literalValue literal) := by
  lowering_cases hemitted [Direct.emitLiteral] with type value
  subst hemitted
  simp [Surface.Statement.renderAll, Surface.Statement.render, Surface.Expr.render, assignment,
    emitLiteralValue_render hvalue]

/-- If `declaration` binds the literal `literal`, the statements of a successful `Direct.emitLet` render as the
`assignment` of `literalValue literal` to `declaration`. -/
theorem emitLet_literal_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {literal : LitValue}
    {statements : List Surface.Statement}
    (hvalue : declaration.value = .lit literal)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (literalValue literal) := by
  lowering_cases hemitted [Direct.emitLet, hvalue] with type
  exact emitLiteral_render hemitted

/-- `Surface.Statement.renderAll` of an append is the concatenation of the rendered parts. -/
theorem statement_renderAll_append
    (left right : List Surface.Statement) :
    Surface.Statement.renderAll (left ++ right) =
      Surface.Statement.renderAll left ++
        Surface.Statement.renderAll right := by
  induction left with
  | nil =>
      simp [Surface.Statement.renderAll]
  | cons statement statements inductionHypothesis =>
      simp [Surface.Statement.renderAll, inductionHypothesis,
        String.append_assoc]

/-- The C text `lean_box(0)` of the boxed zero object. -/
def zeroObject : String :=
  Correspondence.call "lean_box" [toString 0]

/-- The expression of a successful `Direct.zeroObject` renders as `zeroObject`. -/
theorem zeroObject_render
    {context : Direct.Context}
    {value : Surface.Expr}
    (hemitted : Direct.zeroObject context = .ok value) :
    value.render = zeroObject := by
  lowering_cases hemitted [Direct.zeroObject] with literal
  subst hemitted
  simp [zeroObject, Direct.boxCall, Correspondence.runtimeCallWithPrototype_render, Surface.IntegerSuffix.render,
    Correspondence.integerLiteral_render hliteral]

/-- The C text `lean_alloc_ctor(cidx, size, scalarSize)` allocating the constructor `info`, where the scalar size is
`Correspondence.scalarSizeExpression info.usize info.ssize`. -/
def ctorAllocation (info : CtorInfo) : String :=
  Correspondence.call "lean_alloc_ctor"
    [toString info.cidx, toString info.size,
      Correspondence.scalarSizeExpression
        info.usize info.ssize]

/-- The expression of a successful `Direct.ctorAllocation context info` renders as `ctorAllocation info`. -/
theorem ctorAllocation_render
    {context : Direct.Context}
    {info : CtorInfo}
    {allocation : Surface.Expr}
    (hemitted :
      Direct.ctorAllocation context info = .ok allocation) :
    allocation.render = ctorAllocation info := by
  lowering_cases hemitted [Direct.ctorAllocation] with tag size scalar
  subst hemitted
  simp [ctorAllocation, Surface.IntegerSuffix.render, Correspondence.integerLiteral_render htag,
    Correspondence.integerLiteral_render hsize, Correspondence.scalarSizeExpression_render hscalar]

/-- The C text of one `lean_ctor_set(target, index, argument);` statement per entry `(argument, index)`, in list
order. -/
def ctorSetEntries (target : String) :
    List (Surface.Expr × Nat) → String
  | [] =>
      ""
  | (argument, index) :: entries =>
      Correspondence.call "lean_ctor_set"
        [target, toString index, argument.render] ++ ";\n" ++
        ctorSetEntries target entries

/-- The C text of the `lean_ctor_set` statements that store each element of `arguments` into `target` at its position in
the list. -/
def ctorSetStatements
    (target : String) (arguments : List Surface.Expr) : String :=
  ctorSetEntries target arguments.zipIdx

/-- Emit the Surface-C statement `lean_ctor_set(target, index, argument)` for an entry `(argument, index)`, with `index`
emitted by `Direct.natLiteral`. -/
def emitCtorSetEntry
    (context : Direct.Context) (target : Surface.Expr)
    (entry : Surface.Expr × Nat) :
    Except Direct.Error Surface.Statement := do
  return Surface.Statement.expression
    (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
      Direct.objectSetParameterTypes
      [target, ← Direct.natLiteral context entry.2, entry.1])

/-- Rendering what a `mapM` emitter returns: if `text` of a list with head `a` is `render` of the emitted values whenever
`text` of its tail is, then `text` of every list on which the emitter succeeds is `render` of its emitted values. -/
theorem mapM_text_some {α β γ ε : Type} {emit : α → Except ε β} {text : List α → Option γ}
    {render : List β → γ}
    (nil : text [] = some (render []))
    (cons : ∀ a b rest bs, emit a = .ok b → text rest = some (render bs) →
      text (a :: rest) = some (render (b :: bs))) :
    ∀ {xs : List α} {ys : List β}, xs.mapM emit = .ok ys → text xs = some (render ys) :=
  Readiness.mapM_ok_induction (motive := fun xs ys => text xs = some (render ys)) nil cons

/-- Rendering the statements a `mapM` emitter returns: if `text` takes one `piece` per element and each emitted
statement renders as its element's piece, the rendered statements are `text` of the list. -/
theorem mapM_renderAll_some {α : Type} {emit : α → Except Direct.Error Surface.Statement}
    {piece : α → Option String} {text : List α → Option String}
    (nil : text [] = some "")
    (cons : ∀ a rest r p, text rest = some r → piece a = some p → text (a :: rest) = some (p ++ r))
    (emitted : ∀ a statement, emit a = .ok statement → piece a = some statement.render)
    {xs : List α} {statements : List Surface.Statement} (hemitted : xs.mapM emit = .ok statements) :
    text xs = some (Surface.Statement.renderAll statements) :=
  mapM_text_some (render := Surface.Statement.renderAll) (by rw [nil, Surface.Statement.renderAll])
    (fun a statement rest _ ha hrest => by
      rw [cons a rest _ _ hrest (emitted a statement ha), Surface.Statement.renderAll])
    hemitted

/-- The statements of a successful `mapM` over entries `(argument, index)` of an emitter that calls the runtime function
`function` on `target`, the literal `index` and `argument` render as `text` of the entries, for every `text` that is one
`function(target, index, argument);` line per entry. -/
theorem setEntries_render
    {context : Direct.Context}
    {target : Surface.Expr}
    {function : String}
    {emit : Surface.Expr × Nat → Except Direct.Error Surface.Statement}
    {text : List (Surface.Expr × Nat) → String}
    (emit_eq : ∀ entry, emit entry = (do
      return Surface.Statement.expression
        (Direct.runtimeCallWithPrototype function .void Direct.objectSetParameterTypes
          [target, ← Direct.natLiteral context entry.2, entry.1])))
    (nil : text [] = "")
    (cons : ∀ argument index entries, text ((argument, index) :: entries) =
      Correspondence.call function [target.render, toString index, argument.render] ++ ";\n" ++
        text entries)
    {entries : List (Surface.Expr × Nat)}
    {statements : List Surface.Statement}
    (hemitted : entries.mapM emit = .ok statements) :
    Surface.Statement.renderAll statements = text entries :=
  (Option.some.inj (mapM_renderAll_some (text := fun entries => some (text entries))
    (piece := fun entry =>
      some (Correspondence.call function [target.render, toString entry.2, entry.1.render] ++ ";\n"))
    (by rw [nil])
    (fun ⟨argument, index⟩ rest _ _ hrest hpiece => by
      injection hrest with hrest
      injection hpiece with hpiece
      subst hrest hpiece
      rw [cons])
    (fun entry statement h => by
      rw [emit_eq] at h
      lowering_cases h with literal
      subst h
      simp [Surface.IntegerSuffix.render, Correspondence.integerLiteral_render hliteral])
    hemitted)).symm

/-- If `emitCtorSetEntry` succeeds on every entry, the resulting statements render as `ctorSetEntries` of the rendered
`target` and `entries`. -/
theorem ctorSetEntries_render
    {context : Direct.Context}
    {target : Surface.Expr}
    {entries : List (Surface.Expr × Nat)}
    {statements : List Surface.Statement}
    (hemitted :
      entries.mapM (emitCtorSetEntry context target) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      ctorSetEntries target.render entries :=
  setEntries_render (fun _ => rfl) rfl (fun _ _ _ => rfl) hemitted

/-- The statements of a successful `Direct.ctorSetStatements` render as `ctorSetStatements` of the rendered `target` and
`arguments`. -/
theorem ctorSetStatements_render
    {context : Direct.Context}
    {target : Surface.Expr}
    {arguments : List Surface.Expr}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.ctorSetStatements context target arguments =
        .ok statements) :
    Surface.Statement.renderAll statements =
      ctorSetStatements target.render arguments := by
  change
    arguments.zipIdx.mapM (emitCtorSetEntry context target) =
      .ok statements
    at hemitted
  exact ctorSetEntries_render hemitted

/-- If `declaration` binds a constructor `info` whose `size`, `usize` and `ssize` are all zero, and its type, arguments,
tag literal and boxed assignment emit, the statements of a successful `Direct.emitLet` render as the `assignment` of
`lean_box(cidx)` to `declaration`. -/
theorem emitLet_ctor_scalar_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {targetType : Surface.CType}
    {surfaceArguments : List Surface.Expr}
    {tag : Surface.Expr}
    {statement : Surface.Statement}
    {statements : List Surface.Statement}
    (hvalue : declaration.value = .ctor info arguments)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hscalar :
      info.size = 0 && info.usize = 0 && info.ssize = 0)
    (htag : Direct.natLiteral context info.cidx = .ok tag)
    (hassignment :
      Direct.assignment declaration
          (Direct.boxCall tag) =
        .ok statement)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
        (Correspondence.call
          "lean_box" [toString info.cidx]) := by
  simp only [Direct.emitLet, htype, hvalue, harguments, hscalar,
    ite_true, htag, hassignment, Bind.bind, Pure.pure,
    Except.bind, Except.pure] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hassignmentRender := assignment_render hassignment
  have htagRender :=
    Correspondence.integerLiteral_render htag
  simp [Surface.Statement.renderAll, hassignmentRender,
    Direct.boxCall,
    Correspondence.runtimeCallWithPrototype_render,
    Surface.IntegerSuffix.render, htagRender]

/-- If `declaration` binds a constructor `info` whose `size`, `usize` and `ssize` are not all zero, and its type,
arguments, allocation, assignment and setters emit, the statements of a successful `Direct.emitLet` render as the
`assignment` of `ctorAllocation info` to `declaration` followed by `ctorSetStatements` of the arguments into its
binder. -/
theorem emitLet_ctor_reference_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    {targetType : Surface.CType}
    {surfaceArguments : List Surface.Expr}
    {allocation : Surface.Expr}
    {allocationStatement : Surface.Statement}
    {setters statements : List Surface.Statement}
    (hvalue : declaration.value = .ctor info arguments)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hscalar :
      ¬ (info.size = 0 && info.usize = 0 && info.ssize = 0))
    (hallocation :
      Direct.ctorAllocation context info = .ok allocation)
    (hassignment :
      Direct.assignment declaration allocation =
        .ok allocationStatement)
    (hsetters :
      Direct.ctorSetStatements context
          (.local (Direct.binderName declaration.binderName)
            targetType)
          surfaceArguments =
        .ok setters)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      assignment declaration
          (ctorAllocation info) ++
        ctorSetStatements
          (Direct.binderName declaration.binderName)
          surfaceArguments := by
  simp only [Direct.emitLet, htype, hvalue, harguments, hscalar,
    Bool.false_eq_true, ite_false, hallocation, hassignment,
    hsetters, Bind.bind, Pure.pure, Except.bind, Except.pure]
    at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hassignmentRender := assignment_render hassignment
  have hallocationRender := ctorAllocation_render hallocation
  have hsettersRender := ctorSetStatements_render hsetters
  simp [Surface.Statement.renderAll, hassignmentRender,
    hallocationRender, hsettersRender, Surface.Expr.render]

/-- The C text of one `lean_ctor_release(object, index);` statement per index of the list, in list order. -/
def resetReleaseEntries
    (object : String) : List Nat → String
  | [] =>
      ""
  | index :: indices =>
      Correspondence.call "lean_ctor_release"
        [object, toString index] ++ ";\n" ++
        resetReleaseEntries object indices

/-- If `emitResetRelease` succeeds on every index, the resulting statements render as `resetReleaseEntries` of the
rendered `object` and `indices`. -/
theorem resetReleaseEntries_render
    {context : Direct.Context}
    {object : Surface.Expr}
    {indices : List Nat}
    {statements : List Surface.Statement}
    (hemitted :
      indices.mapM (emitResetRelease context object) =
        .ok statements) :
    Surface.Statement.renderAll statements =
      resetReleaseEntries object.render indices :=
  (Option.some.inj (mapM_renderAll_some (text := fun indices => some (resetReleaseEntries object.render indices))
    (piece := fun index =>
      some (Correspondence.call "lean_ctor_release" [object.render, toString index] ++ ";\n"))
    (by rw [resetReleaseEntries])
    (fun index rest _ _ hrest hpiece => by
      injection hrest with hrest
      injection hpiece with hpiece
      subst hrest hpiece
      rw [resetReleaseEntries])
    (fun index statement h => by
      cases hliteral : Direct.natLiteral context index with
      | error error =>
          simp only [emitResetRelease, hliteral, Bind.bind, Except.bind] at h
          cases h
      | ok literal =>
          simp only [emitResetRelease, hliteral, Bind.bind, Pure.pure, Except.bind, Except.pure] at h
          injection h with h
          subst h
          simp [Surface.IntegerSuffix.render, Correspondence.integerLiteral_render hliteral])
    hemitted)).symm

/-- The C text of a `reset`: if `lean_is_exclusive(object)`, release fields `0` to `objectFields - 1` and assign
`object` to `declaration`; otherwise `lean_dec_ref(object);` and assign `zeroObject` to `declaration`. -/
def emittedReset
    (declaration : LetDecl .impure)
    (object : String) (objectFields : Nat) : String :=
  "if(" ++
    Correspondence.call
      "lean_is_exclusive" [object] ++ ")" ++ "{\n" ++
    resetReleaseEntries object
      (List.range objectFields) ++
    assignment declaration object ++
    "}\n" ++ "else" ++ "{\n" ++
    Correspondence.call "lean_dec_ref" [object] ++
      ";\n" ++
    assignment declaration zeroObject ++
    "}\n"

/-- If `declaration` binds `reset objectFields fvarId` with `fvarId` the local `object`, and the releases, both
assignments and the zero object emit, the statements of a successful `Direct.emitLet` render as `emittedReset` of the
rendered `object`. -/
theorem emitLet_reset_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {objectFields : Nat}
    {fvarId : FVarId}
    {targetType : Surface.CType}
    {object zero : Surface.Expr}
    {releases : List Surface.Statement}
    {exclusiveAssignment sharedAssignment : Surface.Statement}
    {statements : List Surface.Statement}
    (hvalue :
      declaration.value = .reset objectFields fvarId)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hobject : context.local fvarId = .ok object)
    (hreleases :
      (List.range objectFields).mapM
          (emitResetRelease context object) =
        .ok releases)
    (hexclusiveAssignment :
      Direct.assignment declaration object =
        .ok exclusiveAssignment)
    (hzero : Direct.zeroObject context = .ok zero)
    (hsharedAssignment :
      Direct.assignment declaration zero =
        .ok sharedAssignment)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      emittedReset declaration object.render objectFields := by
  simp only [Direct.emitLet, htype, hvalue, hobject] at hemitted
  change
    (do
      let releases ←
        (List.range objectFields).mapM
          (emitResetRelease context object)
      let exclusive :=
        Surface.Statement.block
          (releases ++
            [← Direct.assignment declaration object])
      let shared :=
        Surface.Statement.block
          [.expression
              (Direct.runtimeCallWithPrototype
                "lean_dec_ref" .void
                Direct.objectParameterTypes [object]),
            ← Direct.assignment declaration
              (← Direct.zeroObject context)]
      return [Surface.Statement.ifThenElse .compact
        (Direct.runtimeCallWithPrototype
          "lean_is_exclusive" .bool
          Direct.objectParameterTypes [object])
        exclusive shared]) =
      .ok statements
    at hemitted
  simp only [hreleases, hexclusiveAssignment, hzero,
    hsharedAssignment, Bind.bind, Pure.pure, Except.bind,
    Except.pure] at hemitted
  injection hemitted with hequal
  rw [← hequal]
  have hreleasesRender :=
    resetReleaseEntries_render hreleases
  have hexclusiveRender :=
    assignment_render hexclusiveAssignment
  have hsharedRender :=
    assignment_render hsharedAssignment
  have hzeroRender := zeroObject_render hzero
  simp [emittedReset, Surface.Statement.renderAll,
    Surface.Statement.render, statement_renderAll_append,
    hreleasesRender, hexclusiveRender, hsharedRender,
    hzeroRender,
    String.append_assoc]
  rfl

/-- The C text of a `reuse`: if `lean_is_scalar(object)`, assign `ctorAllocation info` to `declaration`, otherwise
assign `object` and, when `updateHeader`, set the tag `info.cidx` with `lean_ctor_set_tag`; then the `ctorSetStatements`
of `surfaceArguments` into the binder. -/
def emittedReuse
    (declaration : LetDecl .impure) (object : String)
    (info : CtorInfo) (updateHeader : Bool)
    (surfaceArguments : List Surface.Expr) : String :=
  "if(" ++
    Correspondence.call "lean_is_scalar" [object] ++
    ")" ++
    ("{\n" ++
      assignment declaration
        (ctorAllocation info) ++
      "}\n") ++
    "else" ++
    ("{\n" ++
      assignment declaration object ++
      (if updateHeader then
        Correspondence.call "lean_ctor_set_tag"
          [Direct.binderName declaration.binderName,
            toString info.cidx] ++ ";\n"
      else
        "") ++
      "}\n") ++
    ctorSetStatements
      (Direct.binderName declaration.binderName)
      surfaceArguments

/-- `emitLet` of a constructor reuse renders as `emittedReuse`: the fresh allocation when the
object is a scalar, the reused object otherwise, with the tag update when `updateHeader` (whose
tag literal `htag` emits). -/
theorem emitLet_reuse_render
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {fvarId : FVarId}
    {info : CtorInfo}
    {updateHeader : Bool}
    {arguments : Array (Arg .impure)}
    {targetType : Surface.CType}
    {object allocation : Surface.Expr}
    {surfaceArguments : List Surface.Expr}
    {freshAssignment reusedAssignment : Surface.Statement}
    {setters statements : List Surface.Statement}
    (hvalue :
      declaration.value =
        .reuse fvarId info updateHeader arguments)
    (htype :
      Direct.ofImpureType declaration.type = .ok targetType)
    (hobject : context.local fvarId = .ok object)
    (harguments :
      Direct.emitArgs context arguments = .ok surfaceArguments)
    (hallocation :
      Direct.ctorAllocation context info = .ok allocation)
    (hfreshAssignment :
      Direct.assignment declaration allocation =
        .ok freshAssignment)
    (htag :
      updateHeader = true →
        ∃ tag, Direct.natLiteral context info.cidx = .ok tag)
    (hreusedAssignment :
      Direct.assignment declaration object =
        .ok reusedAssignment)
    (hsetters :
      Direct.ctorSetStatements context
          (.local (Direct.binderName declaration.binderName)
            targetType)
          surfaceArguments =
        .ok setters)
    (hemitted :
      Direct.emitLet context declaration = .ok statements) :
    Surface.Statement.renderAll statements =
      emittedReuse declaration object.render info updateHeader
        surfaceArguments := by
  have hallocationRender := ctorAllocation_render hallocation
  have hfreshRender := assignment_render hfreshAssignment
  have hreusedRender := assignment_render hreusedAssignment
  have hsettersRender := ctorSetStatements_render hsetters
  cases updateHeader with
  | false =>
      simp only [Direct.emitLet, htype, hvalue, hobject, harguments,
        hallocation, hfreshAssignment, hreusedAssignment, hsetters,
        Bool.false_eq_true, ite_false, Bind.bind, Pure.pure,
        Except.bind, Except.pure] at hemitted
      injection hemitted with hequal
      rw [← hequal]
      simp [emittedReuse, Surface.Statement.renderAll,
        Surface.Statement.render, Surface.Expr.render,
        hallocationRender, hfreshRender,
        hreusedRender, hsettersRender,
        String.append_assoc]
  | true =>
      obtain ⟨tag, htag⟩ := htag rfl
      simp only [Direct.emitLet, htype, hvalue, hobject, harguments,
        hallocation, hfreshAssignment, htag, hreusedAssignment,
        hsetters, ite_true, Bind.bind, Pure.pure, Except.bind,
        Except.pure] at hemitted
      injection hemitted with hequal
      rw [← hequal]
      have htagRender :=
        Correspondence.integerLiteral_render htag
      simp [emittedReuse, Surface.Statement.renderAll,
        Surface.Statement.render, Surface.Expr.render,
        hallocationRender, hfreshRender,
        hreusedRender, htagRender, hsettersRender,
        Surface.IntegerSuffix.render, String.append_assoc]

/-- The C text of a reference to the function `info` by its `referenceMode`: its C name for `ordinary`, the name cast to
`lean_object*` for `simpleGround`, and for `closedTerm` the read call `Direct.closedTermReadName resultType` (`none` if
that is `none`) on `&name`, `&name_once` and `info.initName`. -/
def functionReference
    (info : Direct.FunctionInfo) (resultType : Expr) :
    Option String :=
  match info.referenceMode with
  | .ordinary =>
      some info.cName
  | .simpleGround =>
      some <|
        "(" ++
          ("(lean_object*)" ++ ("(" ++ info.cName ++ ")")) ++
          ")"
  | .closedTerm => do
      let operation ← Direct.closedTermReadName resultType
      some <| Correspondence.call operation
        ["&" ++ info.cName, "&" ++ info.cName ++ "_once",
          info.initName]

/-- The expression of a successful `Direct.functionGlobal info` renders as `info.cName`. -/
theorem functionGlobal_render
    {info : Direct.FunctionInfo}
    {function : Surface.Expr}
    (hemitted : Direct.functionGlobal info = .ok function) :
    function.render = info.cName := by
  lowering_cases hemitted [Direct.functionGlobal] with resultType argumentTypes
  subst hemitted
  simp [Surface.Expr.render]

/-- If `Direct.leanFunctionReference info resultType` succeeds, `functionReference info resultType` is `some` of the
rendered reference. -/
theorem leanFunctionReference_render
    {info : Direct.FunctionInfo}
    {resultType : Expr}
    {reference : Surface.Expr}
    (hemitted :
      Direct.leanFunctionReference info resultType =
        .ok reference) :
    functionReference info resultType =
      some reference.render := by
  cases hmode : info.referenceMode with
  | ordinary =>
      lowering_cases hemitted [Direct.leanFunctionReference, hmode] with surfaceResult empty
      · subst hemitted
        simp [functionReference, hmode, Surface.Expr.render]
      · simp [functionReference, hmode, functionGlobal_render hemitted]
  | simpleGround =>
      lowering_cases hemitted [Direct.leanFunctionReference, hmode] with surfaceResult
      subst hemitted
      simp [functionReference, hmode, Surface.Expr.render, Surface.CType.render, Surface.CType.leanObjectPointer,
        String.append_assoc]
  | closedTerm =>
      lowering_cases hemitted [Direct.leanFunctionReference, hmode] with surfaceResult operation
      subst hemitted
      simp [functionReference, hmode, hoperation, Correspondence.runtimeCallWithPrototype_render, Surface.Expr.render,
        String.append_assoc]

end CertiLean.EmitC.ConstructorCorrespondence
