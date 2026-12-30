/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.FieldInversions
public import CertiLean.Impure.CaseSelections
public import CertiLean.Impure.Direct.SupportedType
public import CertiLean.Impure.Semantics

/-!
# Readiness of impure LCNF code

The static invariants that impure LCNF must satisfy before C emission.
`RuntimeLimits` records the limits hard-coded in `lean.h`, with `RuntimeLimits.lean64` for
64-bit releases. `GlobalInfo` holds the function arities and constructor tags read from the
environment (`GlobalInfo.ofConstructorTags` takes a tag table; `GlobalInfo.empty` has none),
and `Scope` tracks lexical variables and join points with their arities. On top of these
come per-construct conditions: argument scoping, constructor limits, stored and boxing
scalar types, literal types (`LiteralTypeReady`), let values (`LetReady`) and the tag
conditions of a `cases` (`CasesReady`). Impure LCNF names a `cases` by the impure
representation of its type (`UInt8` for `Bool` and for a three-constructor enumeration
alike), so `CasesReady` takes the tags of the inspected type from the constructors its
alternatives name (`caseTags`): a body may case on several types with the same
representation.

The mutual inductives `CodeReady` and `AltReady` are defined over Lean's actual `Code
.impure`. `DeclReady` combines the signature, parameter freshness and body readiness of
a whole declaration. The remaining theorems invert these predicates: consequences of
`LetReady` for partial applications and boxing, the readiness of the value of a `let`
(`CodeReady.letDecl_value`, `CodeReady.letDecl_literalType`) and of the continuation of a
`uset`, `sset`, `inc` and `dec`, `CodeReady.of_selectAlt?_some` and `cases_selected`, which pass
the readiness of a case expression on to the alternative chosen by `selectAlt?`, and
`CasesReady.selectAlt?_ctorAlt`: in a ready `cases` the tag of an explicit alternative selects it.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

/-- C runtime limits that are hard-coded in `lean.h`. -/
structure RuntimeLimits where
  wordBytes : Nat
  maxCtorTag : Nat := 243
  maxCtorFields : Nat := 256
  maxCtorScalarBytes : Nat := 1024
  /--
  Closure applications pass their argument count through `uint32_t`. The
  generated local-array initializer is lowered with signed 32-bit element
  indices, so a length of at most `2^31` keeps every index exact as well.
  -/
  maxClosureArguments : Nat := 2 ^ 31
  maxClosureArguments_le : maxClosureArguments ≤ 2 ^ 31 := by omega

/-- The limits of the 64-bit runtime used by official Lean releases. -/
def RuntimeLimits.lean64 : RuntimeLimits where
  wordBytes := 8

/--
Information from the compilation environment that `EmitC` reads through
environment extensions.
-/
structure GlobalInfo where
  /-- The number of parameters of each function. -/
  functionArity : Name → Option Nat
  /--
  For the name of a constructor, the tags (`cidx`) of the constructors of its
  inductive type, as the environment records them.
  -/
  constructorTags : Name → List Nat
  /-- Restrict default-free switches to the tags selected by their own alternatives.
  Ordinary readiness uses the complete table. The sparse check separately validates the
  complete table and proves selection for every execution of the source switch. -/
  perSwitch : Bool := false

/--
The global information of a module that calls no function and builds no
constructor: no function has an arity and no name has constructor tags.
-/
def GlobalInfo.empty : GlobalInfo where
  functionArity _ := none
  constructorTags _ := []

/--
The global information of a module that calls no function, with the constructor tags `tags`:
no function has an arity and a constructor name `name` has the tags `tags name`.
-/
def GlobalInfo.ofConstructorTags (tags : Name → List Nat) : GlobalInfo where
  functionArity _ := none
  constructorTags := tags

/-- Lexical variable and join-point scope for impure LCNF. -/
structure Scope where
  variables : FVarId → Prop
  joins : FVarId → Nat → Prop
  used : FVarId → Prop

/-- The empty scope: no variables, no join points and no used identifiers. -/
def Scope.empty : Scope where
  variables := fun _ => False
  joins := fun _ _ => False
  used := fun _ => False

/-- `scope` with the variable `fvarId` added and recorded as used; the join points are unchanged. -/
def Scope.addVariable (scope : Scope) (fvarId : FVarId) : Scope where
  variables := fun candidate => candidate = fvarId ∨ scope.variables candidate
  joins := scope.joins
  used := fun candidate => candidate = fvarId ∨ scope.used candidate

/-- `scope` with the join point `fvarId` of `arity` parameters added and `fvarId` recorded as used;
the variables are unchanged. -/
def Scope.addJoin (scope : Scope) (fvarId : FVarId) (arity : Nat) : Scope where
  variables := scope.variables
  joins := fun candidate candidateArity =>
    (candidate = fvarId ∧ candidateArity = arity) ∨
      scope.joins candidate candidateArity
  used := fun candidate => candidate = fvarId ∨ scope.used candidate

/-- `scope` with the parameter `param` added as a variable (`Scope.addVariable` of its
identifier). -/
def Scope.addParam (scope : Scope) (param : Param .impure) : Scope :=
  scope.addVariable param.fvarId

/-- `scope` with the parameters added as variables, from left to right. -/
def Scope.addParams (scope : Scope) : List (Param .impure) → Scope
  | [] => scope
  | param :: params => (scope.addParam param).addParams params

/-- `fvarId` is fresh for `scope`: the scope does not record it as used. -/
def Scope.Fresh (scope : Scope) (fvarId : FVarId) : Prop :=
  ¬scope.used fvarId

/--
Fresh identifiers have a different name from every identifier already
recorded by the lexical scope.
-/
theorem Scope.Fresh.name_ne
    {scope : Scope} {freshId candidateId : FVarId}
    (hfresh : scope.Fresh freshId)
    (hcandidate : scope.used candidateId) :
    candidateId.name ≠ freshId.name := by
  intro hname
  apply hfresh
  cases candidateId
  cases freshId
  simp_all

/--
Every join identifier admitted by a lexical scope is also recorded in its
used-name predicate.

This is the scope-accounting invariant needed to distinguish a newly inserted
join from every older declaration that could otherwise be shadowed.
-/
def Scope.JoinNamesUsed (scope : Scope) : Prop :=
  ∀ fvarId arity, scope.joins fvarId arity → scope.used fvarId

namespace Scope.JoinNamesUsed

/-- The empty lexical scope has no join identifiers. -/
theorem empty :
    Scope.JoinNamesUsed Scope.empty := by
  intro fvarId arity hjoin
  exact hjoin.elim

/-- Adding a local variable preserves join-name accounting. -/
theorem addVariable
    {scope : Scope}
    (hscope : Scope.JoinNamesUsed scope)
    (fvarId : FVarId) :
    Scope.JoinNamesUsed (scope.addVariable fvarId) := by
  intro candidateId arity hjoin
  exact Or.inr (hscope candidateId arity hjoin)

/-- Adding one parameter preserves join-name accounting. -/
theorem addParam
    {scope : Scope}
    (hscope : Scope.JoinNamesUsed scope)
    (param : Param .impure) :
    Scope.JoinNamesUsed (scope.addParam param) :=
  Scope.JoinNamesUsed.addVariable hscope param.fvarId

/-- Adding a parameter list preserves join-name accounting. -/
theorem addParams
    {scope : Scope}
    (hscope : Scope.JoinNamesUsed scope)
    (params : List (Param .impure)) :
    Scope.JoinNamesUsed (scope.addParams params) := by
  induction params generalizing scope with
  | nil =>
      exact hscope
  | cons param params ih =>
      exact ih (Scope.JoinNamesUsed.addParam hscope param)

/-- Adding a join records its identifier and preserves every older entry. -/
theorem addJoin
    {scope : Scope}
    (hscope : Scope.JoinNamesUsed scope)
    (fvarId : FVarId)
    (arity : Nat) :
    Scope.JoinNamesUsed (scope.addJoin fvarId arity) := by
  intro candidateId candidateArity hjoin
  change
    (candidateId = fvarId ∧ candidateArity = arity) ∨
      scope.joins candidateId candidateArity
    at hjoin
  change candidateId = fvarId ∨ scope.used candidateId
  exact hjoin.elim
    (fun hnew => Or.inl hnew.1)
    (fun hold =>
      Or.inr (hscope candidateId candidateArity hold))

end Scope.JoinNamesUsed

/-- `predicate` holds of each element of the list, as a conjunction over the list that ends in
`True`. -/
def Every (predicate : α → Prop) : List α → Prop
  | [] => True
  | value :: values => predicate value ∧ Every predicate values

/-- `Every predicate values` is decidable when `predicate` is: each element is checked in order. -/
def Every.decidable (predicate : α → Prop) [DecidablePred predicate] :
    (values : List α) → Decidable (Every predicate values)
  | [] => isTrue trivial
  | value :: values =>
      match (inferInstance : Decidable (predicate value)), Every.decidable predicate values with
      | isTrue hvalue, isTrue hvalues => isTrue ⟨hvalue, hvalues⟩
      | isFalse hvalue, _ => isFalse fun h => hvalue h.1
      | _, isFalse hvalues => isFalse fun h => hvalues h.2

/-- Every member of a list satisfies a predicate that holds for `Every` element. -/
theorem Every.of_mem {predicate : α → Prop} {value : α} :
    ∀ {values : List α}, Every predicate values → value ∈ values →
      predicate value
  | _ :: _, ⟨head, _⟩, .head _ => head
  | _ :: _, ⟨_, tail⟩, .tail _ member => Every.of_mem tail member

/-- `Every.of_mem` at a member whose value is the body `code`: a readiness of declaration values
that holds of the value of every member holds of `.code code` at that member. -/
theorem Every.code_of_mem {valueReady : Decl .impure → DeclValue .impure → Prop}
    {declarations : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    (ready : Every (fun declaration => valueReady declaration declaration.value) declarations)
    (member : declaration ∈ declarations) (value : declaration.value = .code code) :
    valueReady declaration (.code code) :=
  value ▸ Every.of_mem (predicate := fun declaration => valueReady declaration declaration.value)
    ready member

/-- The parameters have pairwise different identifiers, and each identifier is fresh for `scope`. -/
def ParamsFresh (scope : Scope) (params : List (Param .impure)) : Prop :=
  List.Pairwise (fun left right => left.fvarId ≠ right.fvarId) params ∧
    Every (fun param => scope.Fresh param.fvarId) params

/-- No parameter in `params` has the identifier `fvarId`. -/
def ParamsDistinctFrom (fvarId : FVarId)
    (params : List (Param .impure)) : Prop :=
  Every (fun param => param.fvarId ≠ fvarId) params

/-- An argument is ready in `scope` if it is erased or a variable of `scope`. -/
def ArgReady (scope : Scope) : Arg .impure → Prop
  | .erased => True
  | .fvar fvarId => scope.variables fvarId

/-- Every argument of `args` is ready in `scope` (`ArgReady`). -/
def ArgsReady (scope : Scope) (args : Array (Arg .impure)) : Prop :=
  Every (ArgReady scope) args.toList

/-- The constructor fits the runtime limits: its tag is at most `maxCtorTag`, it has fewer than
`maxCtorFields` object fields, and its `usize` fields (of `wordBytes` bytes each) and scalar bytes
take fewer than `maxCtorScalarBytes` bytes together. -/
def CtorReady (limits : RuntimeLimits) (info : CtorInfo) : Prop :=
  info.cidx ≤ limits.maxCtorTag ∧
    info.size < limits.maxCtorFields ∧
    limits.wordBytes * info.usize + info.ssize < limits.maxCtorScalarBytes

/-- The byte width of a scalar type stored in a constructor's scalar area: 1 for `UInt8`, 2 for `UInt16`, 4 for `UInt32`
and `Float32`, 8 for `UInt64` and `Float`, else none. The supported type is found by the UTF-8 bytes of the name
(`EmitC.Correspondence.SupportedType.ofExpr?`), so an evaluation compares no strings. -/
def scalarByteWidth? (type : Expr) : Option Nat :=
  match EmitC.Correspondence.SupportedType.ofExpr? type with
  | some .uint8 => some 1
  | some .uint16 => some 2
  | some .uint32 | some .float32 => some 4
  | some .uint64 | some .float => some 8
  | _ => none

/-- A type that can be stored in a constructor's scalar area: `scalarByteWidth?` gives it a width
(`UInt8`, `UInt16`, `UInt32`, `UInt64`, `Float32` or `Float`; not `USize`). -/
def StoredScalarType (type : Expr) : Prop :=
  scalarByteWidth? type ≠ none

/-- Whether `scalarByteWidth?` gives the type a width: the Boolean form of `StoredScalarType`. -/
def storedScalarType? (type : Expr) : Bool :=
  (scalarByteWidth? type).isSome

/-- `storedScalarType?` decides `StoredScalarType`. -/
theorem storedScalarType?_eq_true_iff (type : Expr) :
    storedScalarType? type = true ↔ StoredScalarType type := by
  simp [storedScalarType?, StoredScalarType, Option.isSome_iff_ne_none]

/-- Scalar types accepted by Lean's boxing and unboxing accessors: `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`,
`Float` and `Float32`. The supported type is found by the UTF-8 bytes of the name
(`EmitC.Correspondence.SupportedType.ofExpr?`), so an evaluation compares no strings. -/
def boxingScalarType? (type : Expr) : Bool :=
  match EmitC.Correspondence.SupportedType.ofExpr? type with
  | some .uint8
  | some .uint16
  | some .uint32
  | some .uint64
  | some .usize
  | some .float
  | some .float32 => true
  | _ => false

/-- `boxingScalarType?` as a proposition: the type is one of the scalar types that Lean's boxing and
unboxing accessors accept. -/
def BoxingScalarType (type : Expr) : Prop :=
  boxingScalarType? type = true

/--
Scalar literals retain their exact unboxed LCNF type.

Natural and string literals are intentionally unrestricted here because the
explicit-boxing pass selects their object representation from the value and
pipeline position. The five unboxed scalar constructors have one stable type
before and after that pass.
-/
def LiteralTypeReady (resultType : Expr) : LitValue → Prop
  | .nat _ | .str _ => True
  | .uint8 _ => resultType = ImpureType.uint8
  | .uint16 _ => resultType = ImpureType.uint16
  | .uint32 _ => resultType = ImpureType.uint32
  | .uint64 _ => resultType = ImpureType.uint64
  | .usize _ => resultType = ImpureType.usize

/--
The readiness condition of one let value of final impure LCNF.

`reset` and `reuse` are rejected. In Lean 4.37 they occur only between
`insertResetReuse` (`Lean/Compiler/LCNF/ResetReuse.lean:318`) and
`expandResetReuse` (`Lean/Compiler/LCNF/ExpandResetReuse.lean:371`); both passes
are enabled by the same `compiler.reuse` option, and `expandResetReuse` runs
before the emitter and replaces every `reset` let and its `reuse` (on the
fast path by in-place updates, on the slow path by a release and a fresh
allocation), so the final impure LCNF that `EmitC` receives never contains
them.
-/
def LetReady (globals : GlobalInfo) (limits : RuntimeLimits)
    (scope : Scope) (resultType : Expr) : LetValue .impure → Prop
  | .lit literal => LiteralTypeReady resultType literal
  | .erased => True
  | .fvar fvarId args =>
      scope.variables fvarId ∧ args.size > 0 ∧
        args.size ≤ limits.maxClosureArguments ∧ ArgsReady scope args
  | .ctor info args =>
      CtorReady limits info ∧ args.size = info.size ∧ ArgsReady scope args
  | .oproj _ fvarId | .uproj _ fvarId =>
      scope.variables fvarId
  | .sproj _ _ fvarId =>
      scope.variables fvarId ∧ StoredScalarType resultType
  | .fap functionName args =>
      globals.functionArity functionName = some args.size ∧ ArgsReady scope args
  | .pap functionName args =>
      (match globals.functionArity functionName with
       | some arity => args.size < arity
       | none => False) ∧ ArgsReady scope args
  | .reset _ _ | .reuse _ _ _ _ => False
  | .box type fvarId =>
      scope.variables fvarId ∧ BoxingScalarType type
  | .unbox fvarId =>
      scope.variables fvarId ∧ BoxingScalarType resultType
  | .isShared fvarId =>
      scope.variables fvarId

/-- The tag (`cidx`) of an explicit alternative; `none` for a default alternative. -/
def AltTag : Alt .impure → Option Nat
  | .ctorAlt info _ => some info.cidx
  | .default _ => none

/-- The tags of the explicit alternatives, in order. -/
def explicitTags (alts : Array (Alt .impure)) : List Nat :=
  alts.toList.filterMap AltTag

/-- The number of default alternatives. -/
def defaultCount (alts : Array (Alt .impure)) : Nat :=
  alts.toList.countP fun alt =>
    match alt with
    | .default _ => true
    | .ctorAlt _ _ => false

/-- The tags of the explicit alternatives are pairwise different. -/
def TagsUnique (alts : Array (Alt .impure)) : Prop :=
  (explicitTags alts).Pairwise (· ≠ ·)

/-- The constructor information of an explicit alternative. -/
def AltConstructor : Alt .impure → Option CtorInfo
  | .ctorAlt info _ => some info
  | .default _ => none

/-- The constructors named by the explicit alternatives, in order. -/
def explicitConstructors (alts : Array (Alt .impure)) : List CtorInfo :=
  alts.toList.filterMap AltConstructor

/-- Each default-free switch may have a different set of reachable constructors after
specialization. A restriction can only discard tags. Switches with a default keep the
complete table, including tags for which they have no explicit alternative. -/
def GlobalInfo.tagsAt (globals : GlobalInfo) (alts : Array (Alt .impure)) (name : Name) :
    List Nat :=
  let tags := globals.constructorTags name
  if globals.perSwitch && defaultCount alts == 0 then
    tags.filter (explicitTags alts).contains
  else tags

/-- The per-switch view never introduces a tag absent from the original type. -/
theorem GlobalInfo.mem_of_mem_tagsAt {globals : GlobalInfo} {alts : Array (Alt .impure)}
    {name : Name} {tag : Nat} (h : tag ∈ globals.tagsAt alts name) :
    tag ∈ globals.constructorTags name := by
  unfold tagsAt at h
  dsimp only at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

/--
The tags of the type a `cases` inspects, in its current scope, for the constructor
named by its first explicit alternative, or `[]` if it has none.

`ToImpure` replaces the type name of a `cases` by the name of the type's impure
representation, which several types share, but each explicit alternative keeps the
`CtorInfo` of its constructor of the inspected type.
-/
def caseTags (globals : GlobalInfo) (alts : Array (Alt .impure)) : List Nat :=
  match explicitConstructors alts with
  | [] => []
  | info :: _ => globals.tagsAt alts info.name

/--
Every explicit alternative names a constructor whose type has the tags `caseTags`, and
its tag is one of them.
-/
def TagsLegal (globals : GlobalInfo) (alts : Array (Alt .impure)) : Prop :=
  Every
    (fun info =>
      globals.tagsAt alts info.name = caseTags globals alts ∧
        info.cidx ∈ caseTags globals alts)
    (explicitConstructors alts)

/-- Every tag in the scope of the switch has an explicit alternative. -/
def Tags (globals : GlobalInfo) (alts : Array (Alt .impure)) : Prop :=
  Every (fun tag => tag ∈ explicitTags alts) (caseTags globals alts)

/--
The tag conditions of a `cases`, checked against the type its alternatives' constructors
belong to (`caseTags`), not against the representation name `cases.typeName`.

There is at least one alternative, the explicit tags are pairwise different and are tags
of the inspected type, at most one alternative is a default, and without a default every
tag in the scope of the switch occurs explicitly. This covers a single-constructor type and the emitter's
`ensureHasDefault`, which turns the last explicit alternative of a `cases` without a
default into C's `default`.
-/
def CasesReady (globals : GlobalInfo) (cases : Cases .impure) : Prop :=
  cases.alts.size > 0 ∧
    TagsUnique cases.alts ∧
    TagsLegal globals cases.alts ∧
    defaultCount cases.alts ≤ 1 ∧
    (defaultCount cases.alts = 1 ∨ Tags globals cases.alts)

mutual

  /--
  Structural and emitter-readiness invariants for impure LCNF.

  This is deliberately defined over Lean's actual `Code .impure`, not a copy
  of the compiler IR.
  -/
  inductive CodeReady (globals : GlobalInfo) (limits : RuntimeLimits) :
      Scope → Code .impure → Prop where
    | letDecl
        (hvalue : LetReady globals limits scope decl.type decl.value)
        (hfresh : scope.Fresh decl.fvarId)
        (hnext : CodeReady globals limits (scope.addVariable decl.fvarId) next) :
        CodeReady globals limits scope (.let decl next)
    | joinPoint
        (hjoinFresh : scope.Fresh decl.fvarId)
        (hparamsFresh : ParamsFresh scope decl.params.toList)
        (hparamsDistinct :
          ParamsDistinctFrom decl.fvarId decl.params.toList)
        (hbody :
          CodeReady globals limits (scope.addParams decl.params.toList) decl.value)
        (hnext :
          CodeReady globals limits
            (scope.addJoin decl.fvarId decl.params.size) next) :
        CodeReady globals limits scope (.jp decl next)
    | jump
        (hjoin : scope.joins fvarId args.size)
        (hargs : ArgsReady scope args) :
        CodeReady globals limits scope (.jmp fvarId args)
    | cases
        (hdiscr : scope.variables caseInfo.discr)
        (hcases : CasesReady globals caseInfo)
        (halts :
          ∀ alt ∈ caseInfo.alts.toList,
            AltReady globals limits scope alt) :
        CodeReady globals limits scope (.cases caseInfo)
    | return
        (hvalue : scope.variables fvarId) :
        CodeReady globals limits scope (.return fvarId)
    | unreachable :
        CodeReady globals limits scope (.unreach type)
    | objectSet
        (hobject : scope.variables fvarId)
        (hvalue : ArgReady scope value)
        (hnext : CodeReady globals limits scope next) :
        CodeReady globals limits scope (.oset fvarId index value next)
    | usizeSet
        (hobject : scope.variables fvarId)
        (hvalue : scope.variables valueId)
        (hnext : CodeReady globals limits scope next) :
        CodeReady globals limits scope (.uset fvarId index valueId next)
    | scalarSet
        (hobject : scope.variables fvarId)
        (hvalue : scope.variables valueId)
        (htype : StoredScalarType type)
        (hnext : CodeReady globals limits scope next) :
        CodeReady globals limits scope
          (.sset fvarId index offset valueId type next)
    | setTag
        (hobject : scope.variables fvarId)
        (htag : tag ≤ limits.maxCtorTag)
        (hnext : CodeReady globals limits scope next) :
        CodeReady globals limits scope (.setTag fvarId tag next)
    | increment
        (hvalue : scope.variables fvarId)
        (hnext : CodeReady globals limits scope next) :
        CodeReady globals limits scope
          (.inc fvarId count check persistent next)
    | decrement
        (hvalue : scope.variables fvarId)
        (hcount : count = 1)
        (hnext : CodeReady globals limits scope next) :
        CodeReady globals limits scope
          (.dec fvarId count check persistent objects next)
    | delete
        (hvalue : scope.variables fvarId)
        (hnext : CodeReady globals limits scope next) :
        CodeReady globals limits scope (.del fvarId next)

  /--
  Readiness of one alternative of a `cases` in a scope: its body is `CodeReady` in that scope, and
  the constructor of an explicit alternative also satisfies `CtorReady`.
  -/
  inductive AltReady (globals : GlobalInfo) (limits : RuntimeLimits) :
      Scope → Alt .impure → Prop where
    | constructor
        (hctor : CtorReady limits info)
        (hcode : CodeReady globals limits scope code) :
        AltReady globals limits scope (.ctorAlt info code)
    | default
        (hcode : CodeReady globals limits scope code) :
        AltReady globals limits scope (.default code)

end

/-- Readiness of a declaration value: a body must be `CodeReady` in `scope`; an `extern` value has
no condition. -/
def DeclValueReady (globals : GlobalInfo) (limits : RuntimeLimits)
    (scope : Scope) : DeclValue .impure → Prop
  | .code code => CodeReady globals limits scope code
  | .extern _ => True

/-- Readiness of an LCNF declaration. -/
structure DeclReady (globals : GlobalInfo) (limits : RuntimeLimits)
    (decl : Decl .impure) : Prop where
  signature : globals.functionArity decl.name = some decl.params.size
  paramsFresh : ParamsFresh Scope.empty decl.params.toList
  body : DeclValueReady globals limits
    (Scope.empty.addParams decl.params.toList) decl.value

/-- A ready partial application `.pap functionName args` names a function with a known arity, and
that arity is larger than the number of arguments. -/
theorem LetReady.partial_application_arity
    (h :
      LetReady globals limits scope resultType (.pap functionName args)) :
    ∃ arity, globals.functionArity functionName = some arity ∧
      args.size < arity := by
  generalize hlookup : globals.functionArity functionName = arity? at h
  cases arity? with
  | none => simp [LetReady, hlookup] at h
  | some arity =>
      exact ⟨arity, rfl, by simpa [LetReady, hlookup] using h.1⟩

/-- A ready `.box type fvarId` boxes a type that `BoxingScalarType` accepts. -/
theorem LetReady.box_type
    (hready :
      LetReady globals limits scope resultType (.box type fvarId)) :
    BoxingScalarType type :=
  hready.2

end CertiLean

namespace CertiLean

open Lean.Compiler.LCNF

namespace CodeReady

field_inversions CodeReady letDecl.hvalue usizeSet.hnext scalarSet.hnext increment.hnext
    decrement.hnext

/-- In ready code, a `let` whose value is a literal has a type that `LiteralTypeReady` accepts for
that literal. -/
theorem letDecl_literalType
    (ready :
      CodeReady globals limits scope (.let declaration next))
    (value : declaration.value = .lit literal) :
    LiteralTypeReady declaration.type literal := by
  have readyValue := letDecl_value ready
  rw [value] at readyValue
  exact readyValue

/-- Readiness of every alternative implies readiness of the selected case body. -/
theorem of_selectAlt?_some
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {alternatives : List (Alt .impure)}
    (alternativesReady :
      ∀ alternative ∈ alternatives,
        AltReady globals limits scope alternative)
    (selection :
      selectAlt? tag alternatives = some body) :
    CodeReady globals limits scope body :=
  selectAlt?_of_forall (fun _ _ ready => by cases ready; assumption)
    (fun _ ready => by cases ready; assumption) alternativesReady selection

case_selection CodeReady

end CodeReady

namespace CasesReady

private theorem findCtorBody?_of_mem
    {alts : List (Alt .impure)} {info : CtorInfo} {code : Code .impure}
    (unique : (alts.filterMap AltTag).Pairwise (· ≠ ·))
    (member : .ctorAlt info code ∈ alts) :
    findCtorBody? info.cidx alts = some code := by
  induction alts with
  | nil => simp at member
  | cons alt alts induction =>
      cases alt with
      | alt _ _ _ impossible => cases impossible
      | ctorAlt head body =>
          simp only [List.filterMap_cons, AltTag, List.pairwise_cons] at unique
          rcases List.mem_cons.mp member with same | tailMember
          · cases same
            simp [findCtorBody?]
          · have different : head.cidx ≠ info.cidx :=
              unique.1 info.cidx
                (List.mem_filterMap.mpr ⟨_, tailMember, rfl⟩)
            simp [findCtorBody?, different, induction unique.2 tailMember]
      | default body =>
          simp only [List.filterMap_cons, AltTag] at unique
          have tailMember : .ctorAlt info code ∈ alts := by simpa using member
          simp [findCtorBody?, induction unique tailMember]

/-- In a ready `cases`, the tag of an explicit alternative selects that alternative. -/
theorem selectAlt?_ctorAlt
    {globals : GlobalInfo} {cases : Cases .impure}
    {info : CtorInfo} {code : Code .impure}
    (ready : CasesReady globals cases)
    (member : .ctorAlt info code ∈ cases.alts.toList) :
    selectAlt? info.cidx cases.alts.toList = some code := by
  simp [selectAlt?, findCtorBody?_of_mem ready.2.1 member]

end CasesReady

end CertiLean

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.AltConstructor CertiLean.ArgReady CertiLean.ArgsReady
  CertiLean.BoxingScalarType CertiLean.CasesReady CertiLean.CtorReady CertiLean.Every CertiLean.Every.eq_def
  CertiLean.LiteralTypeReady CertiLean.Scope.Fresh CertiLean.Scope.addJoin CertiLean.Scope.addParam
  CertiLean.Scope.addParams CertiLean.Scope.addParams.eq_def CertiLean.Scope.addVariable CertiLean.Scope.empty
  CertiLean.Tags CertiLean.TagsLegal CertiLean.TagsUnique CertiLean.caseTags CertiLean.defaultCount
  CertiLean.explicitConstructors CertiLean.explicitTags
