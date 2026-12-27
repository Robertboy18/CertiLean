/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Tactic.Location

public import CertiLean.Base.Utf8Of
public import Lean.Compiler.LCNF.Basic
public import Lean.Elab.Tactic.Location

/-!
# The supported impure types and their names by UTF-8 bytes

`SupportedType` is the finite set of impure LCNF types that Lean 4.37's `Expr.toCType` accepts, and
`SupportedType.expr` the type of each (`ImpureType.float`, ..., `ImpureType.void`). Each of these types is a
constant without universe levels whose name is one string under the anonymous name (`Float`, `Float32`, `UInt8`,
`UInt16`, `UInt32`, `UInt64`, `USize`, `obj`, `tagged`, `tobj`, `lcErased` and `lcVoid`; `expr_eq`). A `match` of a
type on the `ImpureType` patterns, as the emitter's helper selections were written, compares the string of its name
with the string of each pattern (`String.decEq`), which a kernel evaluation of the entry check would
run. `SupportedType.ofExpr?` finds the supported type of an expression instead by comparing the UTF-8 bytes of the
name's string (`Utf8.bytes`) with the bytes of the twelve names, which the elaborator computes (`nameBytes`,
`utf8_bytes_of%`, with its `decide +kernel` link `nameBytes_eq`), and `ofExpr?_eq_some_iff` says that it finds
exactly the supported type whose expression it is given. The helper selections of `Direct` (`ofImpureType?`,
`isObjectType`, `boxOperationName`, `unboxOperationName`, `boxOperationParameterTypes`, `unboxOperationResultType`,
`scalarProjectionName?`, `scalarUpdateName?`, `scalarUpdateParameterTypes`, `closedTermReadName`) match on `ofExpr?`,
and each has an `_eq` theorem that restates its pattern match on the `ImpureType` patterns;
`Initialization.unboxOpName` is `Direct.unboxOperationName`. The tactic `supported_eq f` proves each of these `_eq`
theorems (and those of `Initialization.isScalarType`, `Initialization.isObjType`, `boxingScalarType?` and
`Source.Claim.boxSmall?`) without evaluating `ofExpr?` or a match on the patterns' names in the kernel. The tactic
`supported_cases` splits the `ofExpr?` of a hypothesis or goal, for proofs over a helper selection's own `match`
instead of its `_eq` theorem (`Direct.ofImpureType_result_cases`, `Direct.ofImpureType_of_isObjectType`, ...).
-/

@[expose] public section

namespace CertiLean.EmitC.Correspondence

open Lean
open Lean.Compiler.LCNF

/-- The complete finite set accepted by `Expr.toCType`. -/
inductive SupportedType where
  | float
  | float32
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | object
  | tagged
  | tobject
  | erased
  | void
  deriving Repr

/-- The LCNF impure type expression (`ImpureType.*`) denoted by a supported type. -/
def SupportedType.expr : SupportedType → Expr
  | .float => ImpureType.float
  | .float32 => ImpureType.float32
  | .uint8 => ImpureType.uint8
  | .uint16 => ImpureType.uint16
  | .uint32 => ImpureType.uint32
  | .uint64 => ImpureType.uint64
  | .usize => ImpureType.usize
  | .object => ImpureType.object
  | .tagged => ImpureType.tagged
  | .tobject => ImpureType.tobject
  | .erased => ImpureType.erased
  | .void => ImpureType.void

namespace SupportedType

/-- The twelve supported types, in declaration order. -/
def all : List SupportedType :=
  [.float, .float32, .uint8, .uint16, .uint32, .uint64, .usize, .object, .tagged, .tobject, .erased, .void]

/-- The string of the name of a supported type's expression (`expr_eq`). -/
def name : SupportedType → String
  | .float => "Float"
  | .float32 => "Float32"
  | .uint8 => "UInt8"
  | .uint16 => "UInt16"
  | .uint32 => "UInt32"
  | .uint64 => "UInt64"
  | .usize => "USize"
  | .object => "obj"
  | .tagged => "tagged"
  | .tobject => "tobj"
  | .erased => "lcErased"
  | .void => "lcVoid"

/-- The expression of a supported type is the constant, without universe levels, whose name is `name` under the
anonymous name. -/
theorem expr_eq (type : SupportedType) : type.expr = .const (.str .anonymous type.name) [] := by
  cases type <;> rfl

/-- The UTF-8 bytes of the names of `all`, in order, which the elaborator computes (`utf8_bytes_of%`). -/
def nameBytes : List (List UInt8) :=
  utf8_bytes_of% (all.map name)

/-- `nameBytes` is the bytes of the names of `all`. -/
theorem nameBytes_eq : nameBytes = all.map fun type => Utf8.bytes type.name := by
  decide +kernel

/-- The first supported type of `all` whose name has the UTF-8 bytes `key` (by `nameBytes`), if any. -/
def ofNameBytes? (key : List UInt8) : Option SupportedType :=
  ((nameBytes.zip all).find? fun pair => decide (pair.1 = key)).map (·.2)

/-- A supported type that `ofNameBytes?` finds for `key` has a name with the UTF-8 bytes `key`. -/
theorem bytes_name_of_ofNameBytes? {key : List UInt8} {type : SupportedType}
    (found : ofNameBytes? key = some type) : Utf8.bytes type.name = key := by
  unfold ofNameBytes? at found
  rw [nameBytes_eq] at found
  generalize all = table at found
  induction table with
  | nil => cases found
  | cons head tail ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons] at found
    by_cases equal : Utf8.bytes head.name = key
    · simp only [equal, decide_true, Option.map_some, Option.some.injEq] at found
      exact found ▸ equal
    · simp only [equal, decide_false] at found
      exact ih found

/-- The supported type of an expression: for a constant without universe levels whose name is one string under the
anonymous name, the supported type whose name has the same UTF-8 bytes (`ofNameBytes?`), and `none` for any other
expression. -/
def ofExpr? : Expr → Option SupportedType
  | .const (.str .anonymous name) [] => ofNameBytes? (Utf8.bytes name)
  | _ => none

/-- `ofExpr?` finds a supported type exactly at its expression. -/
theorem ofExpr?_eq_some_iff {expression : Expr} {type : SupportedType} :
    ofExpr? expression = some type ↔ type.expr = expression := by
  constructor
  · intro found
    unfold ofExpr? at found
    split at found
    · next name =>
      rw [expr_eq, Utf8.bytes_inj.mp (bytes_name_of_ofNameBytes? found)]
    · cases found
  · rintro rfl
    cases type <;> rfl

open Lean Elab Tactic in
/-- `supported_eq f` proves a goal `f x … = match x, … with | ImpureType.… => … | _ => …` (or with the right side
any `match` whose first discriminant is `x` and whose patterns are constants of `SupportedType.expr`), for a function
`f` whose definition (`f.eq_def`) is a `match` on `ofExpr? x` first. It splits the right side's `match`; then:
* at a pattern alternative, `x` is the pattern's constant, the supported type `c` whose expression it is gives
  `ofExpr? x = some c` (`ofExpr?_eq_some_iff`, `rfl` on `c.expr`; one try for each constructor of `SupportedType`),
  and `f`'s `match` then reduces at `some c` by `rfl`;
* at the default alternative, it generalizes `ofExpr? x` and splits `f`'s `match` on it: an alternative that gives
  the default value is `rfl`, and at any other one `ofExpr? x = some c` makes `x` the expression of `c`
  (`ofExpr?_eq_some_iff`), which the split's hypotheses exclude (`solve_by_elim`).
No step evaluates `ofExpr?` at a constant or compares the strings of the patterns' names. -/
elab "supported_eq " f:ident : tactic => do
  let atConstructors ← (← getConstInfoInduct ``SupportedType).ctors.toArray.mapM fun c =>
    `(tactic| (rw [(ofExpr?_eq_some_iff (type := $(mkCIdent c))).mpr ?_] <;> rfl))
  evalTactic (← `(tactic| (split <;> rw [$(mkIdent (f.getId ++ `eq_def)):ident] <;> first
    $[| $atConstructors:tactic]*
    | (generalize found : ofExpr? _ = supported
       split <;> first
         | rfl
         | (have expression := ofExpr?_eq_some_iff.mp found
            subst expression
            exfalso
            solve_by_elim)))))

open Lean Elab Tactic in
/-- `supported_cases at h` (`supported_cases` alone: at the goal) splits the first `ofExpr? x` of the hypothesis `h`
(of the goal), for a proof over the `match` on `ofExpr? x` of a helper selection instead of its `_eq` theorem:
* if `x` is the expression of a constructor `c` of `SupportedType` (`c.expr = x` by `rfl`; one try for each
  constructor), it rewrites `ofExpr? x` to `some c` (`ofExpr?_eq_some_iff`), and leaves one goal;
* otherwise it generalizes `ofExpr? x` (at `h` and the goal) and leaves one goal where it is `none` and one for each
  constructor `c` where it is `some c`, in which a local variable `x` is replaced by `c.expr` (`ofExpr?_eq_some_iff`).
It fails when `h` (the goal) has no `ofExpr?`. No step evaluates `ofExpr?` at a constant or compares the strings of
names; a `match` on `none` or `some c` then reduces by `rfl`, and a hypothesis that it makes `false = true` or an
equation of distinct constructors closes by `cases`. -/
elab "supported_cases" location:(Lean.Parser.Tactic.location)? : tactic => withMainContext do
  let location ← match location with
    | some location => pure location
    | none => `(Lean.Parser.Tactic.location| at ⊢)
  let types : Array Expr ← match expandLocation location with
    | Location.targets hypotheses goal => do
      let types ← hypotheses.mapM fun hypothesis => do instantiateMVars (← (← getFVarId hypothesis).getType)
      if goal then pure (types.push (← instantiateMVars (← getMainTarget))) else pure types
    | Location.wildcard => throwError "supported_cases: name a hypothesis or the goal"
  unless types.any fun type => (type.find? (·.isConstOf ``ofExpr?)).isSome do
    throwError "supported_cases: no `ofExpr?` to split"
  let atConstructors ← (← getConstInfoInduct ``SupportedType).ctors.toArray.mapM fun c =>
    `(tactic| (rw [(ofExpr?_eq_some_iff (type := $(mkCIdent c))).mpr ?expression] $location:location
               case expression => rfl))
  evalTactic (← `(tactic| focus first
    $[| $atConstructors:tactic]*
    | (generalize found : ofExpr? _ = supported $location:location
       rcases supported with _ | supported
       all_goals try (have expression := ofExpr?_eq_some_iff.mp found; subst expression)
       all_goals try cases supported)))

end SupportedType

end CertiLean.EmitC.Correspondence

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] Lean.Compiler.LCNF.ImpureType.float Lean.Compiler.LCNF.ImpureType.float32
  Lean.Compiler.LCNF.ImpureType.uint16 Lean.Compiler.LCNF.ImpureType.uint32 Lean.Compiler.LCNF.ImpureType.uint64
  Lean.Compiler.LCNF.ImpureType.uint8 Lean.Compiler.LCNF.ImpureType.usize
  CertiLean.EmitC.Correspondence.SupportedType.expr
