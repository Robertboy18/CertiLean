/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.KeyTrie.Members
public import CertiLean.Simulation.Concrete.Call.Arguments
public import CertiLean.Simulation.Let.Proj

import all CertiLean.Source.Extern

/-!
# The argument and result types of a call of a module function

For the generated `let x := g arguments` of a call of a declaration `g`, `CallParameterTypes`
types the arguments at the LCNF parameters of the callee, so that the argument values are typed
for the callee's body (`CallParameterTypes.parametersTyped`): the call is a typed call of the
module (`CallParameterTypes.typedCall`, the caller boundary).
The kernel checks it with `CallParameterTypes.checkModule` (`CallParameterTypes.of_checkModule`).
`CallResultType.checkModule` checks that the result type of every declaration of `P` named `g`
has the representation of the `let`'s type, so that the result of the call, which has that result
type (`ModuleResultTyped`), has the `let`'s type (`CallResultType.of_checkModule`);
`CallResultType.checkExtern` checks the same for an extern with a row of the header table
(`Source.rowOf?`, `UInt8.decEq` among them) or a comparison of the contract registry
(`CallResultType.contractNames`: `Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt`,
`Int.decLe`) or an extern with a `Nat` or `Int` object result
(`CallResultType.natObjectNames`: `USize.toNat`, `UInt64.toNat`, `UInt8.toNat`, `UInt16.toNat`
and `UInt32.toNat`, whose steps return a tagged `Nat`, `Int.ofNat`, whose step returns its
argument or one fresh MPZ object, `Nat.add` and `Nat.sub`, whose steps return a tagged `Nat`
or one fresh MPZ object, and the `Int` arithmetic externs of `Source.Model.IntOp`, whose steps
return a tagged `Int`, one fresh MPZ object or their first argument, and `Nat.div`, `Nat.mul`,
`Nat.land`, `Nat.lor`, `Nat.xor` and `Nat.shiftRight`, as `Nat.add`, each a `lean_object*`),
which no declaration of `P` names, from its specification (`Source.Model.Prim`,
`CallResultType.of_checkExtern`); it rejects every other extern.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
`CallParameterTypes directContext arguments parameters`: the arguments of a call have the types of
the LCNF parameters `parameters` of the callee, position by position: a variable argument's type
in `directContext` emits to the same Surface C type as its parameter's type, and an erased
argument (`lean_box(0)`) is passed to a parameter whose type is emitted as `lean_object*`.
-/
inductive CallParameterTypes (directContext : Direct.Context) :
    List (Arg .impure) → List (Param .impure) → Prop where
  | nil : CallParameterTypes directContext [] []
  | fvar {fvarId : FVarId} {sourceType : Lean.Expr} {parameter : Param .impure}
      {arguments : List (Arg .impure)} {parameters : List (Param .impure)}
      (typeLookup : directContext.localType fvarId = some sourceType)
      (sameEmission : Direct.ofImpureType parameter.type = Direct.ofImpureType sourceType)
      (tail : CallParameterTypes directContext arguments parameters) :
      CallParameterTypes directContext (.fvar fvarId :: arguments) (parameter :: parameters)
  | erased {parameter : Param .impure} {arguments : List (Arg .impure)}
      {parameters : List (Param .impure)}
      (emission : Direct.ofImpureType parameter.type = .ok .leanObjectPointer)
      (tail : CallParameterTypes directContext arguments parameters) :
      CallParameterTypes directContext (.erased :: arguments) (parameter :: parameters)

/-- The values of the arguments of a call from a typed source state have the parameter types of
the callee (`ParametersTyped`) when the arguments have them in the caller's context. -/
theorem CallParameterTypes.parametersTyped
    {directContext : Direct.Context} {primitives : Runtime.Primitives}
    {sourceState : Runtime.State}
    (sourceTyped : SourceStateTyped directContext sourceState) :
    ∀ {arguments : List (Arg .impure)} {parameters : List (Param .impure)}
      {values : List Runtime.Value},
      CallParameterTypes directContext arguments parameters →
      EvalArgs (Runtime.model primitives) sourceState arguments values →
      ParametersTyped parameters values
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .fvar typeLookup sameEmission tail, .cons (.fvar read) evaluations =>
      .cons ((sourceTyped.generatedAt read typeLookup).ofSameEmission sameEmission)
        (parametersTyped sourceTyped tail evaluations)
  | _, parameter :: _, _, .erased emission tail, .cons .erased evaluations =>
      .cons (.tagged 0 parameter.type emission) (parametersTyped sourceTyped tail evaluations)

/--
**The caller boundary.** A call of `name` whose arguments `arguments` have, in the caller's
context, the parameter types of every declaration of the module `P` named `name`
(`CallParameterTypes`), made from a typed source state on the values `values` of the arguments,
is a typed call for `P` (`typedCalls P calls`): the values have the parameter types of those
declarations (`CallParameterTypes.parametersTyped`).
-/
theorem CallParameterTypes.typedCall
    {directContext : Direct.Context} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)} {name : Name} {arguments : List (Arg .impure)}
    {sourceState finalState : Runtime.State} {values : List Runtime.Value}
    {result : Runtime.Value}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (parameterTypes :
      ∀ d ∈ P, d.name = name → CallParameterTypes directContext arguments d.params.toList)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (evaluation : EvalArgs (Runtime.model primitives) sourceState arguments values)
    (call : calls name values sourceState finalState result) :
    typedCalls P calls name values sourceState finalState result :=
  ⟨fun d member named => (parameterTypes d member named).parametersTyped sourceTyped evaluation,
    call⟩

/-- The Boolean check of `CallParameterTypes directContext arguments parameters`, position by
position: a variable argument has a type in `directContext` that emits to a Surface C type, the
same as its parameter's type, and an erased argument meets a parameter whose type emits to
`lean_object*`. -/
def CallParameterTypes.check (directContext : Direct.Context) :
    List (Arg .impure) → List (Param .impure) → Bool
  | [], [] => true
  | .fvar fvarId :: arguments, parameter :: parameters =>
      match directContext.localType fvarId with
      | some sourceType =>
          decide (Direct.ofImpureType? parameter.type = Direct.ofImpureType? sourceType) &&
            ((Direct.ofImpureType? sourceType).isSome &&
              CallParameterTypes.check directContext arguments parameters)
      | none => false
  | .erased :: arguments, parameter :: parameters =>
      decide (Direct.ofImpureType? parameter.type = some .leanObjectPointer) &&
        CallParameterTypes.check directContext arguments parameters
  | _, _ => false

/-- `CallParameterTypes.check` is sound. -/
theorem CallParameterTypes.of_check {directContext : Direct.Context} :
    ∀ (arguments : List (Arg .impure)) (parameters : List (Param .impure)),
      CallParameterTypes.check directContext arguments parameters = true →
      CallParameterTypes directContext arguments parameters
  | [], [], _ => .nil
  | [], _ :: _, checked => by simp [CallParameterTypes.check] at checked
  | .erased :: _, [], checked => by simp [CallParameterTypes.check] at checked
  | .fvar _ :: _, [], checked => by simp [CallParameterTypes.check] at checked
  | .type _ h :: _, _, _ => nomatch h
  | .fvar fvarId :: arguments, parameter :: parameters, checked => by
      unfold CallParameterTypes.check at checked
      split at checked
      · rename_i sourceType lookup
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
          at checked
        obtain ⟨same, ⟨surfaceType, emitted⟩, rest⟩ := checked
        exact .fvar lookup (by unfold Direct.ofImpureType; rw [same, emitted])
          (CallParameterTypes.of_check arguments parameters rest)
      · cases checked
  | .erased :: arguments, parameter :: parameters, checked => by
      unfold CallParameterTypes.check at checked
      rw [Bool.and_eq_true, decide_eq_true_eq] at checked
      exact .erased (by unfold Direct.ofImpureType; rw [checked.1])
        (CallParameterTypes.of_check arguments parameters checked.2)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- All declarations of a name, in module order. The kernel shares this
index across both checks and every call of the same module. -/
noncomputable def namedDeclarations (P : List (Decl .impure)) (name : Name) :
    List (Decl .impure) :=
  KeyTrie.grouped (·.name) Name.index P name

/-- Compiled code scans the module directly for an isolated lookup. -/
def filterDeclarations (P : List (Decl .impure)) (name : Name) : List (Decl .impure) :=
  P.filter fun d => d.name == name

/-- Indexing preserves every match, including repeated declarations and
collisions between distinct names. -/
@[csimp] theorem namedDeclarations_eq : namedDeclarations = filterDeclarations := by
  funext P name
  simp only [namedDeclarations, filterDeclarations, KeyTrie.grouped_eq]

/-- The Boolean check that the arguments `arguments` of a call of `name` have the parameter types
of every declaration of the module `P` named `name` (`CallParameterTypes.check`). The names are
compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallParameterTypes.checkModule (directContext : Direct.Context) (P : List (Decl .impure))
    (name : Name) (arguments : List (Arg .impure)) : Bool :=
  (namedDeclarations P name).all fun d =>
    CallParameterTypes.check directContext arguments d.params.toList

/-- The indexed parameter check has exactly the result of the full scan. -/
theorem CallParameterTypes.checkModule_eq (directContext : Direct.Context)
    (P : List (Decl .impure)) (name : Name) (arguments : List (Arg .impure)) :
    CallParameterTypes.checkModule directContext P name arguments =
      P.all fun d => !(d.name == name) ||
        CallParameterTypes.check directContext arguments d.params.toList := by
  rw [checkModule, namedDeclarations_eq, filterDeclarations, List.all_filter]

end ByteComparisons

/-- `CallParameterTypes.checkModule` is sound. -/
theorem CallParameterTypes.of_checkModule {directContext : Direct.Context}
    {P : List (Decl .impure)} {name : Name} {arguments : List (Arg .impure)}
    (checked : CallParameterTypes.checkModule directContext P name arguments = true) :
    ∀ d ∈ P, d.name = name → CallParameterTypes directContext arguments d.params.toList := by
  rw [CallParameterTypes.checkModule_eq, EmitC.Utf8.Name.bytesBEq_eq] at checked
  intro d member named
  have entry := List.all_eq_true.mp checked d member
  rw [named, beq_self_eq_true, Bool.not_true, Bool.false_or] at entry
  exact CallParameterTypes.of_check _ _ entry

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Boolean check that `type` emits to a Surface C type, that the module `P` has a
declaration named `name` and that every declaration of `P` named `name` has a result type with
the Surface C representation of `type`. The names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.checkModule (P : List (Decl .impure)) (name : Name) (type : Expr) : Bool :=
  let ds := namedDeclarations P name
  (Direct.ofImpureType? type).isSome && ds.any (fun _ => true) &&
    ds.all fun d => decide (Direct.ofImpureType? d.type = Direct.ofImpureType? type)

/-- The result check still needs at least one matching declaration and tests
the return type of every match. -/
theorem CallResultType.checkModule_eq (P : List (Decl .impure)) (name : Name) (type : Expr) :
    CallResultType.checkModule P name type =
      ((Direct.ofImpureType? type).isSome && P.any (fun d => d.name == name) &&
      P.all fun d => !(d.name == name) ||
        decide (Direct.ofImpureType? d.type = Direct.ofImpureType? type)) := by
  simp only [checkModule, namedDeclarations_eq, filterDeclarations, List.any_filter,
    List.all_filter, Bool.and_true]

end ByteComparisons

/-- `CallResultType.checkModule` is sound: a value with the result type of a declaration of `P`
named `name` (`ModuleResultTyped`) has the generated type `type`. -/
theorem CallResultType.of_checkModule {P : List (Decl .impure)} {name : Name} {type : Expr}
    (checked : CallResultType.checkModule P name type = true) (result : Runtime.Value)
    (typed : ModuleResultTyped P name result) : GeneratedValueType result type := by
  rw [CallResultType.checkModule_eq, EmitC.Utf8.Name.bytesBEq_eq, Bool.and_eq_true, Bool.and_eq_true,
    List.any_eq_true, Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨surfaceType, emitted⟩, d, member, named⟩, all⟩ := checked
  obtain ⟨declaration, declarationMember, declarationNamed, declarationTyped⟩ :=
    typed ⟨d, member, beq_iff_eq.mp named⟩
  have entry := List.all_eq_true.mp all declaration declarationMember
  rw [declarationNamed, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    at entry
  exact declarationTyped.ofSameEmission (by unfold Direct.ofImpureType; rw [entry, emitted])

/-- The Surface C type of the scalars of kind `kind`: `uint8_t`, `uint16_t`, `uint32_t`, `uint64_t`
or `size_t`. -/
def CallResultType.kindType : Source.ScalarKind → Surface.CType
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .size

/-- The Surface C type of the scalars of the row kind `kind`: that of a machine word (`kindType`),
`double` or `float`. -/
def CallResultType.rowType : Source.RowKind → Surface.CType
  | .word kind => kindType kind
  | .float => .float64
  | .float32 => .float32

/-- The comparisons of the contract registry (`Runtime.Contract.NatComparison.source`):
`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`, `Int.decLt` and `Int.decLe`, whose source
steps (`Source.Model.Prim.natDecEq`, `natDecLt`, `natDecLe`, `intDecEq`, `intDecLt`,
`intDecLe`) return a `Bool` (`Source.Model.boolVal`). They have no header row. A call of another
constant with one of their C functions (`Source.canonical`, `Source.Model.Prim.cAlias`) is typed
as the call of the comparison. -/
def CallResultType.contractNames : List Name :=
  [``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Int.decEq, ``Int.decLt, ``Int.decLe]

/-- The externs with a `Nat` or `Int` object result: `USize.toNat` (`lean_usize_to_nat`) and
`UInt64.toNat` (`lean_uint64_to_nat`), whose source steps (`Source.Model.Prim.usizeToNat`,
`Source.Model.Prim.uint64ToNat`) return the tagged `Nat` of a word below `2 ^ 63`, and
`UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat` (`lean_uint8_to_nat`, `lean_uint16_to_nat`,
`lean_uint32_to_nat`), whose source step (`Source.Model.Prim.uintToNat`) returns the tagged `Nat`
of its word, `Int.ofNat` (`lean_nat_to_int`), whose source step
(`Source.Model.Prim.intOfNat`, `Source.Model.IntOfNatResult`) returns its tagged or MPZ argument
or one fresh MPZ object, and `Nat.add` and `Nat.sub` (`lean_nat_add`, `lean_nat_sub`), whose
source steps (`Source.Model.Prim.natAdd`, `Source.Model.Prim.natSub`) return the tagged `Nat` or
the fresh MPZ object of the result (`LiteralEvaluation`), and the `Int` arithmetic externs
of the table `Source.Model.IntOp` (`Source.Model.IntOp.names`: `lean_int_neg`, `lean_int_add`,
`lean_int_sub`, `lean_int_mul`, `lean_int_div`, `lean_int_mod`, `lean_int_ediv`,
`lean_int_emod`), whose source step (`Source.Model.Prim.intArith`, `Source.Model.IntOp.Result`)
returns the tagged `Int`, one fresh MPZ object or, for a remainder of a big `Int` by zero, its
first argument; each result is a `lean_object*`. A call of another constant with one of their C
functions (`USize.toBitVec`, `UInt64.toBitVec`, `UInt8.toBitVec`, …, `Source.canonical`) is typed
as the call of the extern. `Nat.div` (`lean_nat_div`, `Source.Model.Prim.natDiv`) returns, as
`Nat.add`, the tagged `Nat` or the fresh MPZ object of the quotient, and `Nat.mod` (`lean_nat_mod`,
`Source.Model.Prim.natMod`, `Source.Model.NatModResult`) the tagged `Nat`, the fresh MPZ object of
the remainder or, for a big dividend by zero, its first argument. `Nat.mul` (`lean_nat_mul`,
`Source.Model.Prim.natMul`) returns, as `Nat.add`, the tagged `Nat` or the fresh MPZ object of
the product, `Int.natAbs` (`lean_nat_abs`, `Source.Model.Prim.intNatAbs`) the tagged `Nat` or
the fresh MPZ object of the absolute value, and `Nat.land`, `Nat.lor` and `Nat.xor`
(`lean_nat_land`, `lean_nat_lor`, `lean_nat_lxor`, `Source.Model.Prim.natLand`, `natLor`,
`natXor`), as `Nat.add`, the tagged `Nat` or the fresh MPZ object of the bitwise result, and
`Nat.shiftRight` (`lean_nat_shiftr`, `Source.Model.Prim.natShiftRight`) the tagged `Nat` or the
fresh MPZ object of the shifted number. `getObjTagNat` returns the tagged constructor index of its
argument (`Source.Model.Prim.objTagNat`). -/
def CallResultType.natObjectNames : List Name :=
  [``USize.toNat, ``UInt64.toNat, ``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat, ``Int.ofNat,
    ``Nat.add, ``Nat.sub] ++ Source.Model.IntOp.names ++
    [``Nat.div, ``Nat.mod, ``Nat.mul, ``Int.natAbs, ``Nat.land, ``Nat.lor, ``Nat.xor,
      ``Nat.shiftRight, ``getObjTagNat]

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The kind one of whose `ofNat` externs (`Source.ScalarKind.ofNatName`, unsigned or signed),
whose `ofInt` extern (`Source.ScalarKind.ofIntName`) or whose `ofBitVec` extern
(`Source.ScalarKind.ofBitVecName`) is `name`, if any: `UInt8.ofNat`, `UInt16.ofNat`,
`UInt32.ofNat`, `UInt64.ofNat`, `USize.ofNat`, `Int8.ofNat`, `Int16.ofNat`, `Int32.ofNat`,
`Int64.ofNat` and `ISize.ofNat` (`Source.Model.Prim.uintOfNat`), `Int8.ofInt`, `Int16.ofInt`,
`Int32.ofInt`, `Int64.ofInt` and `ISize.ofInt` (`Source.Model.Prim.intOfInt`), and
`UInt8.ofBitVec`, `UInt16.ofBitVec`, `UInt32.ofBitVec`, `UInt64.ofBitVec` and `USize.ofBitVec`
(`Source.Model.Prim.uintOfBitVec`), whose results are unboxed words of that kind. The names are
compared by the UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.ofNatKind? (name : Name) : Option Source.ScalarKind :=
  [Source.ScalarKind.uint8, .uint16, .uint32, .uint64, .usize].find? fun kind =>
    kind.ofNatName == name || kind.ofNatName true == name || kind.ofIntName == name ||
      kind.ofBitVecName == name

/-- The Surface C type of the result of the extern `name`: the type of the result kind
(`rowType`) of its header row (`Source.rowOf?`, the rows of `Contract.Rows.Table`) when it has
one, `uint8_t` for the names whose canonical name (`Source.canonical`) is a comparison of the
contract registry (`contractNames`), `lean_object*` for those whose canonical name has a `Nat`
or `Int` object result (`natObjectNames`), the type of the kind for those whose canonical name is the
`ofNat`, `ofInt` or `ofBitVec` extern of a kind (`ofNatKind?`), and `none` for every other name,
in particular for the other `Nat` externs. The names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.externType? (name : Name) : Option Surface.CType :=
  match Source.rowOf? name with
  | some row => some (CallResultType.rowType row.result)
  | none =>
    if Source.canonical name ∈ CallResultType.contractNames then some .uint8
    else if Source.canonical name ∈ CallResultType.natObjectNames then some .leanObjectPointer
    else (CallResultType.ofNatKind? (Source.canonical name)).map CallResultType.kindType

end ByteComparisons

/-- The extern type of a name with a header row is the type of the result kind of its row. -/
theorem CallResultType.externType?_of_rowOf? {name : Name} {row : Source.Row}
    (h : Source.rowOf? name = some row) :
    CallResultType.externType? name = some (CallResultType.rowType row.result) := by
  simp [CallResultType.externType?, h]

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Boolean check that no declaration of the module `P` is named `name` and that `type` has
the Surface C representation of the result of the extern `name`, which must have a result type
(`CallResultType.externType?`). The names are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`). -/
def CallResultType.checkExtern (P : List (Decl .impure)) (name : Name) (type : Expr) : Bool :=
  P.all (fun d => !(d.name == name)) &&
    match CallResultType.externType? name with
    | some surfaceType => decide (Direct.ofImpureType? type = some surfaceType)
    | none => false

end ByteComparisons

/-- The extern type of a name without a header row whose canonical name is a comparison of the
contract registry is `uint8_t`. -/
theorem CallResultType.externType?_of_contractNames {name : Name}
    (row : Source.rowOf? name = none)
    (contract : Source.canonical name ∈ CallResultType.contractNames) :
    CallResultType.externType? name = some .uint8 := by
  simp [CallResultType.externType?, row, contract]

/-- The extern type of a name without a header row whose canonical name has a `Nat` or `Int`
object result (`natObjectNames`) is `lean_object*`. -/
theorem CallResultType.externType?_of_natObjectNames {name : Name}
    (row : Source.rowOf? name = none)
    (contract : Source.canonical name ∉ CallResultType.contractNames)
    (natObject : Source.canonical name ∈ CallResultType.natObjectNames) :
    CallResultType.externType? name = some .leanObjectPointer := by
  simp [CallResultType.externType?, row, contract, natObject]

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The extern type of a name without a header row whose canonical name is an `ofNat` extern of
the kind `kind` (`Source.ScalarKind.ofNatName`, of either signedness) is the type of the kind. -/
theorem CallResultType.externType?_of_ofNatName {kind : Source.ScalarKind} {signed : Bool}
    {name : Name} (row : Source.rowOf? name = none)
    (named : Source.canonical name = kind.ofNatName signed) :
    CallResultType.externType? name = some (CallResultType.kindType kind) := by
  simp only [CallResultType.externType?, row, named]
  cases kind <;> cases signed <;> rfl

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The extern type of a name without a header row whose canonical name is the `ofInt` extern of
the kind `kind` (`Source.ScalarKind.ofIntName`) is the type of the kind. -/
theorem CallResultType.externType?_of_ofIntName {kind : Source.ScalarKind} {name : Name}
    (row : Source.rowOf? name = none) (named : Source.canonical name = kind.ofIntName) :
    CallResultType.externType? name = some (CallResultType.kindType kind) := by
  simp only [CallResultType.externType?, row, named]
  cases kind <;> rfl

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The extern type of a name without a header row whose canonical name is the `ofBitVec` extern
of the kind `kind` (`Source.ScalarKind.ofBitVecName`) is the type of the kind. -/
theorem CallResultType.externType?_of_ofBitVecName {kind : Source.ScalarKind} {name : Name}
    (row : Source.rowOf? name = none) (named : Source.canonical name = kind.ofBitVecName) :
    CallResultType.externType? name = some (CallResultType.kindType kind) := by
  simp only [CallResultType.externType?, row, named]
  cases kind <;> rfl

/-- `CallResultType.checkExtern` rejects every name without a header row (`Source.rowOf?`) whose
canonical name is neither a comparison of the contract registry (`contractNames`) nor an extern
with a `Nat` or `Int` object result (`natObjectNames`) nor an `ofNat` extern (`Source.Model.ofNatNames`)
nor an `ofInt` extern (`Source.Model.ofIntNames`) nor an `ofBitVec` extern
(`Source.Model.ofBitVecNames`), for every module `P` and type `type`. -/
theorem CallResultType.checkExtern_eq_false_of_rowOf? {P : List (Decl .impure)} {name : Name}
    (type : Expr) (row : Source.rowOf? name = none)
    (contract : Source.canonical name ∉
      CallResultType.contractNames ++ CallResultType.natObjectNames ++ Source.Model.ofNatNames ++
        Source.Model.ofIntNames ++ Source.Model.ofBitVecNames) :
    CallResultType.checkExtern P name type = false := by
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, not_or, not_or, not_or,
    not_or] at contract
  have ofNat : CallResultType.ofNatKind? (Source.canonical name) = none := by
    rw [CallResultType.ofNatKind?, EmitC.Utf8.Name.bytesBEq_eq, List.find?_eq_none]
    intro kind _ same
    rcases Bool.or_eq_true_iff.mp same with same | same
    · rcases Bool.or_eq_true_iff.mp same with same | same
      · rcases Bool.or_eq_true_iff.mp same with same | same <;>
          exact contract.1.1.2 (Source.ScalarKind.ofNatName_mem (beq_iff_eq.mp same))
      · exact contract.1.2 (Source.ScalarKind.ofIntName_mem (beq_iff_eq.mp same))
    · exact contract.2 (Source.ScalarKind.ofBitVecName_mem (beq_iff_eq.mp same))
  have none_eq : CallResultType.externType? name = none := by
    simp [CallResultType.externType?, row, contract.1.1.1.1, contract.1.1.1.2, ofNat]
  simp [CallResultType.checkExtern, none_eq]

attribute [local instance high] EmitC.Utf8.Name.bytesBEq in
/-- The result of a modeled extern step (`Source.Model.Prim`) of `name` has the generated type
`type` when `CallResultType.checkExtern P name type` holds. -/
theorem CallResultType.of_prim {P : List (Decl .impure)} {name : Name} {type : Expr}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (checked : CallResultType.checkExtern P name type = true)
    (step : Source.Model.Prim name arguments state finalState result) :
    GeneratedValueType result type := by
  rw [CallResultType.checkExtern, Bool.and_eq_true] at checked
  obtain ⟨-, typeChecked⟩ := checked
  split at typeChecked
  · rename_i surfaceType known
    have emitted : Direct.ofImpureType type = .ok surfaceType := by
      unfold Direct.ofImpureType
      rw [of_decide_eq_true typeChecked]
    clear typeChecked
    induction step with
    | cAlias named ne _ ih =>
        apply ih
        subst named
        obtain ⟨member, idem⟩ := Source.canonical_of_ne ne
        have rowName : Source.rowOf? _ = none := Source.rowOf?_eq_none_of_mem_externNames
          ((Source.eq_or_mem_of_canonical rfl).resolve_left ne)
        rw [CallResultType.externType?, rowName] at known
        rw [CallResultType.externType?, Source.rowOf?_eq_none_of_mem_externNames member, idem]
        exact known
    | row call =>
        obtain ⟨row, _, w, named, -, -, rfl⟩ := Source.Model.rowCall?_eq_some call
        rw [CallResultType.externType?_of_rowOf? named] at known
        cases known
        have native : ∀ (kind : Source.RowKind) (w : kind.Word),
            Direct.ofImpureType (kind.scalar w).impureType =
              .ok (CallResultType.rowType kind) := by
          intro kind w
          rcases kind with (_ | _ | _ | _ | _) | _ | _ <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission
          (emitted.trans (native row.result w).symm)
    | natDecEq _ _ | natDecLt _ _ | natDecLe _ _ | intDecEq _ _ | intDecLt _ _ | intDecLe _ _ =>
        -- the step's name is an extern of the table (by its index), so it has no header row, and it
        -- is its own canonical name (`Source.canonical_of_mem_heads`): no evaluation of
        -- `Source.rowOf?` or `Source.canonical` (`Name` equality against every row or table
        -- name)
        rw [CallResultType.externType?_of_contractNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        exact (GeneratedValueType.scalar _).ofSameEmission emitted
    | usizeToNat _ | uint64ToNat _ =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        exact .tagged _ _ emitted
    | uintToNat named _ =>
        rcases Source.ScalarKind.narrowToNat?_eq_some named with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rw [CallResultType.externType?_of_natObjectNames
            (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
            (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
            (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
          cases known
          exact .tagged _ _ emitted
    | intOfNat argument result =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        rcases result with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
        · rcases argument with ⟨-, rfl⟩ | ⟨-, _, _, rfl, -⟩
          · exact .tagged _ _ emitted
          · exact .heap _ _ emitted
        · exact .heap _ _ emitted
    | objTagNat _ =>
        rw [CallResultType.externType?_of_natObjectNames (by kernel_rfl) (by decide +kernel)
          (by decide +kernel)] at known
        cases known
        exact .tagged _ _ emitted
    | natAdd _ _ result | natSub _ _ result | natMul _ _ result =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        cases result
        · exact .tagged _ _ emitted
        · exact .heap _ _ emitted
    | @uintOfNat _ kind _ n signed named _ =>
        subst named
        have facts := Source.Model.ofNatNames_facts _ (Source.ScalarKind.ofNatName_mem
          (kind := kind) (signed := signed) rfl)
        rw [CallResultType.externType?_of_ofNatName
          (Source.rowOf?_eq_none_of_mem_externNames facts.1) facts.2.1] at known
        cases known
        have native : Direct.ofImpureType (kind.scalar (kind.ofNatWord n)).impureType =
            .ok (CallResultType.kindType kind) := by
          cases kind <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission (emitted.trans native.symm)
    | @intOfInt _ kind _ i named _ =>
        subst named
        have facts := Source.Model.ofIntNames_facts _ (Source.ScalarKind.ofIntName_mem
          (kind := kind) rfl)
        rw [CallResultType.externType?_of_ofIntName
          (Source.rowOf?_eq_none_of_mem_externNames facts.1) facts.2.1] at known
        cases known
        have native : Direct.ofImpureType (kind.scalar (kind.ofIntWord i)).impureType =
            .ok (CallResultType.kindType kind) := by
          cases kind <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission (emitted.trans native.symm)
    | @uintOfBitVec _ kind _ n named _ =>
        subst named
        have facts := Source.Model.ofBitVecNames_facts _ (Source.ScalarKind.ofBitVecName_mem
          (kind := kind) rfl)
        rw [CallResultType.externType?_of_ofBitVecName
          (Source.rowOf?_eq_none_of_mem_externNames facts.1) facts.2.1] at known
        cases known
        have native : Direct.ofImpureType (kind.scalar (kind.ofNatWord n)).impureType =
            .ok (CallResultType.kindType kind) := by
          cases kind <;> rfl
        exact (GeneratedValueType.scalar _).ofSameEmission (emitted.trans native.symm)
    | @intArith _ _ op _ vs _ _ _ _ result =>
        -- the facts of the table (`Source.Model.IntOp.facts`) and one `decide` over its names
        have outside : ∀ name ∈ Source.Model.IntOp.names, name ∉ CallResultType.contractNames := by
          decide +kernel
        have facts := Source.Model.IntOp.facts op
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames facts.1)
          (by rw [facts.2.1]; exact outside _ (Source.Model.IntOp.mem_names op))
          (by
            rw [facts.2.1]
            exact List.mem_append_left _
              (List.mem_append_right _ (Source.Model.IntOp.mem_names op)))]
          at known
        cases known
        unfold Source.Model.IntOp.Result at result
        split at result
        · obtain ⟨rfl, -⟩ := result
          exact .heap _ _ emitted
        · rcases result with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
          · exact .tagged _ _ emitted
          · exact .heap _ _ emitted
    | natDiv _ _ result | natLand _ _ result | natLor _ _ result | natXor _ _ result
    | natShiftRight _ _ _ result =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        cases result
        · exact .tagged _ _ emitted
        · exact .heap _ _ emitted
    | natMod _ _ result =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        unfold Source.Model.NatModResult at result
        split at result
        · obtain ⟨rfl, -⟩ := result
          exact .heap _ _ emitted
        · cases result
          · exact .tagged _ _ emitted
          · exact .heap _ _ emitted
    | intNatAbs _ _ result =>
        rw [CallResultType.externType?_of_natObjectNames
          (Source.rowOf?_eq_none_of_mem_externNames (by mem_by_index))
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; decide +kernel)
          (by rw [Source.canonical_of_mem_heads (by mem_by_index)]; mem_by_index)] at known
        cases known
        cases result
        · exact .tagged _ _ emitted
        · exact .heap _ _ emitted
  · cases typeChecked

/-- `CallResultType.checkExtern` is sound: when the calls of `name` in `primitives` are modeled
extern steps (`Source.Model.Prim`), every closed call of `name` in the module `P` over
`primitives` returns a value of the generated type `type`. -/
theorem CallResultType.of_checkExtern {P : List (Decl .impure)} {primitives : Runtime.Primitives}
    {name : Name} {type : Expr} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (checked : CallResultType.checkExtern P name type = true)
    (externCalls :
      ∀ arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result) :
    GeneratedValueType result type := by
  rcases Source.closedCall_cases call with primitive | ⟨d, member, named, -⟩
  · exact CallResultType.of_prim checked (externCalls _ _ _ _ primitive)
  · rw [CallResultType.checkExtern, Bool.and_eq_true] at checked
    have undeclared := List.all_eq_true.mp checked.1 d member
    simp [named] at undeclared

end CertiLean.CompCert.V318.Concrete.Runtime
