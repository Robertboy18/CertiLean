/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Source.Claim.ForeignCall
public meta import Lean.Compiler.IR.CompilerM
public meta import Lean.Compiler.LCNF.ToImpureType

public import CertiLean.Source.Claim.ForeignCall
public import Lean.Compiler.IR.CompilerM
public import Lean.Compiler.LCNF
public import Std.Internal.UV
public import Std.Net
public import Std.Sync
public import Std.Time.DateTime.Timestamp

/-! # Rows of foreign calls from their extern declarations

`foreign_calls% [f, g, ...]` is the list of the rows (`ForeignCall`) of the Lean constants `f`, `g`,
.... Nothing of a row is written by hand:

* the C name is that of the `extern` attribute;
* each parameter is read as the compiler passes it: erased, an unboxed scalar, a borrowed or an owned
  object. For recursive borrowed data, each read witnesses the shape of the actual finite tree.
  An owned parameter of an opaque type is an error, since no rule here releases one;
* the shape of a type follows the constructor layouts of the compiler (`getCtorLayout`): the fields
  that are objects, the width and the bound of each scalar field, and the constructors without fields;
* a function whose result is a task starts it: it gives its owned objects to the task, except the priority,
  a number that it releases (`lean_task_prio_of_nat`, lean.h:1617). A task is a whole result and no part of one.
  The task manager keeps a task that an action of `BaseIO` starts and no other one (the argument
  `keep_alive`: io.cpp:1622, 1636, 1644 and lean.h:1626, 1631, 1634);
* a promise is a whole result too, except one of the event loop, whose functions have the names `lean_uv_...`. They
  return a promise inside the result of an action that can fail, and its count is atomic (`mk_mt_promise`,
  uv/util.h:76). An object that such a function owns goes to the event loop, or the function releases it
  (`ForeignParam.sent`).

An opaque type of a C object with a finalizer is in `handleTypes`, the one hand-written part. It says
whether the runtime gives a new object of the type an atomic count. A type with no shape is an error, so
a row is never a guess.
-/

@[expose] public meta section

namespace CertiLean.Source.Model.Foreign

open Lean Meta

deriving instance ToExpr for ScalarKind

/-- The opaque types whose objects are external objects of the runtime, and whether a new one has an
atomic count: `lean_mark_mt` runs on a new handle of the event loop (uv/tcp.cpp:93, uv/udp.cpp:77,
uv/timer.cpp:110, uv/signal.cpp:149), and not on a file (io.cpp:115) or on a lock (mutex.cpp:26, 55, 86,
115). The finalizers of a file and of the locks give back only what the class allocated
(`CertiLean.Runtime.PlainClass`), those of the event loop may release Lean objects. -/
def handleTypes : List (Name × Bool) :=
  [(``IO.FS.Handle, false), (``Std.BaseMutex, false), (``Std.Condvar, false),
    (``Std.BaseRecursiveMutex, false), (``Std.BaseSharedMutex, false),
    (``Std.Internal.UV.TCP.Socket, true), (``Std.Internal.UV.UDP.Socket, true),
    (``Std.Internal.UV.Timer, true), (``Std.Internal.UV.Signal, true)]

/-- The types whose shape has a name, which the rows then share. -/
def namedShapes : List (Name × Name) := [(``IO.Error, `CertiLean.Source.Model.Shape.ioError)]

/-- The term of a list of terms of the type `type`. -/
def listExpr (type : Name) (terms : List Expr) : Expr :=
  terms.foldr (mkApp3 (mkConst ``List.cons [0]) (mkConst type)) (mkApp (mkConst ``List.nil [0]) (mkConst type))

/-- The kind and the bound of a type that the compiler leaves unboxed. An inductive type of more than
one constructor, all without fields, is a `uint8_t`. -/
def scalarOf? (type : Expr) : MetaM (Option (ScalarKind × Nat)) := do
  let .const name _ := type.getAppFn | return none
  match name with
  | ``UInt8 => return some (.uint8, 2 ^ 8)
  | ``UInt16 => return some (.uint16, 2 ^ 16)
  | ``UInt32 => return some (.uint32, 2 ^ 32)
  | ``UInt64 => return some (.uint64, 2 ^ 64)
  | ``USize => return some (.usize, 2 ^ 64)
  | _ =>
    let some (.inductInfo info) := (← getEnv).find? name | return none
    let count := info.ctors.length
    unless 1 < count && count ≤ 256 do return none
    for ctor in info.ctors do
      let layout ← Compiler.LCNF.getCtorLayout ctor
      unless layout.fieldInfo.all fun | .erased | .void => true | _ => false do return none
    return some (.uint8, count)

/-- The types of the fields of a constructor at the parameters `params`. -/
def fieldTypes (ctor : Name) (levels : List Level) (params : Array Expr) : MetaM (Array Expr) := do
  let type ← instantiateForall (← instantiateTypeLevelParams (← getConstVal ctor) levels) params
  forallTelescopeReducing type fun fields _ => fields.mapM fun field => do
    instantiateMVars (← inferType field)

/-- A type without its definitions and its structures of one relevant field, which the compiler
represents by that field. -/
partial def core (type : Expr) : MetaM Expr := do
  let type ← whnfCore type
  let .const name levels := type.getAppFn | throwError "no shape for the type{indentExpr type}"
  if (handleTypes.lookup name).isSome || (namedShapes.lookup name).isSome ||
    name ∈ [``Nat, ``Int, ``String, ``ByteArray, ``Array, ``Vector, ``Task, ``IO.Promise] then return type
  let some (.inductInfo info) := (← getEnv).find? name
    | let some type ← unfoldDefinition? type | throwError "no shape for the type{indentExpr type}"
      core type
  let some trivial ← Compiler.LCNF.hasTrivialStructure? name | return type
  core (← fieldTypes trivial.ctorName levels type.getAppArgs[:info.numParams])[trivial.fieldIdx]!

/-- The term of the shape of the objects of a type. A scalar of the type is boxed there: a 64-bit word
in an object of its own (`lean_box_uint64`, `lean_box_usize`), a smaller one in the pointer. A promise is a part
of the answer only of a function of the event loop (`loop`). -/
partial def shapeOf (type : Expr) (loop : Bool := false) (seen : List Name := []) : MetaM Expr := do
  let type ← core type
  let .const name levels := type.getAppFn | throwError "no shape for the type{indentExpr type}"
  let args := type.getAppArgs
  if let some shared := handleTypes.lookup name then
    return mkApp (mkConst ``Shape.external) (toExpr shared)
  if let some shape := namedShapes.lookup name then
    if (← getEnv).contains shape then return mkConst shape
  if loop && name = ``IO.Promise then return mkApp (mkConst ``Shape.promise) (toExpr true)
  if name = ``Task || name = ``IO.Promise then throwError "no shape for the type{indentExpr type}"
  if let some (_, count) ← scalarOf? type then
    return if count = 2 ^ 64 then node 0 [] [(8, count)] else mkApp (mkConst ``Shape.small) (toExpr count)
  match name, args with
  | ``Nat, _ => return mkConst ``Shape.natural
  | ``Int, _ => return mkConst ``Shape.integer
  | ``String, _ => return mkConst ``Shape.text
  | ``ByteArray, _ => return mkConst ``Shape.bytes
  | ``Array, #[element] => return array none (← shapeOf element loop seen)
  | ``Vector, #[element, length] =>
    let some length ← (evalNat length).run | throwError "no numeral for the length{indentExpr length}"
    return array (some length) (← shapeOf element loop seen)
  | _, _ =>
    if seen.contains name then throwError "no shape for the recursive type{indentExpr type}"
    let some (.inductInfo info) := (← getEnv).find? name | throwError "no shape for the type{indentExpr type}"
    let ctors ← info.ctors.toArray.mapIdxM fun tag ctor => do
      let layout ← Compiler.LCNF.getCtorLayout ctor
      let types ← fieldTypes ctor levels args[:info.numParams]
      let mut objects := #[]
      let mut scalars := #[]
      for field in layout.fieldInfo, type in types do
        match field with
        | .erased | .void => pure ()
        | .object index _ => objects := objects.push (index, ← shapeOf type loop (name :: seen))
        | .scalar width offset _ =>
          let some (_, count) ← scalarOf? (← core type) | throwError "no bound for the scalar field{indentExpr type}"
          scalars := scalars.push (offset, width, count)
        | _ => throwError "no shape for a field of {ctor}"
      if objects.isEmpty && scalars.isEmpty then
        return mkApp (mkConst ``Shape.nullary) (toExpr tag)
      return node tag ((objects.qsort (·.1 < ·.1)).toList.map (·.2)) ((scalars.qsort (·.1 < ·.1)).toList.map (·.2))
    let some last := ctors.back? | throwError "the type is empty{indentExpr type}"
    return ctors.pop.foldr (mkApp2 (mkConst ``Shape.either)) last
where
  node (tag : Nat) (fields : List Expr) (scalars : List (Nat × Nat)) : Expr :=
    mkApp3 (mkConst ``Shape.node) (toExpr tag) (listExpr ``Shape fields) (toExpr scalars)
  array (length : Option Nat) (element : Expr) : Expr :=
    mkApp2 (mkConst ``Shape.array) (toExpr length) element

/-- The term of the shape of a result, unboxed when the compiler returns it so, of an `action` or of a
pure function, and of the event `loop` or not. -/
def resultShape (type : Expr) (action loop : Bool) : MetaM Expr := do
  let whole ← core type
  if let some (kind, count) ← scalarOf? whole then
    return mkApp2 (mkConst ``Shape.scalar) (toExpr kind) (toExpr count)
  if whole.isAppOf ``Task then return mkApp (mkConst ``Shape.task) (toExpr action)
  if whole.isAppOf ``IO.Promise then return mkApp (mkConst ``Shape.promise) (toExpr loop)
  shapeOf type loop

/-- Read the actual root layouts, including computed fields. Lean compiles
these fields into the companion inductive (`Lean.Elab.ComputedFields`).
The tree representation has no native-size section, so decline it explicitly. -/
def borrowedData (info : InductiveVal) : MetaM Expr := do
  let env ← getEnv
  let layouts ← info.ctors.mapM fun ctor => do
    let ctor ← match Compiler.getImplementedBy? env ctor with
      | none => pure ctor
      | some fn => do
        let impl := ctor ++ `_impl
        unless fn == ctor ++ `_override && (← getConstInfoCtor impl).induct == info.name ++ `_impl do
          throwError "unknown constructor implementation {fn} for {ctor}"
        pure impl
    let layout := (← Compiler.LCNF.getCtorLayout ctor).ctorInfo
    unless layout.usize == 0 do throwError "native-size field in {ctor}"
    return (layout.size, layout.ssize)
  return mkApp (mkConst ``ForeignParam.borrowedData) (toExpr layouts)

/-- **The term of the row of an extern constant.** The result of an action in `ST` is the value itself:
the compiler drops the state from `ST.Out`. -/
def rowOf (name : Name) : MetaM Expr := do
  let env ← getEnv
  let some symbol := getExternNameFor env `c name | throwError "no C function for {name}"
  let some (.extern _ params result _) := IR.findEnvDecl env name
    | throwError "no extern declaration in the compiled code of {name}"
  forallTelescopeReducing (← getConstInfo name).type fun args type => do
    unless args.size = params.size do
      throwError "{name} has {args.size} parameters and not {params.size}"
    let type ← whnfCore type
    let action := type.isAppOfArity ``ST.Out 2
    let loop := symbol.startsWith "lean_uv_"
    let shape ← resultShape (if action then type.appArg! else type) action loop
    let read ← args.zip params |>.mapM fun (arg, param) => do
      let type ← inferType arg
      if param.ty matches .erased | .void then return mkConst ``ForeignParam.erased
      if param.ty.isScalar then
        let some (kind, count) ← scalarOf? (← core type) | throwError "no scalar kind for{indentExpr type}"
        return mkApp2 (mkConst ``ForeignParam.scalar) (toExpr kind) (toExpr count)
      if shape.isAppOf ``Shape.task && !param.borrow && !(← whnf type).isConstOf ``Nat then
        return mkConst ``ForeignParam.given
      if param.borrow && (← core type).isAppOf ``Task then return mkConst ``ForeignParam.task
      if loop && !param.borrow && (shape.find? (·.isAppOf ``Shape.promise)).isSome then
        return mkApp (mkConst ``ForeignParam.sent) (← shapeOf type)
      if let some shared := handleTypes.lookup (← core type).getAppFn.constName then
        unless param.borrow do
          throwError "{name} takes an external object that it owns{indentExpr type}"
        return mkApp (mkConst ``ForeignParam.handle) (toExpr shared)
      if param.borrow then
        let root := (← core type).getAppFn.constName
        if let some (.inductInfo info) := env.find? root then
          if info.isRec && root ∉ [``Nat, ``Int, ``String, ``ByteArray, ``Array, ``Vector] &&
              (namedShapes.lookup root).isNone then
            return ← borrowedData info
      return mkApp (mkConst (if param.borrow then ``ForeignParam.borrowed else ``ForeignParam.owned))
        (← shapeOf type)
    unless shape.isAppOf ``Shape.scalar = result.isScalar do
      throwError "the shape of the result of {name} is not that of the compiled type {result}"
    return mkApp4 (mkConst ``ForeignCall.mk) (toExpr name) (toExpr symbol)
      (listExpr ``ForeignParam read.toList) shape

/-- `foreign_shape% t` is the shape of the objects of the type `t`. -/
syntax (name := foreignShape) "foreign_shape% " term : term

@[term_elab foreignShape] def elabForeignShape : Elab.Term.TermElab := fun stx _ => do
  shapeOf (← Elab.Term.elabType stx[1])

/-- `foreign_calls% [f, g, ...]` is the list of the rows of the extern constants `f`, `g`, .... -/
syntax (name := foreignCalls) "foreign_calls% " "[" ident,* "]" : term

@[term_elab foreignCalls] def elabForeignCalls : Elab.Term.TermElab := fun stx _ => do
  let rows ← stx[2].getSepArgs.mapM fun name =>
    withRef name do rowOf (← Elab.realizeGlobalConstNoOverloadWithInfo name)
  return listExpr ``ForeignCall rows.toList

end CertiLean.Source.Model.Foreign
