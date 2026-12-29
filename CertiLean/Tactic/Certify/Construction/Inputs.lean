/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.FieldLayout
public import CertiLean.Tactic.Certify.ObjectIndexRoute

/-! # Input fields shared by several constructor operands

A path names a slot of an entry argument. Related paths use the same
input object. Unobserved siblings are arbitrary buildable trees.
-/

public meta section
namespace CertiLean.Tactic.Certify.Construction
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

/-- Produce typed scalar slots without changing the indices of object
parameters. Each entry is checked against the recorded C signature. -/
def signature (ns : Name) (params : Array (Param .impure)) (xs : Array Expr) :
    TermElabM (Expr × Expr) := do
  let ty := mkConst ``CertiLean.Runtime.Scalar
  let mut slots := []
  let mut proof ← `(Mixed.Matches.nil)
  for i in (Array.range params.size).reverse do
    let p := params[i]!
    if EmitC.Direct.isObjectType p.type then
      slots := mkApp (mkConst ``Option.none [.zero]) ty :: slots
      if p.type.isVoid then proof ← `(Mixed.Matches.erased rfl rfl $proof)
      else proof ← `(Mixed.Matches.pointer rfl rfl $proof)
    else
      let x := xs[i]!
      let some scalar ← LeanScalar.ofType? (← inferType x) | throwError "unrecognized scalar argument"
      unless scalar.fitsImpure p.type do throwError "scalar type mismatch"
      let encoded := scalar.encode x
      slots := (← mkAppM ``Option.some #[encoded]) :: slots
      proof ← `(Mixed.Matches.scalar $(← Term.exprToSyntax encoded) rfl rfl $proof)
  let mask ← mkListLit (mkApp (mkConst ``Option [.zero]) ty) slots
  let expected := mkApp2 (mkConst ``Mixed.signature) (mkConst (ns ++ `input)) mask
  return (mask, ← elabClosed (ns ++ `total) proof expected)

/-- A projection chain starting from one entry parameter. -/
structure Path where
  index : Nat
  slots : List Nat := []
deriving BEq

/-- Select the Lean field by the slot it occupies, accounting for erased
proof fields and the compiler's separation of object and scalar fields. -/
def objectSlot (ctor : Name) (slot : Nat) : MetaM (CtorInfo × Nat) := do
  let layout ← getCtorLayout ctor
  for field in layout.fieldInfo, j in [:layout.fieldInfo.size] do
    if let .object k _ := field then
      if slot == k && slot < layout.ctorInfo.size then return (layout.ctorInfo, j)
  throwError "{ctor} has no object slot {slot}"

/-- A computed-field implementation prepends its extra fields to the
source fields. Use its actual scalar counts only after checking that each
stored source object still occupies exactly its original slot. A computed
object field or a change in object ordering needs a separate decoder. -/
def inputLayout (ctor : Name) : MetaM CtorInfo := do
  let source ← getCtorLayout ctor
  unless Compiler.getImplementedBy? (← getEnv) ctor == some (ctor ++ `_override) do
    return source.ctorInfo
  let original ← getConstInfoCtor ctor
  let impl ← getConstInfoCtor (ctor ++ `_impl)
  let target ← getCtorLayout impl.name
  unless impl.induct == original.induct ++ `_impl && impl.cidx == original.cidx &&
      original.numParams == impl.numParams && original.numFields <= impl.numFields &&
      source.ctorInfo.size == target.ctorInfo.size do
    throwError "incompatible computed fields of {ctor}"
  let extra := impl.numFields - original.numFields
  for field in source.fieldInfo, j in [:source.fieldInfo.size] do
    if let .object k _ := field then
      let some (.object i _) := target.fieldInfo[extra + j]?
        | throwError "missing runtime object field of {ctor}"
      unless i == k do throwError "shifted object slots in {ctor}"
  return target.ctorInfo

/-- Identify the stored objects of a single constructor. Scalar data
is handled separately in the top-level argument layout. -/
private partial def children (value : Expr) : MetaM (CtorInfo × Array Expr) := do
  let t ← whnf (← inferType value)
  let some n := t.getAppFn.constName? | throwError "expected a structure"
  let ty ← getConstInfoInduct n
  let [ctor] := ty.ctors | throwError "the constructor tag is not known"
  let outer ← hasTrivialStructure? n
  if let some wrap := outer <|> (← hasTrivialImpureStructure? n) then
    return ← children (mkProj n wrap.fieldIdx value)
  let info ← inputLayout ctor
  if info.isScalar then throwError "projection from a scalar constructor"
  let xs ← (Array.range info.size).mapM fun i => do
    return mkProj n (← objectSlot ctor i).2 value
  return (info, xs)

/-- Combine the actual child images, with a local layout check. -/
private def parent (info : CtorInfo) (children : Array Expr) : MetaM Expr := do
  let roots ← mkListLit (mkConst ``RootImage) children.toList
  let tag := mkRawNatLit info.cidx
  let shape := mkApp2 (mkConst ``Image.treeInfo) tag (mkRawNatLit children.size)
  let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, shape]
  let ok ← mkDecideProof (← unfoldDefinition ready)
  return mkApp3 (mkConst ``Dispatch.parentRoot) tag roots ok

/-- A representation for one selected value. An unchecked retain requires
an allocated constructor, checked at the image used for that slot. -/
abbrev RepresentField :=
  Name → Expr → Bool → (Expr → TermElabM Expr) → TermElabM Expr

/-- The actual fields and tag of a known constructor in a case split. -/
structure Alternative where
  index : Nat
  info : CtorInfo
  fields : Array Expr

/-- Extract the argument fields in their runtime order. -/
def alternative (index : Nat) (ctor : Name) (xs : Array Expr) : MetaM Alternative := do
  let info ← inputLayout ctor
  let fields ← (Array.range info.size).mapM fun i => do
    return xs[(← objectSlot ctor i).2]!
  return { index, info, fields }

/-- Some entries expose the header and object fields of a record with
unboxed fields. In this case every root uses the field layout. -/
def needsViews (xs : Array Expr) (paths : List Path)
    (known? : Option Alternative := none) : MetaM Bool := do
  let mixed (info : CtorInfo) := info.usize != 0 || info.ssize != 0
  if known?.any (fun alt => mixed alt.info) then return true
  for path in paths do
    if path.slots.isEmpty || known?.any (·.index == path.index) then continue
    if mixed (← children xs[path.index]!).1 then return true
  return false

/-- A mixed root stores the complete runtime layout. Its scalar slots
can neither be used as objects nor contribute to the result decoder. -/
private def record (c : CtorInfo) (children : Array Expr) : MetaM Expr := do
  let roots ← mkListLit (mkConst ``RootImage) children.toList
  let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name)
    (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
  let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
  let ok ← mkDecideProof (← unfoldDefinition ready)
  return mkApp4 (mkConst ``FieldLayout.Root.record) info roots ok (← mkEqRefl (mkRawNatLit c.size))

private def full (views : Bool) (x : Expr) : Expr :=
  if views then mkApp (mkConst ``FieldLayout.Root.full) x else x

/-- Keep the paths entering the selected field, removing that field
from each path. Use this for result operands and branch choices alike. -/
private def belowSlot {α : Type} (j : Nat) (items : List (α × List Nat)) : List (α × List Nat) :=
  items.filterMap fun (x, slots) => do
    let i :: tail := slots | none
    guard (i == j)
    return (x, tail)

/-- Group sibling paths before introducing the leaf representations.
Identical paths introduce just one representation. -/
private partial def withRoot (represent : RepresentField) (heap : List Path) (views : Bool)
    (name : Name) (value : Expr) (paths : List (Path × List Nat))
    (choices : List (Alternative × List Nat))
    (k : List (Path × Expr) → Expr → TermElabM Expr) : TermElabM Expr := do
  if paths.isEmpty && choices.isEmpty then
    return ← withLocalDeclD name (mkConst ``RootImage) fun v => do
      mkLambdaFVars #[v] (← k [] (full views v))
  if let some (path, _) := paths.find? (·.2.isEmpty) then
    unless paths.all (·.2.isEmpty) && choices.isEmpty do throwError "overlapping parent and leaf"
    return ← represent name value (heap.contains path) fun v => do
      k [(path, v)] (full views (← mkAppM ``ObjectArgument.root #[v]))
  let known? := choices.findSome? fun (alt, path) => if path.isEmpty then some alt else none
  let (info, xs) ← if let some alt := known? then pure (alt.info, alt.fields) else children value
  if info.isScalar then
    unless paths.isEmpty && choices.all (·.2.isEmpty) do
      throwError "projection from a scalar constructor"
    let tag := mkRawNatLit info.cidx
    let bound := mkApp (mkConst ``Runtime.smallNatBound) (mkConst ``RuntimeLimits.lean64)
    let small ← mkDecideProof (← mkAppM ``LT.lt #[tag, bound])
    return ← k [] (full views (mkApp2 (mkConst ``Dispatch.taggedRoot) tag small))
  let rec visit (j : Nat) (fields : List (Path × Expr)) (roots : Array Expr) : TermElabM Expr := do
    if h : j < xs.size then
      withRoot represent heap false (name.appendAfter s!"_{j}") xs[j] (belowSlot j paths)
          (belowSlot j choices) fun more root =>
        visit (j + 1) (more ++ fields) (roots.push root)
    else if info.usize == 0 && info.ssize == 0 then k fields (full views (← parent info roots))
    else if views then k fields (← record info roots)
    else throwError "nested mixed record"
  visit 0 [] #[]

/-- Support switches on a root and on its descendants. Even when a
branch returns a constant, the path selecting it must still be present. -/
def withCases (represent : RepresentField) (params : Array (Param .impure)) (xs : Array Expr)
    (paths heap : List Path) (choices : List (Alternative × List Nat))
    (k : List (Path × Expr) → Array Expr → TermElabM Expr) (views := false) : TermElabM Expr := do
  let rec visit (i : Nat) (fields : List (Path × Expr)) (roots : Array Expr) : TermElabM Expr := do
    if h : i < params.size then
      if params[i].type.isConstOf ``lcErased || params[i].type.isVoid ||
          !EmitC.Direct.isObjectType params[i].type then
        visit (i + 1) fields (roots.push (full views (mkConst ``erasedRoot)))
      else
        let selected := (paths ++ heap).filterMap fun p =>
          if p.index == i then some (p, p.slots) else none
        let here := choices.filter (·.1.index == i)
        withRoot represent heap views (Name.mkSimple s!"rep{i}") xs[i]! selected here fun more root =>
          visit (i + 1) (more ++ fields) (roots.push root)
    else k fields roots
  visit 0 [] #[]

/-- Use actual parameter slots for both the entry and any helper.
Erased parameters still contribute to the arity check. -/
def withInputs (represent : RepresentField) (params : Array (Param .impure)) (xs : Array Expr)
    (paths heap : List Path) (k : List (Path × Expr) → Array Expr → TermElabM Expr)
    (known? : Option Alternative := none) (views := false) : TermElabM Expr :=
  withCases represent params xs paths heap (known?.toList.map fun alt => (alt, [])) k views

end CertiLean.Tactic.Certify.Construction
