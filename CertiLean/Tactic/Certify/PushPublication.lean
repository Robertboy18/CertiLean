/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.PushStage
import CertiLean.Tactic.Certify.ArrayPersistent.PushCheck
import CertiLean.Tactic.Certify.Initializer

/-! # Generating a publication proof for a two-read array initializer

The caller supplies the initializer input and line readiness of a module member. All
tables, reads and assertions are checked on that same emitted program. The resulting
stage still requires actual earlier roots and the image of the array to be extended.
-/

namespace CertiLean.Tactic.Certify.Once

open Lean Meta Elab Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLean.EmitC
open ArrayCall.PersistentPush

private def pushTable (input : Closing.Input) (statics : List (Name × Clight.Ident))
    (onces : List (OnceTarget input.program)) : BodyModule input.program fun _ => none :=
  ⟨[], statics, onces⟩

/-- Discharge the two set membership checks by kernel reduction on the emitted names. -/
private theorem keyMem (name : Name) (keys : List Name) (ok : keys.contains name = true) :
    name ∈ keys := List.contains_iff_mem.mp ok

private def pushEquations (head : Expr) (args : Array Expr) (count : Nat) : MetaM (Array Expr) := do
  let mut args := args
  for _ in [:count] do
    args := args.push (← mkEqRefl (← nextBinder head args).appArg!)
  return args

private def pushReads (functions : Resolve.FunctionTable) (code : Code .impure)
    (init : Expr) : MetaM Expr := do
  let program := mkApp (mkConst ``Closing.Input.program) init
  let statics ← Statics.staticsExpr (Statics.staticReads functions code)
  let reads := codeReads functions code
  let onces ← mkListLit (mkApp (mkConst ``OnceTarget) program) (← reads.mapM (targetE init))
  return mkApp3 (mkConst ``pushTable) init statics onces

/-- Find the requested once read in the caller's leading lets, including the case
where a ground element is read before the already published array. -/
private def pushRead (functions : Resolve.FunctionTable) (input init : Expr)
    (name : Name) (code : Code .impure) (codeE : Expr) : MetaM Expr := do
  let .let _ tail := code | throwError "no leading object read of {name}"
  let some (d, next) ← letParts? codeE | throwError "expected a leading let"
  if let some read := onceRead? functions code then
    if read.name == name && read.once == OnceHeaderClight.onceName then
      return ← objectReadAt input d read (mkApp (mkConst ``Closing.Input.function) init)
  pushRead functions input init name tail next

private def pushBuilder (item array : Expr) (code : Expr) : MetaM Expr := do
  let some (first, next) ← letParts? code | throwError "expected an item read"
  let some (second, next) ← letParts? next | throwError "expected an array read"
  let (``Code.inc, #[_, _, n, check₁, _, next, _]) := (← Body.kernelWhnf next).getAppFnArgs
    | throwError "expected an item increment"
  let (``Code.inc, #[_, _, m, check₂, _, next, _]) := (← Body.kernelWhnf next).getAppFnArgs
    | throwError "expected an array increment"
  let some (ret, _) ← letParts? next | throwError "expected an array push"
  let head := mkConst ``Builder.make
  let args ← pushEquations head #[item, array, first, second, ret, n, m, check₁, check₂] 3
  return mkAppN head (args.push (← mkDecideProof (← nextBinder head args)))

private def checkPushForAll (init ready table item array builder : Expr) : MetaM Expr :=
  withLocalDeclD `runtime (mkConst ``Interface) fun runtime => do
    let head := mkConst ``Checked.ofChecks
    let args ← pushEquations head #[runtime, init, table, item, array, ready, builder] 5
    mkLambdaFVars #[runtime] (mkAppN head args)

/-- Check a publication at a caller’s read of a known generated array initializer.
Return the proof name and the combined kernel cost. The read and table remain available
for composing this stage with subsequent initializers. -/
def certifyPushStage (ns : Name) (evaluation : Evaluation) (input init ready : Expr)
    (caller initializer : Nat) : TermElabM (Name × Nat) := do
  let some body := WarmModule.codeAt evaluation caller | throwError "missing caller"
  let some code := WarmModule.codeAt evaluation initializer | throwError "missing initializer"
  let some defn := evaluation.definitions[initializer]? | throwError "missing definition"
  let .let d (.let e _) := code | throwError "expected two reads"
  let .fap item _ := d.value | throwError "expected an element"
  let .fap array _ := e.value | throwError "expected an array"
  let item := toExpr item
  let array := toExpr array
  let read := mkConst (ns ++ `read)
  let table := mkConst (ns ++ `table)
  let call ← pushRead evaluation.functions input init defn.declaration.name body
    (mkApp (mkConst ``Closing.Input.code) input)
  addDefinition read.constName (mkApp (mkConst ``Closing.Input.ObjectColdRead) input) call
    s!"The read of the once cell of `{defn.declaration.name}`."
  let tables ← pushReads evaluation.functions code init
  addDefinition table.constName (← inferType tables) tables
    s!"The static and once targets of `{defn.declaration.name}`."
  let codeE := mkApp (mkConst ``Closing.Input.code) init
  let shape := mkConst (ns ++ `builder)
  let source ← addTheorem shape.constName (mkApp3 (mkConst ``Builder) item array codeE)
    (← pushBuilder item array codeE) "The source code of the persistent push builder."
  let checked ← checkPushForAll init ready table item array shape
  let head := mkConst ``Closing.Pack.PushStage.of_checked
  let args ← pushEquations head #[input, read, init, table, item, array] 3
  let mut args := args ++ #[shape, checked]
  for name in [item, array] do
    let goal ← nextBinder head args
    let some keys := goal.getAppArgs[3]? | throwError "expected table membership"
    args := args.push (mkApp3 (mkConst ``keyMem) name keys (← mkEqRefl (mkConst ``Bool.true)))
  let ty := mkAppN (mkConst ``Closing.Pack.PushStage) #[input, init, read, table, item, array]
  let proof := ns ++ `stage
  let stage ← addTheorem proof ty (mkAppN head args)
    s!"The copying push of `{defn.declaration.name}` runs and publishes a reusable array."
  return (proof, source.heartbeats + stage.heartbeats)

end CertiLean.Tactic.Certify.Once
