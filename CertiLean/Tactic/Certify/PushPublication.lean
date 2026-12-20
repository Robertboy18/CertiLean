/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.PushStage
import CertiLean.Tactic.Certify.ArrayPersistent.PushCheck
import CertiLean.Tactic.Certify.Initializer
import CertiLean.Tactic.Certify.PublicationInputs
import CertiLean.Tactic.Certify.PublicationPath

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

/-- An already checked initializer and its immediate caller in the same evaluation.
The caller supplies the read of the once cell being published. -/
structure PushJob where
  ns : Name
  input : Expr
  init : Expr
  ready : Expr
  caller : Nat
  initializer : Nat

/-- Keep each expensive reduction of the program shared between the slot, table
and call checks. Projection of the result still gives the original claim. -/
private structure Bundle (input init : Closing.Input) (item array : Name) where
  read : input.ObjectColdRead
  table : ArrayCall.PersistentPush.Table init.program
  builder : Builder item array init.code
  stage : Closing.Pack.PushStage input init read table item array

private structure Pending where
  job : PushJob
  item : Expr
  array : Expr
  type : Expr
  term : Expr

private def prepare (evaluation : Evaluation) (job : PushJob) : TermElabM Pending := do
  let ⟨_, input, init, ready, caller, initializer⟩ := job
  let some body := WarmModule.codeAt evaluation caller | throwError "missing caller"
  let some code := WarmModule.codeAt evaluation initializer | throwError "missing initializer"
  let some defn := evaluation.definitions[initializer]? | throwError "missing definition"
  let .let d (.let e _) := code | throwError "expected two reads"
  let .fap item _ := d.value | throwError "expected an element"
  let .fap array _ := e.value | throwError "expected an array"
  let item := toExpr item
  let array := toExpr array
  let read ← pushRead evaluation.functions input init defn.declaration.name body
    (mkApp (mkConst ``Closing.Input.code) input)
  let table ← pushReads evaluation.functions code init
  let codeE := mkApp (mkConst ``Closing.Input.code) init
  let shape ← pushBuilder item array codeE
  let checked ← checkPushForAll init ready table item array shape
  let head := mkConst ``Closing.Pack.PushStage.of_checked
  let args ← pushEquations head #[input, read, init, table, item, array] 3
  let mut args := args ++ #[shape, checked]
  for name in [item, array] do
    let goal ← nextBinder head args
    let some keys := goal.getAppArgs[3]? | throwError "expected table membership"
    args := args.push (mkApp3 (mkConst ``keyMem) name keys (← mkEqRefl (mkConst ``Bool.true)))
  let keys := #[input, init, item, array]
  let type := mkAppN (mkConst ``Bundle) keys
  let term := mkAppN (mkConst ``Bundle.mk) (keys ++ #[read, table, shape, mkAppN head args])
  return ⟨job, item, array, type, term⟩

private def exportStage (p : Pending) (bundle : Expr) : TermElabM Name := do
  let ⟨⟨ns, input, init, _, _, _⟩, item, array, _, _⟩ := p
  let field := fun name => mkAppN (mkConst name) #[input, init, item, array, bundle]
  for (key, projection, doc) in [
      (`read, ``Bundle.read, "The consuming function’s once read."),
      (`table, ``Bundle.table, "The initializer’s static and once targets.")] do
    let term := field projection
    addDefinition (ns ++ key) (← inferType term) term doc
  let code := mkApp (mkConst ``Closing.Input.code) init
  let _ ← addTheorem (ns ++ `builder) (mkApp3 (mkConst ``Builder) item array code)
    (field ``Bundle.builder) "The source code of the persistent push builder."
  let ty := mkAppN (mkConst ``Closing.Pack.PushStage)
    #[input, init, mkConst (ns ++ `read), mkConst (ns ++ `table), item, array]
  let _ ← addTheorem (ns ++ `stage) ty (field ``Bundle.stage)
    "The copying push runs and publishes a reusable array."
  return ns ++ `stage

/-- Construct each push using its readiness proof, then check it in the
same batch as the constructor reads. Return those reads in caller order. -/
def certifyStageInputs (batch : Name) (evaluation : Evaluation) (jobs : Array PushJob)
    (ready : Array PublicationFact) (reads : Array (Expr × Expr)) : TermElabM (Array Expr) := do
  let stages ← jobs.mapM (prepare evaluation)
  let (objects, bundles) ← checkStageInputs batch ready reads (stages.map fun p => (p.type, p.term))
  for stage in stages, bundle in bundles do
    let _ ← exportStage stage bundle
  return objects

/-- Check one push in isolation, with the same theorem names as a batch. -/
def certifyPushStage (ns : Name) (evaluation : Evaluation) (input init ready : Expr)
    (caller initializer : Nat) : TermElabM (Name × Nat) := do
  let (name, cost) ← withHeartbeats do
    let stage ← prepare evaluation ⟨ns, input, init, ready, caller, initializer⟩
    let key := ns ++ `pushCertificates
    addDefinition key stage.type stage.term "The checked array initializer."
    exportStage stage (mkConst key)
  return (name, cost / 1000)

end CertiLean.Tactic.Certify.Once
