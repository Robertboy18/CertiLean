/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Cached.StorageRead
public import CertiLean.Tactic.Certify.Counted.Route
public import CertiLean.Tactic.Certify.Cached.Shape
public import CertiLean.Tactic.Certify.Initializer

/-! # Checked initialization of source-level object getters -/

public meta section

namespace CertiLean.Tactic.Certify.CachedRoute

open Lean Meta Elab Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EndToEnd CertiLean.EndToEnd.Cached
open CertiLean.EmitC

/-- Extract the initializer from the checked file and verify the entire read. -/
def addRead (ns : Name) (functions : Resolve.FunctionTable) (code : Code .impure) :
    MetaM Expr := do
  let input := mkConst (ns ++ `input)
  let some (read, decl, _, _) ← Once.headObjectRead? functions code (mkConst (ns ++ `code))
    | throwError "expected an object once read"
  let some (_, index) := (← Place.placesOf input [read.initName]).head?
    | throwError "no initializer definition for {read.name}"
  let init := mkApp2 (mkConst ``initializerAt?) input (toExpr index)
  let (``Option.some, #[_, fn]) := (← Body.kernelWhnf init).getAppFnArgs
    | throwError "the initializer of {read.name} is not an internal function"
  let witness ← Once.objectReadAt input decl read fn
  let key := ns ++ `cached_read
  addDefinition key (← inferType witness) witness
    s!"The checked read of the object cell of `{read.name}` in this file."
  return mkConst key

/-- The label, local, destination, optional skip, initializer parameters and
the exact return statement are compared against the entire compiled body. -/
def getter (ns : Name) (read : Expr) : MetaM Expr := do
  let shape := mkApp (mkConst ``shape?) (mkConst (ns ++ `function))
  let (``Option.some, #[_, candidate]) := (← Body.kernelWhnf shape).getAppFnArgs
    | throwError "no candidate getter"
  let (``Shape.mk, parts) := (← Body.kernelWhnf candidate).getAppFnArgs
    | throwError "expected the parts of a getter"
  let head := mkConst ``Getter.mk
  let mut args := #[mkConst (ns ++ `input), read] ++ parts
  for _ in [:5] do
    args := args.push (← Place.evaluatedE (← Once.nextBinder head args))
  return mkAppN head args

/-- Use the same checked evaluation and the same members that established
the initializer replay. The kernel checks the input at the inline header. -/
private def reader (f original : Name) (recording : Recording) : MetaM Module.Context := do
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | throwError "the inline-closure header of {f} cannot be evaluated"
  let .ok members := CountedRoute.candidate f recording evaluation []
    | throwError "no counted module for {f}"
  let evaluated := original ++ `evaluation
  let (bits, same) ← Quote.unquoteSourceIdentifiers (← getConstInfo evaluated).value!
  return { f, evaluation, members, recordE := mkConst (original ++ `record)
           evaluationE := mkConst evaluated, validE := mkConst (original ++ `valid)
           checksE := mkConst (original ++ `checks), evaluationBits := bits, evaluationBitsEq := same }

/-- Combine exact decoding with the actual stores in the same Clight file.
Keep the initializer runtime and every allowed foreign response visible. -/
def startup (hooks : Module.Hooks) (spec : Name) (recording : Recording)
    (functions : Resolve.FunctionTable) (code : Code .impure) : TermElabM Unit := do
  let ns := spec ++ `certified
  let original := if (← getEnv).contains (ns ++ `again.initializer_runs) then ns ++ `again else ns
  let linked := ns ++ `stored
  let context ← reader spec original recording
  CountedRoute.readableStartup hooks context recording original linked
  let input := mkConst (linked ++ `input)
  let read ← addRead linked functions code
  let body ← getter linked read
  let ready := linked ++ `cached_ready
  Answers.scopeOf ready do
    let runs ← Answers.constE ready
    let ok ← Answers.constE (ns ++ `cached_readback)
    let same ← mkEqRefl (mkApp2 (mkConst ``Closing.Input.ObjectColdRead.name) input read)
    let proof ← mkAppM' (mkApp2 (mkConst ``Initialized.of_runs) input read) #[ok, same, body, runs]
    let (type, proof) ← Answers.closed false (← inferType proof) proof
    discard <| hooks.addTheorem (ns ++ `total_after_cells) type proof
      s!"The ordered initializer calls and stores place the cached object of `{spec}`. The linked \
        getter started in that memory returns an object decoding to this Lean definition."

end CertiLean.Tactic.Certify.CachedRoute
