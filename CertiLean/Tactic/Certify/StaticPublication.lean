/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.PublicationChain
import CertiLean.Tactic.Certify.TaggedPublication
import CertiLean.Tactic.Certify.ArrayPublication
import CertiLean.EndToEnd.Closing.Pack.Publication

/-!
# Certifying the initializer of a once reader that forwards a stored value

The additional claim follows the initializer named by the original object read. Its checked
module has two members, the initializer and its helper. The ordinary warm and cold theorems
remain available even when the initializer falls outside this fragment.
-/

namespace CertiLean.Tactic.Certify.Once

open Lean Meta Elab Lean.Compiler.LCNF
open CertiLean.EndToEnd

private inductive ForwardedValue where
  | pointer (name : Name) (symbol : String) (fuel : Nat)
  | array (body : Lean.Compiler.LCNF.Code .impure) (i j n k : Nat)
  | tagged (body : Lean.Compiler.LCNF.Code .impure) (i n : Nat)

/-- Check the two-member module under a namespace local to the reader. -/
private def certifyForwarder (root : Name) (j : Nat) (evaluation : Evaluation)
    (recording : Recording) (recordE evaluationE validE checksE : Expr) :
    TermElabM (Expr × Expr × ForwardedValue × Name × Nat) := do
  let some [_, k] := Module.members? evaluation j | throwError "expected one helper"
  let some helper := evaluation.definitions[k]? | throwError "missing helper"
  let some code := WarmModule.codeAt evaluation j | throwError "no initializer body"
  unless Closing.forwardErased? code == some helper.declaration.name do
    throwError "the initializer does not forward the helper result"
  let some body := WarmModule.codeAt evaluation k | throwError "no helper body"
  let result ← match (Statics.staticReads evaluation.functions body).toList with
    | [(name, symbol)] => do
      unless readReturn? body == some name do throwError "the helper does not return the static"
      let items := (evaluation.fileUnit Config.lp64).items
      let fuel := items.length + 1
      unless (EmitC.ToClight.pointerGroundValue? items fuel symbol).isSome do
        throwError "no ground value for the static"
      pure (ForwardedValue.pointer name symbol fuel)
    | [] => do
      let [read] := codeReads evaluation.functions body | throwError "expected one cell"
      unless readReturn? body == some read.name do throwError "the helper does not return the cell"
      let some i := evaluation.definitions.findIdx? (·.declaration.name == read.name)
        | throwError "missing inner initializer"
      if let some n := intLiteralAt? evaluation i then
        pure (ForwardedValue.tagged body i n)
      else if let some (j, n, k) := replicatedRecord? evaluation i then
        pure (ForwardedValue.array body i j n k)
      else throwError "unsupported inner initializer"
    | _ => throwError "expected one static"
  let inline ← inputInline (mkConst (root ++ `input))
  unless inline == (result matches .tagged ..) do
    throwError "the forwarded value requires a different header"
  let f := root ++ `initializer
  let (inputE, refined, cost) ← certifyInitializer f evaluation recording recordE evaluationE
    validE checksE j [k] inline
  let helperE := mkConst (f ++ `certified ++ `callee ++ helper.declaration.name ++ `input)
  return (inputE, helperE, result, refined, cost)

/-- Search only straight-line object builders ending in a pointer.
The kernel checks every instruction and the table in the resulting proof. -/
private partial def packsCells (seen : Bool) : Code .impure → Bool
  | .let d k =>
    match d.value, k with
    | .ctor info _, .return x => seen && !info.isScalar && d.fvarId == x
    | .ctor .., _ | .lit (.nat _), _ | .erased, _ => packsCells seen k
    | .fap _ args, _ => args.isEmpty && packsCells true k
    | _, _ => false
  | .inc _ _ _ true k => packsCells seen k
  | _ => false

/-- Instantiate the cold read with its own initializer. The equations for the code shapes,
table checks and the shared program are all checked by kernel reduction. -/
def addStaticPublication (root : Name) (evaluation : Evaluation) (recording : Recording)
    (recordE evaluationE validE checksE : Expr) (cell : Name) : TermElabM (Name × KernelCost) := do
  let cold := root ++ `refines_cold
  let some (.thmInfo {value, ..}) := (← getEnv).find? cold | throwError "no cold reader"
  let some j := evaluation.definitions.findIdx? (·.declaration.name == cell)
    | throwError "no initializer"
  let partsOf (init : Expr) : TermElabM (Array Expr) :=
    lambdaTelescope value fun xs body => do
      unless xs.size == 7 &&
          body.isAppOfArity ``Closing.Input.CalleeEntryReady.onceObjectInitCallRefines 15 do
        throwError "expected the cold claim of an object reader"
      let function := mkApp (mkConst ``Closing.Input.function) init
      let definedType := (← inferType xs[4]!).replaceFVar xs[3]! function
      let defined ← mkEqRefl definedType.appArg!
      let parts := (body.getAppArgs.extract 0 8).map
        (·.replaceFVars #[xs[3]!, xs[4]!] #[function, defined])
      return parts
  if let some (n, immediate) := directArray? evaluation j then
    let (input, refined, cost) ← certifyInitializer (root ++ `arrayInit) evaluation recording
      recordE evaluationE validE checksE j (array := true)
    let kernel ← addDirectArrayPublication root (← partsOf input) input refined n immediate
    return (root ++ `refines_published_array,
      { kernel with heartbeats := cost + kernel.heartbeats })
  if let some (a, n, k) := replicatedRecord? evaluation j then
    let kernel ← addArrayPublication root evaluation recording recordE evaluationE validE checksE
      partsOf j a n k
    return (root ++ `refines_published_array, kernel)
  if (WarmModule.codeAt evaluation j).any (packsCells false) then
    let f := root ++ `pack
    let (init, refined, cost) ← certifyInitializer f evaluation recording
      recordE evaluationE validE checksE j
    let parts ← partsOf init
    let head := mkConst ``Closing.Pack.Returns.of_checked
    let mut args := #[parts[0]!, parts[5]!, init,
      mkConst (f ++ `certified ++ `tables_statics), mkConst (f ++ `certified ++ `tables_cells)]
    for _ in [:9] do
      args := args.push (← mkEqRefl (← nextBinder head args).appArg!)
    let exec ← forallTelescope (← nextBinder head args) fun params _ => do
      mkLambdaFVars params (← mkEqRefl (mkConst ``Bool.true))
    let proof := mkAppN head (args ++ #[exec, mkConst refined, mkConst (root ++ `refines)])
    let name := root ++ `refines_packed
    let claim ← addTheorem name (← inferType proof) proof
      "From the earlier persistent cells, build the object, publish it and return its address."
    return (name, { claim with heartbeats := cost + claim.heartbeats })
  let (init, helper, result, refined, cost) ←
    certifyForwarder root j evaluation recording recordE evaluationE validE checksE
  match result with
  | .array code i j n k =>
    let kernel ← addArrayPublication root evaluation recording recordE evaluationE validE checksE
      partsOf i j n k (some (init, helper, refined, code))
    return (root ++ `refines_published_array,
      { kernel with heartbeats := cost + kernel.heartbeats })
  | .tagged code i n =>
    let kernel ← addTaggedPublication root evaluation recordE evaluationE validE checksE
      (← partsOf init) init helper refined code i n
    return (root ++ `refines_published_tagged,
      { kernel with heartbeats := cost + kernel.heartbeats })
  | .pointer name symbol fuel =>
    let parts ← partsOf init
    let head := mkConst ``Closing.Input.ObjectColdRead.staticPublication
    let mut args := #[parts[0]!, parts[5]!, parts[6]!, parts[7]!, toExpr name, toExpr symbol,
      toExpr fuel, init, helper]
    for _ in [0:14] do
      args := args.push (← mkEqRefl (← nextBinder head args).appArg!)
    let proof := mkAppN head (args ++ #[mkConst refined, mkConst (root ++ `refines)])
    let claim ← addTheorem (root ++ `refines_published_static) (← inferType proof) proof
      s!"The initializer of `{cell}` runs from program entry and returns the ground pointer \
        `{symbol}`. Publication stores this pointer in the slot, marks it persistent and \
        releases the cell. The reader runs from that warm memory."
    return (root ++ `refines_published_static, { claim with heartbeats := cost + claim.heartbeats })

/-- The claims proved for the cell that the reader reads, in this order. The single-stage route
runs first, with half of the budget that remains when it starts, as when it is the only route.
A chain then runs as an addition. When the publication order has a push or the single-stage route
proved nothing, it gets seven eighths of what remains when it starts, leaving one eighth for the
caller's final checks: a complete chain discharges the other publication obligations itself. On
an order with no push whose single-stage claim is proved, it gets only what the single-stage route
left of its half, so that the caller keeps half of the budget, as when the single-stage route is
the only one. There the chain adds a claim that publishes every cell of the order from the initial
memory of this file, where the single-stage claim of a cell that packs earlier cells starts from a
memory that already holds them (`refines_packed`). A route that does not fit or whose kernel check
fails adds nothing, so a failed chain keeps the single-stage claim. Both routes respect the
original command limit. -/
def staticPublications (root f : Name) (evaluation : Evaluation) (recording : Recording)
    (recordE evaluationE validE checksE : Expr) (names : List Name) :
    TermElabM (Array (Name × KernelCost)) := do
  let [cell] := names | return #[]
  unless objectCold (← getEnv) (root ++ `refines_cold) do return #[]
  let core ← readThe Core.Context
  let attempt (share : Nat → Nat) (action : TermElabM (Name × KernelCost)) :
      TermElabM (Option (Name × KernelCost)) := do
    let env ← getEnv
    let now ← IO.getNumHeartbeats
    let used := now - core.initHeartbeats
    if core.maxHeartbeats != 0 && share (core.maxHeartbeats - used) == 0 then return none
    let bounded (ctx : Core.Context) : Core.Context :=
      if ctx.maxHeartbeats == 0 then ctx
      else { ctx with initHeartbeats := now, maxHeartbeats := share (ctx.maxHeartbeats - used) }
    tryCatchRuntimeEx (some <$> withTheReader Core.Context bounded action) fun e => do
      setEnv env
      if e.isInterrupt then throw e
      trace[CertiLean.kernel] "no static publication of {cell}: {e.toMessageData}"
      return none
  let budget := core.maxHeartbeats - ((← IO.getNumHeartbeats) - core.initHeartbeats)
  let single ← attempt (· / 2)
    (addStaticPublication root evaluation recording recordE evaluationE validE checksE cell)
  -- The chain also needs a body for every helper and a ground value for every static it reads,
  -- such as a constant of another module that the linker compiled into this file.
  let items := (evaluation.fileUnit Config.lp64).items
  let ground (n : PublicationNode) := n.statics.all fun (_, symbol) =>
    (EmitC.ToClight.pointerGroundValue? items (items.length + 1) symbol).isSome
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
    | return single.toArray
  let some nodes := (WarmModule.codeAt evaluation index).bind (publicationPath? evaluation)
    | return single.toArray
  if nodes.any (fun n => match n.kind with | .helper _ none => true | _ => !ground n) then
    return single.toArray
  let share : Nat → Nat := if single.isSome && !nodes.any (·.kind matches .push ..) then
    (· - (budget - budget / 2)) else (· * 7 / 8)
  let chain ← attempt share (certifyChain root evaluation recording nodes.toArray index)
  return single.toArray ++ chain.toArray

/-- Request the absent helper of a forwarder or of the constructors of a publication order
that all call one helper the evaluation does not define (`missingHelper?`). The linked run must
still certify the complete publication. -/
def missingPublicationHelper? (evaluation : Evaluation) (cell : Name)
    (body : Code .impure) : Option Name := do
  if let some fn := (publicationPath? evaluation body).bind missingHelper? then return fn
  let i ← evaluation.definitions.findIdx? (·.declaration.name == cell)
  let helper ← Closing.forwardErased? (← WarmModule.codeAt evaluation i)
  guard (!evaluation.definitions.any (·.declaration.name == helper))
  return helper

/-- The statics of the publication order of `body` with no ground value in this file: constants
of other modules that the order reads, which the linker can compile into the file. -/
def publicationImports (evaluation : Evaluation) (body : Code .impure) : Array Name :=
  let items := (evaluation.fileUnit Config.lp64).items
  ((publicationPath? evaluation body).getD []).foldl (init := #[]) fun found n =>
    n.statics.foldl (init := found) fun found (name, symbol) =>
      if found.contains name ||
          (EmitC.ToClight.pointerGroundValue? items (items.length + 1) symbol).isSome then found
      else found.push name

end CertiLean.Tactic.Certify.Once
