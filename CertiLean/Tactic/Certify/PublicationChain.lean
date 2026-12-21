/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.Chain
import CertiLean.Tactic.Certify.PushPublication

/-! # Composing initializer calls through the final getter

A stage may read any cell published at an earlier stage. The checked prefix carries the heap
relation, the published cells and the images of the arrays of the current run of pushes through
the actual sequence of calls.
-/

namespace CertiLean.Tactic.Certify.Once
open Lean Meta Elab CertiLean.EndToEnd Closing.Pack
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The same constructor certificate applies to direct builders and
builders that end in a call to a linked helper. -/
private def prepareBuilder (root f : Name) (ev : Evaluation) (record : Recording)
    (node : PublicationNode) (input obj : Expr) : TermElabM (Array PublicationFact) := do
  let helpers ← match node.kind with
    | .helper _ (some i) => pure [i]
    | .pack => pure []
    | _ => throwError "expected a constructor builder or linked helper"
  let ns := f ++ `certified
  let init := mkConst (ns ++ `input)
  let recordE := mkConst (root ++ `record)
  let evaluationE := mkConst (root ++ `evaluation)
  let validE := mkConst (root ++ `valid)
  let checksE := mkConst (root ++ `checks)
  -- Readiness checks select a helper route by success or failure, so run them immediately.
  -- Body and refinement proofs can wait until every builder has been assembled.
  let pending ← IO.mkRef (#[] : Array PublicationFact)
  let hooks : Module.Hooks := ⟨(addDefinition · · · ·), fun name type value doc => do
    if Name.isSuffixOf `body_ready name || name == ns ++ `refines then
      pending.modify (·.push ⟨name, type, value, doc⟩)
      return 0
    return (← addTheorem name type value doc).heartbeats⟩
  let (bits, bitsEq) ← Quote.unquoteSourceIdentifiers (← getConstInfo evaluationE.constName).value!
  let ctx : Module.Context := {
    f, evaluation := ev, members := node.index :: helpers, recordE, evaluationE, validE, checksE,
    evaluationBits := bits, evaluationBitsEq := bitsEq }
  let _ ← CountedRead.certify hooks ctx record (some node.name)
  let callees ← helpers.mapM fun i => do
    let some d := ev.definitions[i]? | throwError "helper is missing"
    pure (mkConst (ns ++ `callee ++ d.declaration.name ++ `input))
  let members ← mkListLit (mkConst ``Closing.Input) (init :: callees)
  let ctor := mkConst ``Fresh.of_checked
  let mut args := #[input, obj, init, members, mkConst (ns ++ `tables_statics), mkConst (ns ++ `tables_cells)]
  for _ in [:5] do
    args := args.push (← mkEqRefl (← nextBinder ctor args).appArg!)
  let shape ← forallTelescope (← whnf (← nextBinder ctor args)) fun xs t => do
    mkLambdaFVars xs (← mkEqRefl t.appArg!)
  let proof := mkAppN ctor (args ++ #[shape, mkConst (ns ++ `refines)])
  let name := ns ++ `stage
  return (← pending.get).push ⟨name, ← inferType proof, proof,
    "The linked initializer returns one fresh object and publishes its pointer."⟩

/-- Build the concrete once reads of the constructor results, each in the body of its first
consumer, for the shared stage input check. -/
private def builderReads (ev : Evaluation) (jobs : Array (Name × Expr × Nat × Name)) :
    TermElabM (Array (Expr × Expr)) := do
  jobs.mapM fun (ns, input, callerIndex, name) => do
    let some code := WarmModule.codeAt ev callerIndex | throwError "consumer body unavailable"
    let obj ← namedObjectRead ev.functions input (mkConst (ns ++ `input)) name code
      (mkApp (mkConst ``Closing.Input.code) input)
    pure (← inferType obj, obj)

/-- Produce the checked inputs once and share them between the initializer certificates.
Each stage's once read is the one of its first consumer, the getter for the last stage. -/
private def stages (root batch : Name) (ev : Evaluation) (record : Recording)
    (nodes : Array PublicationNode) (index : Nat) : TermElabM (Array Expr × Array PublicationFact) := do
  let f := fun i : Nat => Name.num (batch ++ `member) i
  let key := fun i => f i ++ `certified
  let jobs := nodes.map fun n => (key n.index, n.index)
  let ready ← preparePublicationInputs ev (mkConst (root ++ `record))
    (mkConst (root ++ `evaluation)) (mkConst (root ++ `valid)) (mkConst (root ++ `checks)) jobs
  let mut constructors := #[]
  let mut calls := #[]
  let mut results := #[]
  for h : i in [:nodes.size] do
    let node := nodes[i]
    let consumer := (nodes.extract (i + 1) nodes.size).find? (·.cells.contains node.name)
    let caller := (consumer.map (·.index)).getD index
    let input := mkConst ((if caller == index then root else key caller) ++ `input)
    let ns := key node.index
    if let .push .. := node.kind then
      let some line := ready[i]? | throwError "missing readiness proof for {node.name}"
      calls := calls.push (PushJob.mk ns input (mkConst (ns ++ `input))
        line.value caller node.index)
    else
      constructors := constructors.push (node, input, caller)
    results := results.push (mkConst (ns ++ `stage))
  let data ← builderReads ev (constructors.map fun (n, x, j) => (key n.index, x, j, n.name))
  let reads ← certifyStageInputs batch ev calls ready data
  let mut builders := #[]
  for (node, input, _) in constructors, obj in reads do
    builders := builders ++ (← prepareBuilder root (f node.index) ev record node input obj)
  -- Composition only needs the stage types. Supply the pending constructor
  -- terms directly until their joint proof has passed the kernel.
  let stages := builders.foldl (fun (m : NameMap Expr) f => m.insert f.name f.value) {}
  return (results.map fun r => (stages.find? r.constName).getD r, builders)

/-- A positional witness avoids comparing large closed reads for equality. -/
private def atIndex (items : Array Expr) (idx : Nat) : MetaM Expr := do
  let ty ← inferType items[idx]!
  let tail := fun j => mkListLit ty (items.toList.drop (j + 1))
  let mut h := mkApp3 (mkConst ``List.mem_cons_self [.zero]) ty items[idx]! (← tail idx)
  for j in (List.range idx).reverse do
    h := mkApp5 (mkConst ``List.mem_cons_of_mem [.zero]) ty items[j]! items[idx]! (← tail j) h
  return h

/-- Discharge a closed equality when the kernel checks the generated term. -/
private def eqArg (ctor : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  return args.push (← mkEqRefl (← nextBinder ctor args).appArg!)

/-- Thread one initialized world through the published objects, in the order of `nodes`, and
its getter. Each stage consumes cells published earlier; the array of a push is a cell published
by the current run of pushes or the static empty array, and a chain without pushes reads no static
array. -/
private def compose (root : Name) (fuelLimit : Nat) (nodes : Array PublicationNode) (stages : Array Expr) : TermElabM PublicationFact := do
  unless !stages.isEmpty && stages.size == nodes.size do throwError "incomplete publication chain"
  let args ← stages.mapM fun st => do pure (← inferType st).getAppArgs
  let entries := args.map fun a => mkApp2 (mkConst ``Closing.Input.ObjectColdRead.entry) a[0]! a[2]!
  let cs ← mkListLit (← inferType entries[0]!) entries.toList
  let allNames := (nodes.flatMap (·.statics)).toList.eraseDups
  -- A static array of a push is the empty array. A chain of constructors needs none.
  let pair? := allNames.find? (fun p => nodes.any (fun n => match n.kind with
    | .push _ array => array == p.1
    | _ => false))
  let names := match pair? with
    | some pair => pair :: allNames.erase pair
    | none => allNames
  let ns := toExpr names
  let empty := toExpr (pair?.map (·.1))
  let ps := mkApp (mkConst ``Closing.Pack.ids) ns
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let sub := fun p => mkApp3 (mkConst ``Closing.Pack.subset) p ps yes
  let a := args[0]!
  let fuel := toExpr fuelLimit
  let program := mkApp (mkConst ``Closing.Input.program) a[0]!
  let boot := mkAppN (mkConst ``Shared.start) #[a[0]!,ns,cs,toExpr pair?,fuel,yes,yes,yes,
    mkApp4 (mkConst ``Closing.Pack.ground) a[0]! ns fuel yes,yes,yes]
  let start := mkAppN (mkConst ``Prefix.start) #[program,ps,cs,empty,boot]
  let value ← withLocalDeclD `ghost (mkConst ``MpzGhost) fun ghost => do
    let mut proof := start
    -- The arrays of the current run of pushes and their capacities, as `capacityAt` reads them.
    let mut arrays : List (Name × Nat) := []
    for h : i in [:nodes.size] do
      let a := args[i]!
      -- `Prefix program ps cs empty done arrays path`
      let b := (← inferType proof).getAppArgs
      let mem ← atIndex entries i
      if let .push _ array := nodes[i].kind then
        let some cap := match arrays.find? (·.1 == array) with
            | some e => some e.2
            | none => if pair?.map (·.1) == some array then some 0 else none
          | throwError "the array of {nodes[i].name} is neither an array of the current run of \
              pushes nor the empty array"
        let ctor := mkConst ``Prefix.push
        let ptrs ← mkAppM ``BodyModule.statics #[a[3]!]
        let mut xs ← eqArg ctor #[b[0]!,b[1]!,b[2]!,b[3]!,b[4]!,b[5]!,a[1]!,b[6]!,a[0]!,a[2]!,proof]
        xs ← eqArg ctor (xs ++ #[a[3]!,a[4]!,a[5]!,stages[i]!,mem,sub ptrs,yes,yes,yes,yes,toExpr cap])
        proof := mkAppN ctor (xs ++ #[← mkDecideProof (← nextBinder ctor xs),ghost])
        arrays := (nodes[i].name, Contract.expandedCapacity cap) :: arrays
      else
        let ctor := mkConst ``Prefix.pack
        let xs ← eqArg ctor #[b[0]!,b[1]!,a[4]!,b[2]!,b[3]!,b[4]!,b[5]!,a[1]!,a[3]!,b[6]!,
          a[0]!,a[2]!,a[5]!,proof]
        proof := mkAppN ctor (xs ++ #[stages[i]!,mem,sub a[4]!,yes,yes,yes])
        arrays := []
    let a := args.back!
    let b := (← inferType proof).getAppArgs
    -- The getter reads the cell published last.
    let #[ty, cell, rest] := b[4]!.getAppArgs | throwError "expected the published cells"
    let ctor := mkConst ``Prefix.finish
    let mut xs ← eqArg ctor #[a[0]!,a[2]!,b[0]!,b[1]!,b[2]!,b[3]!,b[4]!,b[5]!,b[6]!,proof]
    xs := xs.push (mkApp3 (mkConst ``List.mem_cons_self [.zero]) ty cell rest)
    for _ in [:4] do xs ← eqArg ctor xs
    mkLambdaFVars #[ghost] (mkAppN ctor (xs.push (mkConst (root ++ `refines))))
  let name := root ++ `refines_published_chain
  return ⟨name, ← inferType value, value,
    "The initialized program publishes a sequence of objects and the getter returns the final object."⟩

/-- Check a publication order of initializers ending at the current getter. Count the
complete cost of both batches, including their exported declarations. -/
def certifyChain (root : Name) (ev : Evaluation) (record : Recording)
    (nodes : Array PublicationNode) (index : Nat) : TermElabM (Name × KernelCost) := do
  let start ← IO.monoMsNow
  let (name, used) ← withHeartbeats do
    let (proofs, builders) ← stages root (root ++ `chain) ev record nodes index
    let result ← compose root ((ev.fileUnit Config.lp64).items.length + 1) nodes proofs
    checkPublicationResult (root ++ `chain) builders result
    pure result.name
  return (name, { heartbeats := used / 1000, milliseconds := (← IO.monoMsNow) - start })

end CertiLean.Tactic.Certify.Once
