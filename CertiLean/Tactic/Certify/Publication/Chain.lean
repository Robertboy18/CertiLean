/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PushPublication
public import CertiLean.Tactic.Closing.Pack.Alone
public import CertiLean.Tactic.Closing.Pack.Chain

/-! # Composing initializer calls through the final getter

A stage may read any cell published and any global assigned at an earlier stage. The checked
prefix carries the heap relation, the published cells, the assigned globals and the images of the
arrays of the current run of pushes through the actual sequence of calls.
-/

public meta section

namespace CertiLean.Tactic.Certify.Once
open Lean Meta Elab CertiLean.EndToEnd Closing.Pack
open CertiLean.CompCert.V318.Concrete.Runtime

/-- What a certified initializer is used for: the publication of a cell read by `obj` in the body
of `input`, the assignment of a global, or the final call of the constant itself. -/
private inductive StageUse where
  | cell (input obj : Expr)
  | global (symbol : String)
  | reader

/-- The same certificate applies to direct builders, to builders that end in a call to a linked
helper and to initializers that return a value they read. -/
private def prepareBuilder (root : Name) (ev : Evaluation) (record : Recording)
    (bits : Expr × Expr) (helpersReady : IO.Ref (NameMap Name)) (f : Name)
    (node : PublicationNode) (use : StageUse) : TermElabM (Array PublicationFact) := do
  let helpers ← match node.kind with
    | .helper _ (some i) => pure [i]
    | .pack | .forward => pure []
    | _ => throwError "expected a constructor builder, a linked helper or a read"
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
    -- Two initializers can call the very same helper. Each keeps its own
    -- statement. The kernel compares its input to the one already checked.
    if (ns ++ `callee).isPrefixOf name && Name.isSuffixOf `ready name then
      let key := name.replacePrefix ns type.getAppFn.constName
      if let some earlier := (← helpersReady.get).find? key then
        return (← addTheorem name type (mkConst earlier) doc).heartbeats
      let cost ← addTheorem name type value doc
      helpersReady.modify (·.insert key name)
      return cost.heartbeats
    return (← addTheorem name type value doc).heartbeats⟩
  let ctx : Module.Context := {
    f, evaluation := ev, members := node.index :: helpers, recordE, evaluationE, validE, checksE,
    evaluationBits := bits.1, evaluationBitsEq := bits.2 }
  let _ ← CountedRead.certify hooks ctx record (some node.name)
  let callees ← helpers.mapM fun i => do
    let some d := ev.definitions[i]? | throwError "helper is missing"
    pure (mkConst (ns ++ `callee ++ d.declaration.name ++ `input))
  let members ← mkListLit (mkConst ``Closing.Input) (init :: callees)
  let tables := #[init, members, mkConst (ns ++ `tables_statics), mkConst (ns ++ `tables_cells)]
  let refines := mkConst (ns ++ `refines)
  let equations (ctor : Expr) (args : Array Expr) (n : Nat) : MetaM (Array Expr) :=
    n.foldM (init := args) fun _ _ args => do
      return args.push (← Place.evaluatedE (← nextBinder ctor args))
  -- A property of `compute` at every table of values and every state, by reduction.
  let everywhere (type : Expr) : MetaM Expr := do
    forallTelescope (← whnf type) fun xs t => do mkLambdaFVars xs (← mkEqRefl t.appArg!)
  let (proof, doc) ← match use with
    | .cell input obj => do
      let ctor := mkConst ``Fresh.of_checked
      let args ← equations ctor (#[input, obj] ++ tables) 5
      pure (mkAppN ctor (args ++ #[← everywhere (← nextBinder ctor args), refines]),
        "The linked initializer returns one fresh object and publishes its pointer.")
    | .global symbol => do
      let ctor := mkConst ``Assigns.mk
      let id := mkApp (mkConst ``CertiLean.EmitC.LP64ClightContext.sourceIdentifier) (toExpr symbol)
      let args ← equations ctor (tables.push id) 3
      let (``Or, #[single, same]) := (← nextBinder ctor args).getAppFnArgs
        | throwError "expected the shape of the initializer"
      let shape ← if node.kind matches .forward then
          pure (mkApp3 (mkConst ``Or.inr) single same (← everywhere same))
        else pure (mkApp3 (mkConst ``Or.inl) single same (← everywhere single))
      pure (mkAppN ctor (args ++ #[shape, refines]),
        s!"The initializer of the global `{symbol}` returns the object that the module \
          initializer stores.")
    | .reader => do
      let ctor := mkConst ``Reads.mk
      let args ← equations ctor tables 2
      pure (mkAppN ctor (args ++ #[← everywhere (← nextBinder ctor args), refines]),
        "The constant returns an object that it reads or builds.")
  return (← pending.get).push ⟨ns ++ `stage, ← inferType proof, proof, doc⟩

/-- The stage of the replicate call of the cell read by `obj` in the body of `input`, from the
claim `refines` of its initializer `init` at the array runtime. -/
private def replicateStage (ev : Evaluation) (index : Nat) (name refines : Name)
    (input init obj : Expr) : TermElabM PublicationFact := do
  let (n, tag, literal) ← replicateSource ev index init
  let ctor := mkConst ``Replicates.mk
  let mut args := #[input, init, obj, mkNatLit n, tag]
  for _ in [:5] do
    args := args.push (← Place.evaluatedE (← nextBinder ctor args))
  let proof := mkAppN ctor (args ++ #[literal, mkConst refines])
  return ⟨name, ← inferType proof, proof,
    "The initializer returns an array of equal tagged elements."⟩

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
Each stage's once read is the one of its first consumer, `caller` for the last stage. A `caller`
other than the getter of one cell is certified as the last call. -/
private def stages (root batch : Name) (ev : Evaluation) (record : Recording)
    (nodes : Array PublicationNode) (caller : PublicationNode) (getter : Bool) :
    TermElabM (Array Expr × Option Expr × Array PublicationFact) := do
  let index := caller.index
  let f := fun i : Nat => Name.num (batch ++ `member) i
  let key := fun i => f i ++ `certified
  let array := fun i : Nat => Name.num (batch ++ `array) i
  let jobs := (if getter then nodes else nodes.push caller).filterMap fun n =>
    if n.kind matches .replicate then none else some (key n.index, n.index)
  let ready ← preparePublicationInputs ev (mkConst (root ++ `record))
    (mkConst (root ++ `evaluation)) (mkConst (root ++ `valid)) (mkConst (root ++ `checks)) jobs
  let mut constructors := #[]
  let mut calls := #[]
  let mut results := #[]
  let mut assigned := #[]
  let mut arrayCells := #[]
  for h : i in [:nodes.size] do
    let node := nodes[i]
    let consumer := (nodes.extract (i + 1) nodes.size).find? (·.cells.contains node.name)
    if let some symbol := node.symbol? then
      assigned := assigned.push (node, symbol)
      results := results.push (mkConst (key node.index ++ `stage))
      continue
    let caller := (consumer.map (·.index)).getD index
    let input := mkConst ((if caller == index then root else key caller) ++ `input)
    let ns := key node.index
    if node.kind matches .replicate then
      arrayCells := arrayCells.push (node, input, caller)
      results := results.push (mkConst (array node.index ++ `certified ++ `stage))
      continue
    if let .push .. := node.kind then
      let some line := ready.find? (·.name == ns ++ `ready) | throwError "missing readiness proof for {node.name}"
      calls := calls.push (PushJob.mk ns input (mkConst (ns ++ `input))
        line.value caller node.index)
    else
      constructors := constructors.push (node, input, caller)
    results := results.push (mkConst (ns ++ `stage))
  -- The array module declares the input that the read of its cell names.
  let arrayClaims ← arrayCells.mapM fun (n, _, _) =>
    certifyInitializer (array n.index) ev record (mkConst (root ++ `record))
      (mkConst (root ++ `evaluation)) (mkConst (root ++ `valid)) (mkConst (root ++ `checks))
      n.index (array := true)
  let data ← builderReads ev (constructors.map (fun (n, x, j) => (key n.index, x, j, n.name)) ++
    arrayCells.map fun (n, x, j) => (array n.index ++ `certified, x, j, n.name))
  let reads ← certifyStageInputs batch ev calls ready data
  let bits ← Quote.unquoteSourceIdentifiers (← getConstInfo (root ++ `evaluation)).value!
  let prepare := prepareBuilder root ev record bits (← IO.mkRef {})
  let mut builders := #[]
  for (node, input, _) in constructors, obj in reads do
    builders := builders ++ (← prepare (f node.index) node (.cell input obj))
  for (node, input, _) in arrayCells, (init, refines, _) in arrayClaims,
      obj in reads.extract constructors.size reads.size do
    builders := builders.push (← replicateStage ev node.index
      (array node.index ++ `certified ++ `stage) refines input init obj)
  for (node, symbol) in assigned do
    builders := builders ++ (← prepare (f node.index) node (.global symbol))
  unless getter do
    builders := builders ++ (← prepare (f index) caller .reader)
  -- Composition only needs the stage types. Supply the pending constructor
  -- terms directly until their joint proof has passed the kernel.
  let stages := builders.foldl (fun (m : NameMap Expr) f => m.insert f.name f.value) {}
  let term := fun r : Expr => (stages.find? r.constName).getD r
  return (results.map term, if getter then none else some (term (mkConst (key index ++ `stage))),
    builders)

/-- Discharge a closed equality when the kernel checks the generated term. -/
private def eqArg (ctor : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  return args.push (← Place.evaluatedE (← nextBinder ctor args))

/-- Thread one initialized world through the published objects, in the order of `nodes`, and
their reader: the getter of the last cell, or the certified call `reader?`. Each stage consumes
cells published and globals assigned earlier; the array of a push is a cell published
by the current run of pushes or the static empty array, and a chain without pushes reads no static
array. -/
private def compose (root : Name) (fuelLimit : Nat) (nodes : Array PublicationNode)
    (caller : PublicationNode) (stages : Array Expr)
    (reader? : Option Expr) : TermElabM PublicationFact := do
  unless !stages.isEmpty && stages.size == nodes.size do throwError "incomplete publication chain"
  let args ← stages.mapM fun st => do pure (← inferType st).getAppArgs
  let entries ← (nodes.zip args).mapM fun (node, a) =>
    if node.symbol?.isSome then do
      mkAppM ``Prod.mk #[toExpr node.name, ← mkAppM ``Prod.mk
        #[mkConst ``CertiLean.EndToEnd.Closing.Pack.globalType, ← mkAppM ``Prod.mk #[a[4]!, a[4]!]]]
    else pure (mkApp2 (mkConst ``Closing.Input.ObjectColdRead.entry) a[0]! a[2]!)
  let cs ← mkListLit (← inferType entries[0]!) entries.toList
  let allNames := ((nodes.push caller).flatMap (·.statics)).toList.eraseDups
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
  let sub := fun (globals p : Expr) => do
    return mkApp3 (mkConst ``Closing.Pack.subset) p (← mkAppM ``HAppend.hAppend #[ps, globals]) yes
  let a := args[0]!
  let fuel := toExpr fuelLimit
  let program := mkApp (mkConst ``Closing.Input.program) a[0]!
  let boot := mkAppN (mkConst ``Shared.start) #[a[0]!,ns,cs,toExpr pair?,fuel,yes,yes,yes,
    mkApp4 (mkConst ``Closing.Pack.ground) a[0]! ns fuel yes,yes,yes]
  let start := mkAppN (mkConst ``Prefix.start) #[program,ps,cs,empty,boot]
  let value ← withLocalDeclD `ghost (mkConst ``MpzGhost) fun ghost => do
    let mut proof := start
    -- The arrays of the current run of pushes with their sizes and capacities, as `extentAt` reads
    -- them.
    let mut arrays : List (Name × Nat × Nat) := []
    for h : i in [:nodes.size] do
      let a := args[i]!
      -- `Prefix program ps cs empty done globals arrays path`
      let b := (← inferType proof).getAppArgs
      -- The position is the witness, so large closed reads are not compared.
      let mem ← Module.memOf cs i
      if let .push _ array := nodes[i].kind then
        let some (size, cap) := match arrays.find? (·.1 == array) with
            | some e => some e.2
            | none => if pair?.map (·.1) == some array then some (0, 0) else none
          | throwError "the array of {nodes[i].name} is neither an array of the current run of \
              pushes nor the empty array"
        let ctor := mkConst ``Prefix.push
        let ptrs ← mkAppM ``BodyModule.statics #[a[3]!]
        let mut xs ← eqArg ctor #[b[0]!,b[1]!,b[5]!,b[2]!,b[3]!,b[4]!,b[6]!,a[1]!,b[7]!,a[0]!,a[2]!,
          proof]
        xs ← eqArg ctor (xs ++ #[a[3]!,a[4]!,a[5]!,stages[i]!,mem,← sub b[5]! ptrs,yes,yes,yes,yes,
          toExpr size,toExpr cap])
        proof := mkAppN ctor (xs ++ #[← mkDecideProof (← nextBinder ctor xs),ghost])
        arrays := (nodes[i].name, size + 1, Contract.pushCapacity size cap) :: arrays
      else if nodes[i].symbol?.isSome then
        let ctor := mkConst ``Prefix.global
        let xs ← eqArg ctor #[b[0]!,b[1]!,a[2]!,b[5]!,b[2]!,b[3]!,b[4]!,b[6]!,a[0]!,a[1]!,b[7]!,
          a[3]!,toExpr nodes[i].name,mkConst ``globalType,a[4]!,proof]
        proof := mkAppN ctor (xs ++ #[mem,← sub b[5]! a[2]!,yes,yes,yes,stages[i]!])
        arrays := []
      else if nodes[i].kind matches .replicate then
        -- `Replicates input init read n tag`
        let ctor := mkConst ``Prefix.replicate
        let xs ← eqArg ctor #[a[0]!,a[2]!,b[0]!,b[1]!,b[5]!,b[2]!,b[3]!,b[4]!,b[6]!,b[7]!,a[1]!,
          a[3]!,a[4]!,proof]
        proof := mkAppN ctor (xs ++ #[stages[i]!,mem,yes,ghost])
        arrays := []
      else
        let ctor := mkConst ``Prefix.pack
        let xs ← eqArg ctor #[b[0]!,b[1]!,a[4]!,b[5]!,b[2]!,b[3]!,b[4]!,b[6]!,a[1]!,a[3]!,b[7]!,
          a[0]!,a[2]!,a[5]!,proof]
        proof := mkAppN ctor (xs ++ #[stages[i]!,mem,← sub b[5]! a[4]!,yes,yes,yes])
        arrays := []
    let b := (← inferType proof).getAppArgs
    if let some reader := reader? then
      -- `Reads input members pointers table`
      let a := (← inferType reader).getAppArgs
      let ctor := mkConst ``Prefix.reads
      let xs ← eqArg ctor #[a[0]!,b[0]!,b[1]!,b[5]!,b[2]!,b[3]!,b[4]!,b[6]!,b[7]!,a[1]!,a[2]!,a[3]!,
        proof]
      return ← mkLambdaFVars #[ghost]
        (mkAppN ctor (xs ++ #[← sub b[5]! a[2]!,yes,yes,reader]))
    let a := args.back!
    -- The getter reads the cell published last.
    let #[ty, cell, rest] := b[4]!.getAppArgs | throwError "expected the published cells"
    let ctor := mkConst ``Prefix.finish
    let mut xs ← eqArg ctor #[a[0]!,a[2]!,b[0]!,b[1]!,b[5]!,b[2]!,b[3]!,b[4]!,b[6]!,b[7]!,proof]
    xs := xs.push (mkApp3 (mkConst ``List.mem_cons_self [.zero]) ty cell rest)
    for _ in [:4] do xs ← eqArg ctor xs
    mkLambdaFVars #[ghost] (mkAppN ctor (xs.push (mkConst (root ++ `refines))))
  let name := root ++ `refines_published_chain
  let readerInput := (← reader?.mapM fun r => return (← inferType r).getAppArgs[0]!.constName!).getD
    .anonymous
  -- The claim is of the function itself, whose input has the fields of the one of the last call.
  let type := (← inferType value).replace fun e => match reader? with
    | some _ => if e.isConstOf readerInput then some (mkConst (root ++ `input)) else none
    | none => none
  return ⟨name, type, value, if reader?.isSome then
      "The initialized program publishes and assigns a sequence of objects and the constant \
        returns an object that it reads or builds."
    else "The initialized program publishes a sequence of objects and the getter returns the \
        final object."⟩

/-- Whether the publication order `nodes` ends at the cell that `caller` reads and returns, with
no other read: its reader certificate `refines` then applies to the final memory. -/
private def isGetter (caller : PublicationNode) (nodes : Array PublicationNode) : Bool :=
  caller.kind matches .forward && caller.statics.isEmpty && caller.globals.isEmpty &&
    nodes.back?.any (caller.cells == [·.name])

/-- Check a publication order of initializers ending at `caller`. Count the
complete cost of both batches, including their exported declarations and the kernel's checks of
them, which have a heartbeat count of their own (`allHeartbeats`). -/
def certifyChain (root : Name) (ev : Evaluation) (record : Recording)
    (nodes : Array PublicationNode) (caller : PublicationNode) : TermElabM (Name × KernelCost) := do
  -- The inputs of the initializers are stated at the header of `Config.lp64`.
  if ← Module.inputInline (mkConst (root ++ `input)) then
    throwError "the publication of a sequence of objects requires a different header"
  let start ← IO.monoMsNow
  let (name, used) ← withAllHeartbeats do
    let (proofs, reader?, builders) ←
      stages root (root ++ `chain) ev record nodes caller (isGetter caller nodes)
    let result ← compose root ((ev.fileUnit Config.lp64).items.length + 1) nodes caller proofs reader?
    checkPublicationResult (root ++ `chain) builders result
    pure result.name
  return (name, { heartbeats := used / 1000, milliseconds := (← IO.monoMsNow) - start })

end CertiLean.Tactic.Certify.Once
