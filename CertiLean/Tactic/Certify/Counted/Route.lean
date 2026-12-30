/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Closing.Route.CellWord
public meta import CertiLean.Tactic.Certify.Counted.Locks
public meta import CertiLean.Tactic.Certify.Held.Reader
public meta import CertiLean.Tactic.Certify.OwnAccount
public meta import CertiLean.Tactic.Certify.Route.Decimal
public meta import CertiLean.Tactic.Certify.Route.Linear
public meta import CertiLean.Tactic.Certify.Route.Owned

public import CertiLean.EndToEnd.Closing.Closure.Everywhere
public import CertiLean.EndToEnd.Closing.FilledClosures
public import CertiLean.EndToEnd.Closing.Route.BuilderFlag
public import CertiLean.EndToEnd.Closing.Route.BuilderRuns
public import CertiLean.EndToEnd.Closing.Route.Callee
public import CertiLean.EndToEnd.Closing.Route.KernelForm
public import CertiLean.EndToEnd.Closing.Route.Platform
public import CertiLean.EndToEnd.Closing.Route.RunConstants
public import CertiLean.EndToEnd.Closing.Route.RunStatic
public import CertiLean.EndToEnd.Closing.Route.Table
public import CertiLean.Tactic.Certify.Answers
public meta import CertiLean.Tactic.Certify.Route.ArrayTargets
public import CertiLean.Tactic.Certify.Route.Direct
public import CertiLean.Tactic.Certify.Built.Claim
public import CertiLean.Tactic.Certify.Built.CodeMap
public import CertiLean.Tactic.Certify.LiveRoot.Build
public import CertiLean.Tactic.Certify.Built.Linear
public import CertiLean.Tactic.Certify.Cached.StorageStart
public import CertiLean.Tactic.Certify.CheckedTable.Arithmetic
public import CertiLean.Tactic.Certify.Closure.Forward
public import CertiLean.Tactic.Certify.Contract.Cells
public import CertiLean.Tactic.Certify.ContractModule.Table
public import CertiLean.Tactic.Certify.Counted.AnyMemory
public import CertiLean.Tactic.Certify.Counted.CellCalls
public import CertiLean.Tactic.Certify.Counted.CellTable
public import CertiLean.Tactic.Certify.Counted.Externs
public import CertiLean.Tactic.Certify.Counted.Locks
public import CertiLean.Tactic.Certify.Counted.NumberCells
public import CertiLean.Tactic.Certify.TargetWord.Generate
public import CertiLean.Tactic.Certify.Counted.Publication
public import CertiLean.Tactic.Certify.Counted.Reader
public import CertiLean.Tactic.Certify.Counted.Total
public import CertiLean.Tactic.Certify.Held.Reader
public import CertiLean.Tactic.Certify.OwnAccount
public import CertiLean.Tactic.Certify.Route.Closures
public import CertiLean.Tactic.Certify.Route.DecimalBuilder
public import CertiLean.Tactic.Certify.Route.Owned
public import CertiLean.Tactic.Certify.Static.Initial

/-!
# The counted route of certify

`CountedRoute.build` certifies a declaration whose module has reference-count steps that are not
persistent beside `cases`, join points, resets, reuses, contract calls, calls of the tables of standard
externs (`isTableCall`), calls of the module and reads of closed terms (`Reads`), at the inline-closure
header. It finds the witness of every body
(`witness`), whose check is one evaluation of `RouteWitness.check` by the kernel, and states the
claim `HeaderRouteModuleCallRefines`, or with closed terms `HeaderRouteTablesModuleCallRefines`,
with its form at the reached memories (`CountedReachedRuns.of_route`,
`CountedStaticReachedRuns.of_route`). A module that reads scalar fields has that form where every
scalar field is set, and one without this premise where each constructor object is placed with all
its scalar fields (`ScalarForm`). A module that builds closures and applies none has the claim
`HeaderRouteBuiltModuleCallRefines`. One that applies a closure has as members also its functions
that it partially applies (`membersOf`), and the claim `HeaderRouteClosuresModuleCallRefines`,
with the premise `RouteForeignClosuresAt` on the calls of all other closures. A node that the route
has no case for is the reason of the rejection. A module with a `cases` on an object that has a
default arm has its claim at `smallTags = true` (`takesDefaults`): such an arm is taken only on tags
below `2 ^ 32`. A module with a natural literal `n`, `2 ^ 32 ≤ n < 2 ^ 63`, has its claims about the
program of the C file and `lean_uint64_to_nat`, which the literal calls (`callsWords`,
`Closing.Input.withWords`). When the route also takes the initializer of every once cell that the module
reads, and of every cell that these read in turn (`closure`), and no initializer applies a closure,
`prepareFilled` adds the claim from the initial memory (`EndToEnd.CountedFilledCellRuns`, and
`EndToEnd.FilledCellRuns` for a module with closures): for the terminating source runs of the
initializers, they fill the cells in order, and no premise on the memory is left. The only premise
on the arguments is then that of a module that applies closures. When one of these modules reads a
scalar field or compares names, each constructor object placed after them has all its scalar fields.
An initializer may also build closures. In this case the kernel replays the source steps at the
recorded arities and the program code map serves both the static plan and the Clight calls
(`EndToEnd.BuilderRuns`, `EndToEnd.OrderedBuilderRuns` with direct constants, and
`EndToEnd.DecimalBuilderRuns` with a decimal constant in the first cell).
A module that reads closed terms and no once cell, with closures or without, has the claim from the
initial memory with the static objects of these terms (`StaticInitial.add`,
`EndToEnd.StaticModuleRunsAt`), with no such premise either.

A module with calls of the tables of standard externs has each of these theorems for every relation
between the foreign calls and their answers (`Answers.within`). It is meta code and states no theorem
itself. -/

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The closed terms that the bodies of a module read: the ground statics, each with its C name, and
the once cells. -/
structure Reads where
  statics : Array (Name × String)
  cells : List Once.Read

/-- Whether the module reads no closed term. -/
def Reads.isEmpty (reads : Reads) : Bool := reads.statics.isEmpty && reads.cells.isEmpty

/-- The closed terms that the bodies of the definitions `members` of `evaluation` read, by the
recording `recording` (`ContractModule.countedReads`), with the statics closed under the fields of the
constructor statics (`Statics.closeReads`). -/
def readsOf (recording : Recording) (evaluation : Evaluation) (members : List Nat) : Reads :=
  let definitions := members.filterMap (evaluation.definitions[·]?)
  let found := definitions.foldl (init := #[]) fun found definition =>
    match definition.declaration.value with
    | .code code => Statics.staticReads evaluation.functions code found
    | .extern _ => found
  { statics := (Statics.closeReads evaluation.functions recording.internalized.declarations
      found).filter fun entry => !definitions.any (·.declaration.name == entry.1)
    cells := ContractModule.countedReads recording evaluation members }

/-- The certificate of a use of the constant or function `name` of a module with the closed terms
`reads`, alone: the read of a static or of a once cell, a call with the index of its call target by
`target?`, a call of an operation of a table of standard externs or one of `getObjTagNat`. -/
def Reads.node? (reads : Reads) (target? : Name → Option Nat) (name : Name) : Option BodyWitness :=
  if reads.statics.any (·.1 == name) then some (.read .leaf)
  else match reads.cells.findIdx? (·.name == name) with
    | some index => some (.once index .leaf)
    | none => match target? name with
      | some index => some (.call index .leaf)
      | none =>
          if CertiLean.Runtime.Primitives.tableNames.contains name || name == ``getObjTagNat then
            some (.arrayCall .leaf)
          else none

/-- The certificate of the `let` `declaration` alone, with that of a use of a name by `node?`. -/
def letNode (node? : Name → Option BodyWitness) (declaration : LetDecl .impure) :
    Except String BodyWitness :=
  match declaration.value with
  | .fap name _ =>
      match node? name with
      | some node => .ok node
      | none => .error s!"the counted route has no call target for `{name}`"
  | .pap .. => .ok (.pap .leaf)
  | .isShared _ => .ok (.isShared .leaf)
  | _ => .ok (.value .leaf)

/-- Whether `declaration` before `next` is a call of `self` in tail position. -/
def selfTail (self : Name) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value, next with
  | .fap name _, .return result => name == self && result == declaration.fvarId
  | _, _ => false

/-- A shared setter prefix after a reuse test. The join starts with the writes
for the fresh object, followed by the continuation common to both arms. -/
def sharedFill? (decl : FunDecl .impure) (code : Code .impure) :
    Option (Code .impure × Code .impure) := do
  let .cases (.mk _ _ _ ⟨[reuse, fresh]⟩) := code | none
  let suffix ← RouteWitness.joinFill? decl fresh.getCode true true
  guard !EmitC.SemanticBridge.caseAlternativesUseSwitch [reuse, fresh]
  return (reuse.getCode, suffix)

/-- The witness of `code` for `RouteWitness.check` in the body of `self`, whose locals have the names
`names`, with the nodes `node?` of the uses of names: one node per construct, or the first node that
the route has no case for. -/
partial def witness (node? : Name → Option BodyWitness) (self : Name) (names : List (FVarId × Name)) :
    Code .impure → Except String RouteWitness
  | .return _ | .unreach _ => .ok .leaf
  | .let declaration next => do
      if selfTail self declaration next then return .tail
      if let some suffix := RouteWitness.afterFill? true declaration next (boxes := true) then
        return .filled (← witness node? self names suffix)
      match declaration.value with
      | .box .. | .unbox _ | .sproj .. | .uproj .. | .fvar .. =>
          return .plain (← witness node? self names next)
      | .lit (.nat value) =>
          let rest ← witness node? self names next
          return if Module.wordLiteral value then .plain rest else .step (.value .leaf) rest
      | _ => return .step (← letNode node? declaration) (← witness node? self names next)
  | .inc _ _ _ false next | .dec _ _ _ false none next =>
      return .step (.rc .leaf) (← witness node? self names next)
  | .inc _ _ _ true next | .dec _ _ _ _ _ next | .setTag _ _ next | .sset _ _ _ _ _ next
  | .uset _ _ _ next | .del _ next => return .plain (← witness node? self names next)
  | .oset _ _ _ next => return .step (.objectSet .leaf) (← witness node? self names next)
  | .jp declaration next => do
      if let some (reuse, suffix) := sharedFill? declaration next then
        return .fillJoin (← witness node? self names reuse) (← witness node? self names suffix)
      return .join (← witness node? self names declaration.value)
        (← witness node? self names next)
  | .jmp _ _ => .ok .jump
  | .cases cases =>
      return .cases (← cases.alts.toList.mapM fun alternative =>
        witness node? self names alternative.getCode)
  | code => .error s!"the counted route has no case for the node: {codeText names code}"

/-- The expression of a witness. -/
partial def witnessExpr : RouteWitness → MetaM Expr
  | .leaf => return mkConst ``RouteWitness.leaf
  | .tail => return mkConst ``RouteWitness.tail
  | .step node next =>
      return mkApp2 (mkConst ``RouteWitness.step) (← Body.witnessExpr node) (← witnessExpr next)
  | .filled next => return mkApp (mkConst ``RouteWitness.filled) (← witnessExpr next)
  | .plain next => return mkApp (mkConst ``RouteWitness.plain) (← witnessExpr next)
  | .join body next =>
      return mkApp2 (mkConst ``RouteWitness.join) (← witnessExpr body) (← witnessExpr next)
  | .fillJoin reuse next =>
      return mkApp2 (mkConst ``RouteWitness.fillJoin) (← witnessExpr reuse) (← witnessExpr next)
  | .jump => return mkConst ``RouteWitness.jump
  | .cases arms =>
      return mkApp (mkConst ``RouteWitness.cases)
        (← mkListLit (mkConst ``RouteWitness) (← arms.mapM witnessExpr))

/-- The first node of `code` of which `p` holds, in join bodies and arms too. -/
partial def firstNode? (p : Code .impure → Bool) (code : Code .impure) : Option (Code .impure) :=
  if p code then some code else match code with
    | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next
    | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next =>
        firstNode? p next
    | .jp declaration next => firstNode? p declaration.value <|> firstNode? p next
    | .cases cases =>
        cases.alts.toList.findSome? fun alternative => firstNode? p alternative.getCode
    | _ => none

/-- `p` holds of a node of `code`, in join bodies and arms too. -/
def anyNode (p : Code .impure → Bool) (code : Code .impure) : Bool := (firstNode? p code).isSome

/-- Whether a body of `bodies` calls `Int.natAbs` (`Calls.natAbsCallee?`). -/
def callsNatAbs (bodies : List (Code .impure)) : Bool :=
  bodies.any (anyNode fun node => (Calls.natAbsCallee? node).isSome)

/-- An unbox of a heap scalar reads the payload through an external helper. -/
def readsBox : Code .impure → Bool
  | .let declaration _ => (declaration.value matches .unbox _) && objectUnboxType declaration.type
  | _ => false

/-- Whether the claim of a module with the bodies `bodies` is at the tables of standard externs
(`Externs.tables`): a body calls a
heap unbox, a standard table operation or `Int.natAbs`, whose slow path has its contract among
those of the tables (`routeTableEntries`). -/
def takesTables (bodies : List (Code .impure)) : Bool :=
  bodies.any (anyNode isTableCall) || callsNatAbs bodies || bodies.any (anyNode readsBox)

/-- Whether a body of `bodies` calls `getObjTagNat`, the number of the constructor of an object. -/
def callsObjectTag (bodies : List (Code .impure)) : Bool :=
  bodies.any (anyNode (callsName [``getObjTagNat]))

/-- Whether a body of `bodies` has a natural literal that is a call of `lean_uint64_to_nat` with a
tagged word as its result (`Module.wordLiteral`). -/
def callsWords (bodies : List (Code .impure)) : Bool :=
  bodies.any (anyNode fun
    | .let declaration _ => match declaration.value with
      | .lit (.nat value) => Module.wordLiteral value
      | _ => false
    | _ => false)

/-- What the bodies of a module do with closures. -/
inductive ClosureUse
  /-- No body builds or applies a closure. -/
  | none
  /-- A body builds a closure (`pap`) and no body applies one. -/
  | builds
  /-- A body applies a local. -/
  | applies
  deriving BEq

/-- Whether a body builds or applies a closure. -/
def ClosureUse.any (use : ClosureUse) : Bool := use != .none

/-- What `bodies` do with closures. -/
def closureUse (bodies : List (Code .impure)) : ClosureUse :=
  let anyLet (p : LetValue .impure → Bool) : Bool := bodies.any (anyNode fun
    | .let declaration _ => p declaration.value
    | _ => false)
  if anyLet (· matches .fvar ..) then .applies
  else if anyLet (· matches .pap ..) then .builds
  else .none

/-- A store whose bounds are checked by the runtime needs the counted array
write rules, just like a store with an erased proof of the bounds. -/
def usesCheckedStore (bodies : List (Code .impure)) : Bool :=
  bodies.any (anyNode (callsName [Source.Model.OwnedOp.setBang.name]))

/-- Whether a module uses a checked store or has a claim at the tables of
standard externs and defines an ordinary array write or allocation. -/
def writesArrays (evaluation : Evaluation) (bodies : List (Code .impure)) : Bool :=
  usesCheckedStore bodies || takesTables bodies && definesSymbol evaluation
    ((Source.Model.ArrayOp.all.filter (·.givesArray)).map (·.symbol))

/-- Whether the claim of a module with the bodies `bodies` is at the tables of standard externs
(`takesTables`) and the program of `evaluation` defines a function that panics. -/
def definesPanic (evaluation : Evaluation) (bodies : List (Code .impure)) : Bool :=
  takesTables bodies && definesSymbol evaluation (Source.Model.PanicOp.all.map (·.symbol))

/-- The family switches follow the same declarations in a local call and a
chain of initializers, even when only a helper makes the call. -/
private def definesStringWrite (evaluation : Evaluation) : Bool :=
  definesSymbol evaluation (Source.Model.StringWriteOp.all.map (·.symbol))

/-- The C names among `symbols` that belong to arrays of one element format. `lean_sarray_size` reads
the size of byte and of float arrays, so a program that declares it need not have arrays of both. -/
private def formatSymbols (symbols : List String) : List String :=
  symbols.filter (· != Source.Model.ByteArrayOp.usize.symbol)

/-- Only programs using the tables and defining a string writer need writable strings. -/
def writesStrings (evaluation : Evaluation) (bodies : List (Code .impure)) : Bool :=
  takesTables bodies && definesStringWrite evaluation

/-- Which runtime families the selected bodies can reach by a full application.
An unrelated declaration in the same C unit should not add a caller premise. -/
private def usesFamily (bodies : List (Code .impure)) (kind : Source.Model.CallFamily) : Bool :=
  bodies.any (anyNode (callsName (kind.all.map kind.name)))

/-- Marking writes the carrier. Propagation reads a clear carrier on the ordinary route. -/
private def usesLinear (bodies : List (Code .impure)) : Bool :=
  bodies.any (anyNode (callsName [Source.Model.ArrayHeaderOp.linear.name]))

/-- The switches of each foreign call that a body makes (`ForeignCalls.needs`). -/
private def foreignNeeds (bodies : List (Code .impure)) : List RouteNeeds :=
  let calls (names : List Name) : Bool := bodies.any (anyNode (callsName names))
  if calls (Source.Model.foreignCalls.map (·.name)) then
    (Source.Model.foreignCalls.filter fun row => calls [row.name]).map ForeignCalls.needs
  else []

/-- Only a program defining a byte writer needs the capacity and ownership invariant. -/
def definesByteWrite (evaluation : Evaluation) : Bool :=
  definesSymbol evaluation [Source.Model.ByteWriteOp.push.symbol, Source.Model.ByteWriteOp.copySlice.symbol]

/-- The same tables must cover the reader, the linked calls, and every
initializer. Include the optional operations that the program defines. -/
def filledConfig (evaluation : Evaluation) (externs scalars : Bool) : RouteConfig :=
  ⟨{ RouteNeeds.filled scalars with
      stringWrites := externs && definesStringWrite evaluation
      floats := externs && definesSymbol evaluation (Source.Model.FloatOp.all.map (·.symbol)) },
    externs && definesByteWrite evaluation⟩

/-- What the bodies `bodies` of definitions of `evaluation` read of the memory: `drops` with a
decrement that is not persistent or a call of `getObjTagNat`, which the check takes only with it,
`closures` with a partial application or an application of a local, `tags` with a `cases` on another
type than `Bool`, `scalars` with a heap unbox or a read of a scalar or a `size_t` field. With standard
externs (`takesTables`), `arrays`, `bytes` and `floats` when the program defines an operation of the
`Array` table, a read of a byte array or one of a float array, and `writes` and `drops` when it
defines an operation that writes an array or makes one (`writesArrays`), since that call may release
an element.
Marking an exclusive array uses `drops` for the array header and a separate
tie for the packed word. Mark propagation uses `arrays` for its clear carrier. A function on names
(`NameOp`) needs `arrays` for its strings, and the comparison of names also `scalars` for their hash
words (`RouteTable.names`). A function that panics (`definesPanic`) needs `drops` and `arrays`, since it
releases its message, a string (`RouteTable.panics`). Reads and writes of references, the calls on a promise, those
that return the value of a task, and the foreign calls that read the state of a task, start one or return a promise
need `drops`, `tasks` and `cells`, since other threads act there (`RouteNeeds.survives`). A list conversion needs
`drops`, a UTF-8
conversion also needs the read switch of its input, and a string test needs `arrays`. Decimal
formatting has no switch. A byte writer needs the buffer layout only for an active family. A foreign
call that a body makes has the switches of what it reads and releases (`ForeignCalls.needs`). With
`applies` the module counts as one that applies closures (`RouteEverywhere.buildClosures`). -/
def needsOf (evaluation : Evaluation) (bodies : List (Code .impure)) (applies : Bool := false) :
    RouteConfig :=
  let foreign := foreignNeeds bodies
  let threads := foreign.any (·.survives) || usesFamily bodies (.fixed .promises) ||
    usesFamily bodies (.fixed .waits) ||
    takesTables bodies && definesSymbol evaluation
      ((Source.Model.RefOp.all.filter (·.accesses)).map (·.symbol))
  { drops := callsObjectTag bodies || usesLinear bodies ||
    writesArrays evaluation bodies || definesPanic evaluation bodies ||
    foreign.any (·.drops) || threads ||
    (usesFamily bodies (.fixed .freshBytes) && definesSymbol evaluation
      [Source.Model.FreshBytesOp.chars.symbol, Source.Model.FreshBytesOp.encode.symbol,
        Source.Model.FreshBytesOp.decode.symbol]) ||
    writesStrings evaluation bodies ||
    bodies.any (anyNode fun | .dec _ _ _ false _ _ => true | _ => false)
    closures := applies || (closureUse bodies).any
    tags := foreign.any (·.tags) ||
      bodies.any (anyNode fun | .cases cases => cases.typeName != ``Bool | _ => false)
    scalars := foreign.any (·.scalars) || bodies.any (anyNode readsBox) || bodies.any (anyNode fun
      | .let declaration _ => (declaration.value matches .sproj .. | .uproj ..)
      | _ => false) ||
    takesTables bodies && definesSymbol evaluation [Source.Model.NameOp.beq.symbol]
    arrays := usesCheckedStore bodies || foreign.any (·.arrays) || takesTables bodies &&
    definesSymbol evaluation
      (Source.Model.ArrayOp.all.map (·.symbol) ++ Source.Model.NameOp.all.map (·.symbol) ++
        Source.Model.IPOp.all.map (·.symbol)) ||
    usesFamily bodies (.fixed .stringTests) || bodies.any (anyNode (callsName [Source.Model.ArrayHeaderOp.propagate.name])) ||
    (usesFamily bodies (.fixed .freshBytes) &&
      definesSymbol evaluation [Source.Model.FreshBytesOp.encode.symbol]) ||
    definesPanic evaluation bodies || writesStrings evaluation bodies
    byteWrites := usesFamily bodies (.fixed .writes) && definesByteWrite evaluation
    bytes := foreign.any (·.bytes) || (usesFamily bodies (.fixed .freshBytes) &&
      definesSymbol evaluation [Source.Model.FreshBytesOp.decode.symbol]) ||
    (usesFamily bodies (.fixed .writes) && definesByteWrite evaluation) ||
    usesFamily bodies (.fixed .bytes) ||
    takesTables bodies && definesSymbol evaluation (Source.Model.ByteWriteOp.getBang.symbol ::
      formatSymbols (Source.Model.ByteArrayOp.all.map (·.symbol)))
    writes := writesArrays evaluation bodies
    stringWrites := writesStrings evaluation bodies
    floats := usesFamily bodies (.fixed .floats) || takesTables bodies &&
      definesSymbol evaluation (formatSymbols (Source.Model.FloatOp.all.map (·.symbol)))
    handles := foreign.any (·.handles)
    cells := threads
    tasks := threads }

/-- The translation unit can declare an incompatible operation outside this
group of bodies. Omit its family only when no body calls it. The kernel
checks the omitted names again in every application via `ContractLine.checkValue`. -/
def excludedFamilies (evaluation : Evaluation) (need : RouteConfig)
    (bodies : List (Code .impure)) : List Name :=
  Source.Model.CallFamily.kinds.flatMap fun kind =>
    if kind.all.any (fun op => !(routeTable kind).has need op &&
        definesSymbol evaluation [kind.symbol op]) && !usesFamily bodies kind
    then kind.all.map kind.name else []

/-- The expression of the switches. -/
def needsExpr (need : RouteConfig) : Expr :=
  mkApp2 (mkConst ``RouteConfig.mk) (mkAppN (mkConst ``RouteNeeds.mk)
    #[toExpr need.drops, toExpr need.closures, toExpr need.tags, toExpr need.scalars,
      toExpr need.arrays, toExpr need.bytes, toExpr need.writes, toExpr need.stringWrites,
      toExpr need.floats, toExpr need.handles, toExpr need.cells, toExpr need.tasks])
    (toExpr need.byteWrites)

/-- `Eq.refl false`. -/
def falseE : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)

/-- What a claim at the reached memories asks of the scalar fields of the constructor objects. -/
inductive ScalarForm
  /-- Nothing: no body reads one. -/
  | unread
  /-- Every one is set (`ScalarsFilled`). -/
  | filled
  /-- Nothing, at the memories where each constructor object is placed with all its scalar fields
  (`AtComplete`). -/
  | complete
  deriving BEq

/-- The forms of the claims at the reached memories of a module with the switches `need`. -/
def scalarForms (need : RouteConfig) : List ScalarForm :=
  if need.scalars then [.filled, .complete] else [.unread]

/-- The name of the claim of the form `form` beside the claim `refines` at any memory. -/
def ScalarForm.name (form : ScalarForm) (refines : Name) : Name :=
  let reached := refines.appendAfter "_reached"
  if form == .complete then reached.appendAfter "_complete" else reached

/-- What the docstring of a claim of the form `form` says of the constructor objects. -/
def ScalarForm.text : ScalarForm → String
  | .unread => ""
  | .filled => ", where every scalar field of the constructor objects is set \
      (`EndToEnd.ScalarsFilled`)"
  | .complete => ", each placed together with all its scalar fields, which have any values \
      (`EndToEnd.CompleteFrom`)"

/-- The caller premise of the form `form` of the claims at the reached memories
(`RouteWarmModuleCallRefinesAt.reachedRuns`) of a module of the program `programE` whose claims at
any memory have the caller premise `warm`, at the switches `needE`, and the proof that it is
enough (`ReachedPremise`), both as functions of the code map. -/
def ScalarForm.premise (form : ScalarForm) (needE programE warm : Expr) : Expr × Expr :=
  let codeMap := Expr.forallE `name (mkConst ``Name)
    (mkConst ``CertiLean.CompCert.V318.Concrete.Value) .default
  let atCodes (body : Expr) : Expr := .lam `codes codeMap body .default
  match form with
  | .unread =>
      (atCodes (.lam `state (mkConst ``CertiLean.Runtime.State) warm .default),
        atCodes (mkApp3 (mkConst ``ReachedPremise.of_noScalars) needE warm falseE))
  | .filled =>
      (atCodes (mkApp (mkConst ``ScalarsFilled) warm),
        atCodes (mkApp2 (mkConst ``ReachedPremise.scalarsFilled) needE warm))
  | .complete =>
      (atCodes (mkApp3 (mkConst ``AtComplete) programE (.bvar 0) warm),
        atCodes (mkApp4 (mkConst ``ReachedPremise.complete) programE (.bvar 0) needE warm))

/-- The claim of the form `form` at the reached memories, at every code map, of a module without
closures (`RouteWarmModuleCallRefinesOver.reachedRuns`), from its claim `refines` at any memory,
whose caller premise is read off its statement. -/
def ScalarForm.reachedRuns (form : ScalarForm) (needE programE refines : Expr) : MetaM Expr := do
  let type ← inferType refines
  let some claim ← whnfUntil type ``RouteWarmModuleCallRefinesOver
    | throwError "no claim of the counted route from warm callers:{indentExpr type}"
  let (held, premise) := form.premise needE programE (claim.getArg! 3)
  mkAppOptM ``RouteWarmModuleCallRefinesOver.reachedRuns
    #[some needE, none, none, none, some held, none, none, none, none, none, none, some premise,
      some refines]

/-- The parameters, joins and `let`s of `code`, each with its name and its type. -/
partial def bindersOf : Code .impure → List (FVarId × Name × Expr)
  | .let declaration next =>
      (declaration.fvarId, declaration.binderName, declaration.type) :: bindersOf next
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next | .uset _ _ _ next
  | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next => bindersOf next
  | .jp declaration next =>
      (declaration.fvarId, declaration.binderName, declaration.type) ::
        declaration.params.toList.map (fun parameter =>
          (parameter.fvarId, parameter.binderName, parameter.type)) ++
          bindersOf declaration.value ++ bindersOf next
  | .cases cases => cases.alts.toList.flatMap fun alternative => bindersOf alternative.getCode
  | _ => []

/-- All locals of `declaration` with the body `code`, each with its name and its type. -/
def localsOf (declaration : Decl .impure) (code : Code .impure) : List (FVarId × Name × Expr) :=
  (declaration.params.toList.map fun parameter =>
    (parameter.fvarId, parameter.binderName, parameter.type)) ++ bindersOf code

/-- The names of all locals of `declaration` with the body `code`, for the text of a node. -/
def localNames (declaration : Decl .impure) (code : Code .impure) : List (FVarId × Name) :=
  (localsOf declaration code).map fun (fvarId, name, _) => (fvarId, name)

/-- Whether a node is a `cases` on an object with an arm that names no constructor, for the locals
`locals`. `lean_obj_tag` keeps 32 bits of a boxed scalar, so `RouteWitness.casesCheck` takes such a
node only over a source model that reads no larger tag (`Primitives.smallTags`). -/
def takesDefault (locals : List (FVarId × Name × Expr)) : Code .impure → Bool
  | .cases cases => !constructorArms cases.alts.toList &&
      !(locals.lookup cases.discr).any fun (_, type) => isConstType ``UInt8 type
  | _ => false

/-- Whether the claim of a module with the declarations `declarations` is at `smallTags = true`: a
body has a `cases` on an object with a default arm (`takesDefault`). -/
def takesDefaults (declarations : List (Decl .impure)) : Bool :=
  declarations.any fun declaration => match declaration.value with
    | .code code => anyNode (takesDefault (localsOf declaration code)) code
    | .extern _ => false

/-- The declarations of the definitions `members` of `evaluation`. -/
def declarationsOf (evaluation : Evaluation) (members : List Nat) : List (Decl .impure) :=
  members.filterMap fun j => (evaluation.definitions[j]?).map (·.declaration)

/-- The module of the definition `index` of `evaluation` and of the definitions named `roots`, as
the indices of its definitions with `index` first: those that they reach by full applications. When
one of them applies a closure, also close under partial applications
(`Module.memberPapTargets`) that may be called through the direct closure ABI.
A wrapper taking an array of arguments cannot be called that way at any
arity (`Closing.ArrayEntry.noDirectRun`). Its declaration still supplies
the arity of the partial application, and all full applications and roots
are still followed. A function of `outside` is a member only when a member
calls it. Without an application no function of a closure runs. -/
def membersOf (evaluation : Evaluation) (index : Nat) (roots : List Name := [])
    (outside : List Name := []) : List Nat := Id.run do
  let mut roots := roots
  let mut members := (Module.membersWithRoots? evaluation index roots true).getD [index]
  unless closureUse (bodiesOf (declarationsOf evaluation members)) == .applies do return members
  for _ in evaluation.definitions do
    let built := (Module.memberPapTargets evaluation members).filterMap fun j => do
      let definition ← evaluation.definitions[j]?
      let .code _ := definition.declaration.value | none
      guard !outside.contains definition.declaration.name
      guard !Closing.ArrayEntry.check definition.declaration.params.size definition.lowered.function
      some definition.declaration.name
    if built.isEmpty then break
    roots := roots ++ built
    members := (Module.membersWithRoots? evaluation index roots true).getD members
  return members

/-- The functions that the bodies `bodies` partially apply, without repetitions. -/
def partiallyApplied (bodies : List (Code .impure)) : List Name :=
  (bodies.flatMap fun code => (Module.codePartialApplications code).filterMap fun declaration =>
    match declaration.value with
    | .pap name _ => some name
    | _ => none).eraseDups

/-- Find the first allocation whose scalar words can remain uninitialized.
At a checked reuse join, the allocation arm ends in the jump after zero or more stores. -/
private partial def unfilled? (code : Code .impure) : Option (Code .impure) :=
  match code with
  | .let d rest =>
      if !RouteWitness.smallCheck d.value &&
          (RouteWitness.afterFill? true d rest (boxes := true)).isNone then
        some code
      else unfilled? rest
  | .jp decl rest =>
      unfilled? decl.value <|> unfilled? (((sharedFill? decl rest).map Prod.fst).getD rest)
  | .cases cs => cs.alts.toList.findSome? fun arm => unfilled? arm.getCode
  | _ => (RouteWitness.rest? code).bind unfilled?

/-- The reason why a module that reads scalar fields cannot have the member `declaration`: the first
constructor with a `size_t` field or more than 7 scalar bytes (`RouteWitness.smallCheck`), whose scalar
area the following setters do not finish initializing. None when it has no such constructor. -/
def wideConstructor? (declaration : Decl .impure) : Option String := do
  let .code code := declaration.value | none
  let node ← unfilled? code
  return s!"the counted route has no case for a constructor with a `size_t` field or more than 7 \
    scalar bytes beside reads of scalar fields, in {declaration.name}: \
    {codeText (localNames declaration code) node}"

/-- Possible member, header and arithmetic targets before the call table
is built. The witness check later resolves the exact index of each call. -/
def possibleTarget (declarations : List (Decl .impure)) (name : Name) : Bool :=
  let call : Code .impure := .let ⟨⟨.anonymous⟩, .anonymous, ImpureType.object, .fap name #[]⟩
    RouteWitness.stop
  -- `Calls.conversionNodes` checks the symbol and the body. These conversions
  -- have no ordinary header row, even when the name is the canonical one.
  let canonical := Source.canonical name
  declarations.any (·.name == name) || (Source.rowOf? name).isSome ||
    Source.Model.narrowToNatNames.contains canonical ||
    canonical == ``USize.toNat || canonical == ``UInt64.toNat ||
    (Contract.contractCallee? call).isSome || (Calls.natArithCall? call).isSome ||
    (Calls.intArithCall? call).isSome || Calls.natToIntNames.contains name ||
    Calls.natAbsNames.contains name

/-- Whether the route may take the module of the definitions `members` of `evaluation`, or the first
reason why not: every member with a join point receives its parameters individually
(`joinEntries`), each node has a case (`witness`), each `let` is an exclusiveness test, a box, an
unbox, a read of a scalar field, a partial application, an application of a local or passes
`ContractLine.checkValue`, in a module that reads scalar fields each wide constructor
is followed by setters covering its full words (`wideConstructor?`), each call is one of a member, of a
function of `lean.h` with a header row or a word conversion to `Nat`, of the contract registry,
of the Nat or the `Int` arithmetic, of `Int.natAbs` or of a table of standard externs, or the
read of a closed term (`readsOf` at the recording `recording`), with the tables (`takesTables`) the
active families have a refinement for each defined operation (`undefinedReason?`), and the
module passes the checks of the setters and of the deletions
(`declsInPlace`). `applies` is that of `needsOf`. The kernel decides the rest. -/
def checkModule (recording : Recording) (evaluation : Evaluation) (members : List Nat)
    (applies : Bool := false) : Except String Unit := do
  let declarations := declarationsOf evaluation members
  let reads := readsOf recording evaluation members
  let known := possibleTarget declarations
  unless joinEntries LeanHeader.constants.closureMaxArgs declarations do
    throw "a boxed entry with join points takes an argument array"
  let need := needsOf evaluation (bodiesOf declarations) applies
  if usesLinear (bodiesOf declarations) then
    unless !need.arrays && !need.closures && reads.isEmpty && linearOnly (tableFunctions evaluation) do
      throw "the array mark rule needs a module without other table calls, closed terms or closures"
  else if takesTables (bodiesOf declarations) && (undefinedReason? evaluation need).isSome then
    let excluded := excludedFamilies evaluation need (bodiesOf declarations)
    let checkedStore := usesCheckedStore (bodiesOf declarations)
    let omitted := if checkedStore then ownedNames ++ excluded else excluded
    if let some reason := undefinedReason? evaluation need omitted then throw reason
  if callsObjectTag (bodiesOf declarations) && !definesSymbol evaluation ["lean_obj_tag_nat"] then
    throw "the translation unit does not define lean_obj_tag_nat"
  for declaration in declarations do
    let .code code := declaration.value | throw s!"{declaration.name} has no body"
    let names := localNames declaration code
    discard <| witness (reads.node? fun name => if known name then some 0 else none) declaration.name
      names code
    if let some node := firstNode? (fun
        | .let node _ => match node.value with
            | .isShared _ | .box .. | .unbox _ | .sproj .. | .uproj .. | .fvar .. | .pap .. => false
            | .lit (.nat value) => 2 ^ 63 ≤ value
            | value => !ContractLine.checkValue [] [] value
        | _ => false) code then
      throw s!"the counted route has no case for a `let` of {declaration.name}: \
        {codeText names node}"
    if need.scalars then
      if let some reason := wideConstructor? declaration then throw reason
  unless CertiLean.Runtime.declsInPlace declarations ||
      (!need.closures && CertiLean.Runtime.declsInPlaceWith true declarations) do
    throw "a member stores a scalar field of an object, or deletes an object, that the checks of the \
      module do not find exclusive"

/-- Put the requested declaration first and include every helper and
explicit root. Table and ordinary checks must select the same file. -/
def selectedMembers (f : Name) (evaluation : Evaluation) (roots outside : List Name) :
    Except String (List Nat) := do
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
    | throw s!"no definition of {f}"
  let members := membersOf evaluation index roots outside
  let declarations := declarationsOf evaluation members
  if let some root := roots.find? fun root => !declarations.any (·.name == root) then
    throw s!"the requested member {root} has no definition with a body"
  return members

/-- The module of `f` and of the requested members `roots` in `evaluation` when the route may take
it (`checkModule`), as the indices of its definitions with that of `f` first (`membersOf`, with its
`outside`); else the reason, or the requested member that is none of them. -/
def candidate (f : Name) (recording : Recording) (evaluation : Evaluation)
    (roots : List Name := []) (applies : Bool := false) (outside : List Name := []) :
    Except String (List Nat) := do
  let members ← selectedMembers f evaluation roots outside
  checkModule recording evaluation members applies
  return members

/-- The global and its nullary initializer. A direct assignment needs only the slot. -/
structure InitializerRead where
  name : Name
  cName : String
  initName : String
  typeName : Name
  direct : Bool

/-- A decimal cell reads only the registered bytes. It can run before all the
other cells, while the memory is still the one produced by global initialization. -/
private def decimalCell (evaluation : Evaluation) (members : List Nat) : Bool :=
  match declarationsOf evaluation members with
  | [d] => match d.value with
    | .code body => d.params.isEmpty && decimalBody body
    | _ => false
  | _ => false

/-- The module and dependencies of one initializer. -/
structure CellModule where
  read : InitializerRead
  members : List Nat
  reads : Reads

deriving instance ToExpr for Source.Model.PlatformFlag

/-- An extern in the dependency chain selects a possible replay rule.
The kernel still checks the whole sequence. -/
private def initializerCall? (evaluation : Evaluation) (cells : Array CellModule)
    (accepts : Name → Bool) : Option Name :=
  cells.findSome? fun cell => (declarationsOf evaluation cell.members).findSome? fun d => do
    let .code code := d.value | none
    let .let decl _ ← firstNode? (fun
      | .let decl _ => match decl.value with
        | .fap f _ => accepts f
        | _ => false
      | _ => false) code | none
    let .fap f _ := decl.value | none
    return f

/-- A platform query requires both answers to work in the replay. -/
private def platform? (evaluation : Evaluation) (cells : Array CellModule) :
    Option Source.Model.PlatformFlag := do
  let f ← initializerCall? evaluation cells fun f => Source.Model.PlatformFlag.all.any (·.name == f)
  Source.Model.PlatformFlag.all.find? (·.name == f)

/-- The modules `seen` with those of the initializers of `read` and of the cells that it reads in
turn, each after the cells that it reads; an error with the reason when the route does not take one
of them. The reads of closed terms have no cycle: a closed term reads only closed terms extracted
from its own subterms. -/
partial def visitCell (recording : Recording) (evaluation : Evaluation) (seen : Array CellModule)
    (read : Once.Read) : Except String (Array CellModule) := do
  if seen.any (·.read.name == read.name) then return seen
  let members ← match candidate read.name recording evaluation with
    | .ok members => pure members
    | .error reason => do
      let some i := evaluation.definitions.findIdx? (·.declaration.name == read.name)
        | throw reason
      unless decimalCell evaluation [i] || Numbers.word (declarationsOf evaluation [i]) do
        throw s!"the initializer of {read.name}: {reason}"
      pure [i]
  let reads := readsOf recording evaluation members
  let seen ← reads.cells.foldlM (visitCell recording evaluation) seen
  return seen.push ⟨⟨read.name, read.cName, read.initName, read.typeName, false⟩, members, reads⟩

/-- The modules of the initializers of the once cells `cells` and of the cells that they read in
turn, each after the cells that it reads (`visitCell`). -/
def closure (recording : Recording) (evaluation : Evaluation) (cells : List Once.Read) :
    Except String (Array CellModule) :=
  cells.foldlM (visitCell recording evaluation) #[]

/-- The ground statics of `reads` and of the modules `cells`, each once. -/
def staticsOf (reads : Reads) (cells : Array CellModule) : Array (Name × String) :=
  cells.foldl (init := reads.statics) fun found cell =>
    cell.reads.statics.foldl (init := found) fun found entry =>
      if found.any (·.1 == entry.1) then found else found.push entry

/-- Close the direct reads under initializer dependencies. Linked definitions can occur after
their readers in the recording, so a single reverse pass over declarations would miss some.
Keep declaration order within each module and put imported modules first when building the proof.
The kernel checks that every read is available at its point in this order. -/
def directModules (recording : Recording) (evaluation : Evaluation)
    (statics : Array (Name × String)) (moduleIndex : Name → Nat) :
    Except String (Array CellModule) := do
  let env := recording.emitEnvironment
  let declarations := recording.internalized.declarations
  let mut needed := statics.map Prod.fst
  let mut found : Array CellModule := #[]
  for _ in [:declarations.size] do
    let size := found.size
    for decl in declarations.reverse do
      let name := decl.name
      unless needed.contains name && !found.any (·.read.name == name) do continue
      let some info := evaluation.functions.lookup name | continue
      unless info.referenceMode == .ordinary do continue
      if env.isIOUnitInitFn name || env.isIOUnitBuiltinInitFn name ||
          (env.initFnName? name).isSome || (env.builtinInitFnName? name).isSome then
        throw s!"{name} has an IO initializer"
      let .const typeName [] := decl.type | throw s!"unsupported type of {name}"
      let members ← candidate name recording evaluation
      let reads := readsOf recording evaluation members
      needed := needed ++ reads.statics.map Prod.fst
      found := found.push ⟨⟨name, info.cName, info.initName, typeName, true⟩, members, reads⟩
    if found.size == size || found.size == needed.size then break
  let ordered := declarations.filterMap fun decl => found.find? (·.read.name == decl.name)
  return ordered.toList.mergeSort (fun a b =>
    moduleIndex a.read.name <= moduleIndex b.read.name) |>.toArray

/-- Move each initializer behind those of the constants and cells that it reads, and keep the order otherwise.
The reads have no cycle, so a chain of them is at most as long as the list. -/
private def inDependencyOrder (cells : Array CellModule) : Array CellModule :=
  cells.foldl (place cells.size) #[]
where
  /-- Append `cell` behind its missing dependencies. -/
  place : Nat → Array CellModule → CellModule → Array CellModule
  | 0, placed, _ => placed
  | fuel + 1, placed, cell =>
    if placed.any (·.read.name == cell.read.name) then placed else
      let before := cells.filter fun other => other.read.name != cell.read.name &&
        (cell.reads.statics.any (·.1 == other.read.name) ||
          cell.reads.cells.any (·.name == other.read.name))
      (before.foldl (place fuel) placed).push cell

/-- Insert the cold reads required by each assignment before it. A newly discovered
cell can refer to another direct initializer. Recompute the direct order only when
the dependency set grows. Each iteration then adds at least one declaration.
A constant that only a cell reads goes before this cell (`inDependencyOrder`).
Each initializer's certificate checks that it reads only the prefix already filled. -/
def initializationOrder (recording : Recording) (evaluation : Evaluation)
    (reads : Reads) (moduleIndex : Name → Nat) : Except String (Array CellModule) := do
  let once ← closure recording evaluation reads.cells
  let direct := (directModules recording evaluation · moduleIndex)
  let mut constants ← direct (staticsOf reads once)
  if constants.all (·.reads.cells.isEmpty) then return constants ++ once
  for _ in [:recording.internalized.declarations.size + 1] do
    let mut result := #[]
    for unit in constants do
      result ← unit.reads.cells.foldlM (visitCell recording evaluation) result
      result := result.push unit
    result ← reads.cells.foldlM (visitCell recording evaluation) result
    let more ← direct (staticsOf reads result)
    if more.size == constants.size then return inDependencyOrder result
    constants := more
  throw "the initializer dependencies did not stabilize"

/-- The statics present before the first assignment. -/
def groundOf (reads : Reads) (cells : Array CellModule) : Array (Name × String) :=
  (staticsOf reads cells).filter fun entry => !cells.any (·.read.name == entry.1)

/-- The first static of `statics` that the kernel's checks of the ground statics at the initial memory
(`Closing.Input.groundReadCheck`, `Closing.Input.groundValueCheck`) reject, in a unit with the items
`items` and the declarations `declarations`: its pointer global holds no address (the constant of
another unit, or one that a module initializer computes), or it points to an object other than a
string or a constructor with one object field per word. -/
def unheld? (items : List EmitC.Surface.ExternalItem) (declarations : Array (Decl .impure))
    (statics : List (Name × String)) : Option Name :=
  (statics.find? (!held ·)).map (·.1)
where
  /-- Whether the checks take the static `entry`. -/
  held (entry : Name × String) : Bool :=
    match EmitC.ToClight.pointerTarget? items entry.2 with
    | none => false
    | some target =>
        !statics.any (·.2 == target) &&
          match EmitC.ToClight.pointerGroundValue? items 1 entry.2,
              EmitC.ToClight.persistentConstructor? items target with
          | some (.string _), _ => true
          | _, some (header, words) => declarations.any fun declaration =>
              declaration.name == entry.1 && match constructorStatic? declaration with
                | some (tag, fields) => tag == header.tag && fields.length == words.length &&
                    (fields.zip words).all fun (field, word) => field.isWord items statics word
                | none => false
          | _, none => false

/-- A checked reader can use the closure plan directly even for an
empty sequence of stores. It must pass all the ordinary static checks. -/
private def fillablePlan (allowStaticClosure : Bool) (recording : Recording) (evaluation : Evaluation) (members : List Nat) (reads : Reads)
    (moduleIndex : Name → Nat := fun _ => 0) :
    Except String (Array CellModule × Bool) := do
  let order ← initializationOrder recording evaluation reads moduleIndex
  let (first, later) := order.partition fun c => !c.read.direct && decimalCell evaluation c.members
  if first.size > 1 then throw "a second decimal initializer needs preservation of its string global"
  let cells := first ++ later
  let modules := (members :: cells.toList.map (·.members)).map (declarationsOf evaluation)
  let needs := modules.map fun declarations => needsOf evaluation (bodiesOf declarations)
  -- A callback may occur off the executed path. Only a checked replay
  -- with no closure application can discharge such an initializer.
  let scalars := needs.any (·.scalars)
  if scalars then
    if let some reason := modules.flatten.findSome? wideConstructor? then throw reason
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let ground := groundOf reads cells
  if let some name := unheld? items recording.internalized.declarations ground.toList then
    -- A closure can fail the simple check and still have a static object.
    -- The ordinary static route supplies its own plan when there are no calls.
    if cells.isEmpty then
      if let some (missing, _) := ground.find? fun entry =>
          (EmitC.ToClight.pointerPosition? items entry.2).isNone then
        throw s!"the initial memory does not hold the constant {missing}"
      unless allowStaticClosure do
        throw s!"the simple ground check does not cover the static object of {name}"
    -- If a different static prevents the plan, report its own error.
    discard <| StaticInitial.planFor items evaluation recording ground
  return (cells, scalars)

/-- Direct initializers in declaration order, with once cells before their first use, and the
scalar-field switch needed by the entire group. Initializers can build closures, but none can apply one.
Ground statics must be held initially or covered by a checked static plan. -/
def fillable (recording : Recording) (evaluation : Evaluation) (members : List Nat) (reads : Reads)
    (moduleIndex : Name → Nat := fun _ => 0) :
    Except String (Array CellModule × Bool) :=
  fillablePlan false recording evaluation members reads moduleIndex

/-- `code` with `RouteWitness.stop` after its first node. -/
def alone : Code .impure → Code .impure
  | .let declaration _ => .let declaration RouteWitness.stop
  | .inc object count check persistent _ => .inc object count check persistent RouteWitness.stop
  | .dec object count check persistent objects _ =>
      .dec object count check persistent objects RouteWitness.stop
  | .oset object index value _ => .oset object index value RouteWitness.stop
  | .setTag object tag _ => .setTag object tag RouteWitness.stop
  | .sset object index offset value type _ =>
      .sset object index offset value type RouteWitness.stop
  | .uset object index value _ => .uset object index value RouteWitness.stop
  | .del object _ => .del object RouteWitness.stop
  | .jp declaration _ =>
      .jp (.mk declaration.fvarId declaration.binderName declaration.params declaration.type
        RouteWitness.stop) RouteWitness.stop
  | .cases (.mk typeName resultType discriminant alternatives) =>
      .cases (.mk typeName resultType discriminant
        (alternatives.map (·.updateCode RouteWitness.stop)))
  | code => code

/-- The nodes of `code` that the check `accepts` of the route rejects each on its own, with
`RouteWitness.stop` after it, under the join declarations in scope: the reason of a rejection. -/
partial def rejectedNodes
    (accepts : RouteWitness → List (FunDecl .impure) → Code .impure → MetaM Bool) :
    RouteWitness → List (FunDecl .impure) → Code .impure → MetaM (List (Code .impure))
  | witness, env, code => do
    let node (single : RouteWitness) : MetaM (List (Code .impure)) := do
      return if ← accepts single env (alone code) then [] else [code]
    match witness, code with
    | .filled next, .let d rest =>
        let some suffix := RouteWitness.afterFill? true d rest (boxes := true) | return [code]
        let failures ← rejectedNodes accepts next env suffix
        if failures.isEmpty && !(← accepts witness env code) then return [code]
        return failures
    | .step step next, .let _ rest | .step step next, .inc _ _ _ _ rest
    | .step step next, .dec _ _ _ _ _ rest | .step step next, .oset _ _ _ rest =>
        return (← node (.step step .leaf)) ++ (← rejectedNodes accepts next env rest)
    | .plain next, .let _ rest | .plain next, .inc _ _ _ _ rest
    | .plain next, .dec _ _ _ _ _ rest | .plain next, .setTag _ _ rest
    | .plain next, .sset _ _ _ _ _ rest
    | .plain next, .uset _ _ _ rest | .plain next, .del _ rest =>
        return (← node (.plain .leaf)) ++ (← rejectedNodes accepts next env rest)
    | .fillJoin again next, .jp declaration rest =>
        let some (reuse, suffix) := sharedFill? declaration rest | return [code]
        let failures := (← rejectedNodes accepts again (declaration :: env) reuse) ++
          (← rejectedNodes accepts next env suffix)
        if failures.isEmpty && !(← accepts witness env code) then return [code]
        return failures
    | .join body next, .jp declaration rest =>
        return (← node (.join .leaf .leaf)) ++
          (← rejectedNodes accepts body env declaration.value) ++
          (← rejectedNodes accepts next (declaration :: env) rest)
    | .cases arms, .cases cases =>
        let inside ← (arms.zip cases.alts.toList).mapM fun (arm, alternative) =>
          rejectedNodes accepts arm env alternative.getCode
        return (← node (.cases (arms.map fun _ => .leaf))) ++ inside.flatten
    | _, _ => return if ← accepts witness env code then [] else [code]

/-- `body` at the variables of a body certificate: an entry world and an entry heap, and before them
the nesting depth of the applications when the module applies closures. -/
def withWorlds {α : Type} (use : ClosureUse) (body : Array Expr → TermElabM α) : TermElabM α := do
  let worlds (depths : Array Expr) : TermElabM α :=
    withLocalDeclD `entry ContractModule.blockAllocation fun entry =>
    withLocalDeclD `entryHeap ContractModule.heapType fun entryHeap =>
      body (depths ++ #[entry, entryHeap])
  if use == .applies then withLocalDeclD `depth (mkConst ``Nat) fun depth => worlds #[depth]
  else worlds #[]

/-- The profile `profile` of the member with the input `input`, whose definition names are distinct
by `nodup`, at the arities `globals` and the switch `smallTags`, with the calls of `getObjTagNat`
(`RouteProfile.withObjectTag`): the kernel checks that the lowered unit defines the
`lean_obj_tag_nat` of `lean.h`. -/
def withObjectTag (input nodup globals smallTags profile : Expr) : MetaM Expr := do
  let extended := mkApp3 (mkConst ``RouteProfile.withObjectTag) input RunCheck.trueRefl nodup
  let .forallE _ wrapper _ _ ← inferType extended | throwError "unexpected profile"
  let some (_, lhs, rhs) := wrapper.eq? | throwError "unexpected premise{indentExpr wrapper}"
  let #[_, runtime, projectionIds, header, _] := (← inferType profile).getAppArgs
    | throwError "unexpected profile{indentExpr profile}"
  return mkAppN extended
    #[← Body.kernelProveEq lhs rhs, runtime, projectionIds, header, globals, smallTags, profile]

/-- The proof that the program of `input` has the function that a natural literal of 64 bits calls
(`Closing.Input.DefinesWords`), for an input that is `Closing.Input.withWords` of another one. -/
def definesWords? (input : Expr) : MetaM (Option Expr) := do
  let some value ← unfoldDefinition? input | return none
  unless value.isAppOfArity ``Closing.Input.withWords 3 do return none
  return mkAppN (mkConst ``Closing.Input.definesWords_withWords) value.getAppArgs

/-- What the program of the certificate with the input `input` is (`Closing.Input.whole`), in one
sentence for the docstrings of the claims about the programs that contain it. -/
def programText (input : Expr) : MetaM String := do
  if (← definesWords? input).isSome then
    return "The program of the certificate is its C file together with the inline function \
      `lean_uint64_to_nat` of `lean.h`, which its natural literals from `2 ^ 32` on call, and the \
      declaration of `lean_big_uint64_to_nat`."
  return "The program of the certificate is its C file."

/-- A closed statement and proof with its public name and documentation. -/
abbrev Fact := Name × Expr × Expr × String

/-- Combine independent checks without changing any of their statements. -/
private def together? (name : Name) (facts : Array Fact) : Option Fact := do
  let (_, lastType, lastProof, _) ← facts.back?
  if facts.size == 1 then return facts[0]!
  let mut type := lastType
  let mut value := lastProof
  for (_, t, v, _) in facts.pop.reverse do
    value := mkApp4 (mkConst ``And.intro) t type v value
    type := mkAnd t type
  return (name, type, value, "The checks of all members of this module, in member order.")

/-- Publish the individual theorems by projecting a checked conjunction. -/
private def projectFacts (hooks : Module.Hooks) (name : Name) (facts : Array Fact) :
    TermElabM Unit := do
  if facts.size < 2 then return
  let mut proof ← Answers.constE name
  for (n, t, _, d) in facts, i in [:facts.size] do
    if i + 1 == facts.size then
      discard <| hooks.addTheorem n t proof d
    else
      discard <| hooks.addTheorem n t (.proj ``And 0 proof) d
      proof := .proj ``And 1 proof

/-- The kernel can share reductions of a program across all checks in one proof. -/
def addTogether (hooks : Module.Hooks) (name : Name) (facts : Array Fact) :
    TermElabM Unit := do
  let some (n, t, v, doc) := together? name facts | return
  discard <| hooks.addTheorem n t v doc
  projectFacts hooks name facts

/-- Check long lists of member proofs from the end. Each group proves its
members conjoined with the already checked suffix. Thus the final theorem
and the projections used by every member have exactly their original types.
Within each group the kernel still shares reductions of the program. -/
def addEntryGroups (hooks : Module.Hooks) (name : Name) (facts : Array Fact) (groupSize : Nat) :
    TermElabM Unit := do
  let limit := max 2 groupSize
  if facts.size ≤ limit then return ← addTogether hooks name facts
  let mut stop := facts.size
  let mut suffix := #[]
  let mut index := 0
  while stop > 0 do
    let start := stop - limit
    let part := if start == 0 then name else .num name index
    let group := facts.extract start stop ++ suffix
    let some (_, type, proof, doc) := together? part group
      | throwError "expected a group of member checks"
    discard <| hooks.addTheorem part type proof doc
    suffix := #[(part, type, ← Answers.constE part, doc)]
    index := index + 1
    stop := start
  projectFacts hooks name facts

/-- All initializers see the same recording. Check the independent facts in one
declaration, keeping the named conjunctions of each multi-member module and of
the singletons. Each group is projected before its individual members. -/
private def addInitializerFacts (hooks : Module.Hooks) (name : Name)
    (groups : Array (Name × Array Fact)) : TermElabM Unit := do
  let (singles, many) := groups.partition (·.2.size == 1)
  let singles := singles.flatMap (·.2)
  if many.isEmpty then return ← addTogether hooks name singles
  let parts := many.push (name, singles)
  let checks := parts.filterMap fun (n, facts) => together? n facts
  addTogether hooks (name ++ `all) checks
  for (n, facts) in parts do projectFacts hooks n facts

/-- Quote the targets and once cells for a joint body check just once. The
members of the recording have definitionally equal programs, which the kernel
checks at each use of this module in a member's proof. -/
def bodyModuleE (table : ContractModule.Table) (reads : Reads) (input : Expr) :
    MetaM Expr := do
  let programM := mkApp (mkConst ``Closing.Input.program) input
  let targetsM ← mkListLit (mkApp2 (mkConst ``CallTarget) programM table.functionsE)
    (table.targets programM)
  return mkApp5 (mkConst ``BodyModule.mk) programM table.functionsE targetsM table.staticsE
    (← mkListLit (mkApp (mkConst ``OnceTarget) programM)
      (← reads.cells.mapM fun read => Once.targetE input read))

/-- The name of the theorem with the check of the body of `member`. A module that applies closures
checks its bodies once for all programs that contain the program of its certificate
(`Closing.Input.RouteCalleeReady.BodyEverywhere`), and `member.bodyReady` is the case of its own
program. Another module checks `member.bodyReady` itself. -/
def checkedBody (use : ClosureUse) (member : Module.Member) : Name :=
  if use == .applies then member.bodyReady.appendAfter "_everywhere" else member.bodyReady

/-- The names of the locals of the body `code` and its witness for the check of the route, with the
reads `reads` of the tables of closed terms of `table`. -/
private def bodyWitness (table : ContractModule.Table) (reads : Reads) (member : Module.Member)
    (declaration : Decl .impure) (code : Code .impure) :
    MetaM (List (FVarId × Name) × RouteWitness) := do
  let names := localNames declaration code
  let target? (name : Name) := table.targetNames.findIdx? (· == some name)
  match witness (reads.node? target?) member.name names code with
  | .ok witness => return (names, witness)
  | .error reason => throwError "{member.name}: {reason}"

/-- Throw the nodes of the body `code` of the member `name` that the check of the route rejects at the
witness `witness`, or `error` when the kernel accepts the body. `check` is the check at a witness, the
join declarations in scope and a body, and `codeE` is the body. After a check that stopped at its limit
of steps (`timedOut`) the error stays as it is: these evaluations have no limit. -/
def rejectBody {α : Type} (name : Name) (names : List (FVarId × Name))
    (witness : RouteWitness) (code : Code .impure) (codeE : Expr) (error : Exception)
    (check : Expr → Expr → Expr → Expr) : MetaM α := do
  if timedOut error then throw error
  let funDeclType := mkApp (mkConst ``FunDecl) (mkConst ``Purity.impure)
  if ← Body.kernelTrue (check (← witnessExpr witness) (← mkListLit funDeclType []) codeE) then
    throw error
  let quoted (code : Code .impure) : MetaM Expr := do
    match Quote.quoteCode code with
    | .ok codeE => return codeE
    | .error reason => throwError "cannot quote a node: {reason}"
  let accepts (single : RouteWitness) (env : List (FunDecl .impure)) (code : Code .impure) :
      MetaM Bool := do
    let envE ← mkListLit funDeclType
      (← env.mapM fun declaration => return (← quoted (.jp declaration code)).getAppArgs[1]!)
    Body.kernelTrue (check (← witnessExpr single) envE (← quoted code))
  let nodes ← rejectedNodes accepts witness [] code
  throwError "the check of the counted route rejects in the body of {name}: \
    {"; ".intercalate (nodes.map (codeText names))}"

/-- The arguments of the facts on the body of a member of a module that applies closures, by the
names of their binders. -/
private def closureBody (plan : ContractModule.Plan) (table : ContractModule.Table)
    (needE excludedE : Expr) (externs smallTags : Bool) (member : Module.Member) :
    MetaM (List (Name × Expr)) := do
  return [(`input, member.input), (`ready, member.ready), (`members, plan.membersE),
    (`need, needE), (`externs, toExpr externs), (`smallTags, toExpr smallTags),
    (`closures, toExpr true), (`globals, plan.globalsE), (`functions, table.functionsE),
    (`pointers, table.staticsE), (`cells, table.cellsE), (`excluded, excludedE),
    (`checked, ← mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) [])]

/-- The check of the body of a member of a module that applies closures: the kernel evaluates it once
with the program, the runtime and the ghost as variables
(`Closing.Input.RouteCalleeReady.bodyEverywhere`). -/
private def withBodyEverywhere {α : Type} (add : Name → Expr → Expr → String → TermElabM α)
    (plan : ContractModule.Plan) (table : ContractModule.Table) (reads : Reads)
    (moduleE needE excludedE : Expr) (externs smallTags : Bool) (member : Module.Member)
    (declaration : Decl .impure) (code : Code .impure) : TermElabM α := do
  let (names, witness) ← bodyWitness table reads member declaration code
  let input := member.input
  let definesTag := mkApp (mkConst ``Closing.Input.DefinesObjectTag) input
  let objectTagE ← if callsObjectTag plan.bodies then do
      -- The wrapper belongs to the whole file. A fixed input lets the kernel
      -- reuse its lookup while checking each member at its own declaration.
      let tag := mkApp (mkConst ``Closing.Input.DefinesObjectTag) plan.inputE
      let some body ← unfoldDefinition? tag | throwError "unexpected premise"
      let some (_, lhs, rhs) := body.eq? | throwError "unexpected premise{indentExpr body}"
      mkAppM ``Option.some
        #[mkApp2 (mkConst ``PLift.up [.zero]) definesTag (← Body.kernelProveEq lhs rhs)]
    else pure (mkApp (mkConst ``Option.none [.zero]) (mkApp (mkConst ``PLift [.zero]) definesTag))
  let definesWords := mkApp (mkConst ``Closing.Input.DefinesWords) input
  let lifted := mkApp (mkConst ``PLift [.zero]) definesWords
  let wordsE := match ← definesWords? input with
    | some words => mkApp2 (mkConst ``Option.some [.zero]) lifted
        (mkApp2 (mkConst ``PLift.up [.zero]) definesWords words)
    | none => mkApp (mkConst ``Option.none [.zero]) lifted
  let body ← closureBody plan table needE excludedE externs smallTags member
  let given := body ++ [(`inline, RunCheck.trueRefl), (`objectTag, objectTagE), (`words, wordsE),
    (`module, moduleE), (`witness, ← witnessExpr witness)]
  let rule := ``Closing.Input.RouteCalleeReady.bodyEverywhere
  let partialE ← StaticInitial.atNames rule (given ++ [(`passes, RunCheck.trueRefl)])
  let passes ← ContractModule.binderAt (← inferType (mkConst rule)) partialE.getAppArgs.pop
  let proof ← forallTelescope passes fun worlds claim => do
    let some (_, checkE, _) := claim.eq? | throwError "expected the callee check"
    let some check ← unfoldDefinition? checkE | throwError "expected a check within a program"
    let checked ← shareResolver input plan.inputE check
    return mkApp partialE.appFn! (← mkLambdaFVars worlds checked)
  let type ← StaticInitial.atNames ``Closing.Input.RouteCalleeReady.BodyEverywhere body
  let action := add (checkedBody .applies member) type proof
    s!"The body of `{member.name}` passes the check of the counted route in every program that \
      contains the program of its certificate (`RouteWitness.check`, evaluated once by the kernel \
      with the program, the runtime and the ghost as variables): each node is one that the route \
      simulates (`Closing.Input.RouteCalleeReady.BodyEverywhere`). {← programText input}"
  attemptOr (limits := false) action fun error =>
    forallTelescope passes fun _ claim => do
      let some (_, checkE, _) := claim.eq? | throw error
      let positions ← StaticInitial.argumentNames ``Closing.Input.RouteCalleeReady.checkWithin
      let set (e : Expr) (name : Name) (value : Expr) : Expr :=
        mkAppN e.getAppFn (e.getAppArgs.set! ((positions.idxOf? name).getD 0) value)
      rejectBody member.name names witness code (mkApp (mkConst ``Closing.Input.code) input) error
        fun witnessE envE codeE =>
          set (set (set checkE `witness witnessE) `env envE) `code codeE

/-- Specialize the checked body without repeating its validation. The runtime
changes with the nesting depth and the optional bound on excess arguments. -/
private def ownBody (plan : ContractModule.Plan) (table : ContractModule.Table)
    (needE excludedE : Expr) (externs smallTags : Bool) (member : Module.Member)
    (runtime : Answers.Runtime) (worlds : Array Expr) (bound? : Option Expr := none) :
    MetaM Expr := do
  let ghostE := mkApp (mkConst ``MpzGhost.headed)
    (mkApp2 (mkConst ``MpzGhost.withMalloc) worlds[1]! worlds[2]!)
  let depth ← mkAppM ``HAdd.hAdd #[worlds[0]!, mkNatLit 1]
  let layersE ← mkAppM (if bound?.isSome then ``RouteLayers.direct else ``RouteLayers.nested)
    (#[runtime.fact ``RouteRuntime.layers] ++ bound?.toArray ++ #[depth, ghostE])
  StaticInitial.atNames ``Closing.Input.RouteCalleeReady.BodyEverywhere.own
    ((← closureBody plan table needE excludedE externs smallTags member) ++
      [(`everywhere, mkConst (checkedBody .applies member)),
       (`runtime, (← inferType layersE).getAppArgs[1]!), (`ghost, ghostE), (`layers, layersE)])

/-- The bodies of a module that applies closures in its own program, at every nesting depth of the
applications, every entry world and every entry heap: `checkedBody` at the runtime of the claims. -/
private def addOwnBodies (hooks : Module.Hooks) (plan : ContractModule.Plan)
    (table : ContractModule.Table) (needE excludedE : Expr) (externs smallTags : Bool)
    (members : List Module.Member) : TermElabM Unit := do
  let runtime ← Answers.runtime
  members.forM fun member => do
    let (type, proof) ← withWorlds .applies fun worlds => do
      let proof ← ownBody plan table needE excludedE externs smallTags member runtime worlds
      return (← mkForallFVars worlds (← inferType proof), ← mkLambdaFVars worlds proof)
    discard <| hooks.addTheorem member.bodyReady type proof
      s!"The body of `{member.name}` passes the check of the counted route at every entry world and \
        entry heap, at every nesting depth of the applications of closures \
        (`{checkedBody .applies member}` in the program of the C file): each node is one that the \
        route simulates (`RouteBodyReady`)."

/-- Prepare the closed body proof in its local world context, for a module that applies no closure, at the base
runtime of the scope (`Answers.withRuntime`), over which the statement is quantified. A single check adds the theorem
here. For a joint check, return the statement and proof to the caller instead. -/
private def withBodyReady {α : Type} (add : Name → Expr → Expr → String → TermElabM α)
    (plan : ContractModule.Plan) (table : ContractModule.Table)
    (reads : Reads) (moduleE needE excludedE : Expr) (smallTags : Bool) (use : ClosureUse)
    (member : Module.Member) (declaration : Decl .impure) (code : Code .impure) (reference? : Option Expr := none) :
    TermElabM α := do
  let (names, witness) ← bodyWitness table reads member declaration code
  let programM := mkApp (mkConst ``Closing.Input.program) member.input
  let certificateM := mkApp (mkConst ``Closing.Input.programCertificate) member.input
  let declarationM := mkApp (mkConst ``Closing.Input.declaration) member.input
  let joinsE := mkApp (mkConst ``EndToEnd.joinsOf) declarationM
  let tailsE := mkConst ``Bool.true
  let declarationType := mkApp (mkConst ``Decl) (mkConst ``Purity.impure)
  let checkedE ← mkListLit declarationType []
  let runtime ← Answers.runtime
  withWorlds use fun worlds => do
      let some nodupE ← plan.arrayNodup? member.input | throwError "no distinct definition names"
      let ghostE := mkApp (mkConst ``MpzGhost.headed)
        (mkAppN (mkConst ``MpzGhost.withMalloc) worlds)
      let profileE := mkAppN
        (mkConst (if use == .builds then ``RouteProfile.closuresAt else ``RouteProfile.header))
        #[member.input, RunCheck.trueRefl, plan.globalsE, mkApp runtime.base ghostE, ghostE,
          mkApp (mkConst ``Source.Model.Externs.on) runtime.externs,
          mkApp (runtime.fact ``RouteRuntime.layers) ghostE, nodupE, toExpr smallTags]
      let profileE ← match ← definesWords? member.input with
        | some words =>
          mkAppOptM ``RouteProfile.withWords
            #[member.input, words, none, none, none, none, profileE]
        | none => pure profileE
      let profileE ← if callsObjectTag plan.bodies then
          withObjectTag plan.inputE plan.namesNodupE plan.globalsE (toExpr smallTags) profileE
        else pure profileE
      let profileArguments := (← inferType profileE).getAppArgs
      let runtimeE := profileArguments[1]!
      let idsE := profileArguments[2]!
      let calleeE := mkAppN (mkConst ``Closing.Input.RouteCalleeReady.callee)
        #[member.input, member.ready, programM, runtimeE, ← Module.sameInputE member.input programM]
      let codeE ← mkAppM ``JoinedCallee.code #[calleeE]
      -- needsExpr builds RouteConfig.mk with the original switches as its first argument.
      let switches := needE.getArg! 0
      let switch (field : Name) := mkApp (mkConst field) switches
      let dropsE := switch ``RouteNeeds.drops
      let tagsE := switch ``RouteNeeds.tags
      let scalarsE := switch ``RouteNeeds.scalars
      let closuresE := toExpr use.any
      let funDeclType := mkApp (mkConst ``FunDecl) (mkConst ``Purity.impure)
      let args := #[programM, runtimeE, idsE, plan.primitivesE, table.functionsE, profileE,
        moduleE, plan.declarationsE, calleeE, tailsE, joinsE, dropsE, tagsE, scalarsE, closuresE,
        excludedE, checkedE]
      let type ← mkAppM ``RouteBodyReady
        #[certificateM, programM, runtimeE, idsE, plan.declarationsE, plan.primitivesE,
          table.functionsE, calleeE, table.staticsE, table.cellsE, tailsE, joinsE, dropsE, tagsE,
          scalarsE, closuresE, excludedE, checkedE, mkConst ``JoinEnv.empty, codeE]
      -- The first eight arguments of RouteBodyReady describe the program
      -- certificate. Supply them directly to check_sound instead of unifying
      -- every projection of the same call table again for each member.
      let certificate := type.getAppArgs.extract 0 8
      let body := args ++ #[← witnessExpr witness, ← mkListLit funDeclType [], codeE]
      let checked ← match reference? with
        | none => pure RunCheck.trueRefl
        | some reference =>
          let check := mkAppN (mkConst ``RouteWitness.check) (#[profileArguments[3]!] ++ body)
          shareResolver member.input reference check
      let proof := mkAppN (mkConst ``RouteWitness.check_sound)
        (certificate ++ body ++ #[checked])
      -- A joint check has the bodies of several modules, each with its own base runtime.
      let (type, value) ← Answers.closedRuntime false (← mkForallFVars worlds type) (← mkLambdaFVars worlds proof)
      -- The kernel reduces the check when it checks the proof. Only repeat it for diagnostics.
      let action := add member.bodyReady type value
        s!"The body of `{member.name}` passes the check of the counted route at every entry world and \
          entry heap (`RouteWitness.check`, evaluated by the kernel): each node is one that \
          the route simulates (`RouteBodyReady`)."
      attemptOr (limits := false) action fun error =>
        rejectBody member.name names witness code codeE error fun witnessE envE codeE =>
          mkAppN (mkConst ``RouteWitness.check)
            (#[profileArguments[3]!] ++ args ++ #[witnessE, envE, codeE])

/-- The check of the body of the member `member` with the body `code`, from one evaluation of
`RouteWitness.check` by the kernel, with the reads `reads` of the tables of closed terms of
`table`: `RouteBodyReady` of its callee at every entry world and entry heap, or, when the module
applies closures (`use`), in every program that contains the program of the certificate
(`withBodyEverywhere`). It holds for every base runtime that meets the premise of the scope
(`Answers.withRuntime`). When `externs` holds, the bodies may call the tables of standard externs, and when
`smallTags` holds, a `cases` of its source primitives reads only tags below `2 ^ 32`. -/
def addBodyReady (hooks : Module.Hooks) (plan : ContractModule.Plan) (table : ContractModule.Table)
    (reads : Reads) (needE excludedE : Expr) (externs smallTags : Bool) (use : ClosureUse)
    (member : Module.Member) (declaration : Decl .impure) (code : Code .impure) :
    TermElabM Unit := do
  let moduleE ← bodyModuleE table reads member.input
  let add (n : Name) (t v : Expr) (d : String) : TermElabM Unit := discard <| hooks.addTheorem n t v d
  if use == .applies then
    withBodyEverywhere add plan table reads moduleE needE excludedE externs smallTags member
      declaration code
  else
    withBodyReady add plan table reads moduleE needE excludedE smallTags use member declaration code

/-- Combine the member body at a chosen runtime with the table checks. -/
private def tablesCalleeAt (plan : ContractModule.Plan) (table : ContractModule.Table)
    (index : Nat) (member : Module.Member) (ready : Expr) : MetaM Expr := do
  -- From the program on: the runtime, the identifiers, the module, the primitives, the function map,
  -- the callee, the tables, the switches and the lists of names.
  let arguments := (← inferType ready).getAppArgs
  let arguments := arguments.extract (arguments.size - 19) (arguments.size - 2)
  -- Resolve the table once. Only freshness depends on the current declaration.
  let same ← mkEqRefl (mkApp (mkConst ``Closing.Input.recording) plan.inputE)
  let check (rule : Name) (entries : Expr) :=
    mkAppN (mkConst rule) #[member.input, plan.inputE, same, entries,
      RunCheck.trueRefl, RunCheck.trueRefl]
  return mkAppN (mkConst ``Closing.Input.RouteCalleeReady.tablesCallee)
    (#[member.input, member.ready, plan.membersE, ← Module.memOf plan.membersE index] ++
      arguments.extract 0 2 ++ #[← Module.sameInputE member.input arguments[0]!] ++
      arguments.extract 2 6 ++ arguments.extract 7 17 ++
      #[Module.lookupOf member, check ``Closing.Input.staticTableAt table.staticsE,
        check ``Closing.Input.onceCellsAt table.cellsE, ready])

/-- The premise `callees` of `routeTablesModuleCallRefinesOver`,
`routeBuiltModuleCallRefines` and
`routeClosuresModuleCallRefines` at the member at the position `index` of the
module, from its body certificate at the variables `worlds` (`withWorlds`,
`RouteCalleeReady.tablesCallee`), with the checks of the tables of `table` by the kernel. -/
def tablesCallee (plan : ContractModule.Plan) (table : ContractModule.Table) (index : Nat)
    (member : Module.Member) (worlds : Array Expr) : MetaM Expr := do
  tablesCalleeAt plan table index member (mkAppN (← Answers.constE member.bodyReady) worlds)

/-- The premise `builtCode` of `routeClosuresModuleCallRefines`, of the type
`type`, on the C functions of the closures that the module builds, for the members `members` with
the call targets `targets` (`Closing.BuiltCode.of_checks`): for a member in `built` its call target,
the kernel's evaluation of `Closing.builtCheck` and the equation of the C types by reflexivity; for
another member the decision that it is not in `built`. -/
def builtCode (type : Expr) (built : List Name) (members : List Module.Member)
    (targets : List Expr) : MetaM Expr :=
  forallTelescope type fun binders conclusion => do
    let unexpected {α : Type} : MetaM α := throwError "unexpected statement{indentExpr type}"
    let #[program, base, functions, declarationsE, code, builtE] := conclusion.getAppArgs
      | unexpected
    let #[_, context, _] := (← inferType binders[1]!).getAppArgs | unexpected
    let some membersE := declarationsE.getAppArgs.back? | unexpected
    let proof := mkAppN (mkConst ``Closing.BuiltCode.of_checks)
      #[program, base, functions, membersE, code, builtE, context, binders[1]!]
    let .forallE _ checksType _ _ ← inferType proof | unexpected
    let predicate ← Module.memPredicate checksType
    let checks ← (members.zip targets).mapM fun (member, target) => do
      let .forallE name memberType claim _ := (mkApp predicate member.input).headBeta | unexpected
      unless built.contains member.name do
        let absent ← mkDecideProof (mkNot memberType)
        return (member.input, .lam name memberType
          (mkApp2 (mkConst ``False.elim [.zero]) claim (.app absent (.bvar 0))) .default)
      let .app (.app (.const ``Exists levels) targetType) exists_ := claim | unexpected
      let some (named, rest) := (exists_.beta #[target]).and? | unexpected
      let some (checked, types) := rest.and? | unexpected
      let proof := mkApp4 (mkConst ``And.intro) named rest (← Calls.reflProof named)
        (mkApp4 (mkConst ``And.intro) checked types (← Calls.reflProof checked)
          (← Calls.reflProof types))
      return (member.input, .lam name memberType
        (mkApp4 (mkConst ``Exists.intro levels) targetType exists_ target proof) .default)
    mkLambdaFVars binders
      (mkApp proof (← Module.forallMem (mkConst ``Closing.Input) predicate checks))

/-- The input `ns.input` of the definition `name` at `index` of the evaluation of `context`, at the
inline-closure header (`Module.Context.routeInput`). -/
def addInput (hooks : Module.Hooks) (context : Module.Context) (ns name : Name) (index : Nat) :
    TermElabM Expr := do
  hooks.addDefinition (ns ++ `input) (mkConst ``Closing.Input) (← context.routeInput index)
    s!"The C definition of `{name}` in the evaluation of the recording of `{context.f}`."
  return mkConst (ns ++ `input)

/-- A module that the route has certified under `ns`: the inputs of its members, its first
definition, the tables of the closed terms that it reads, the arguments of its claim `ns.refines` after
these tables and the values (the declarations, the function, the declaration and the code), the base
runtime and the projection identifiers of the claim, and what the claim says of closures. -/
structure ModuleClaim where
  ns : Name
  /-- Slice proofs shared by every initializer in the recording. -/
  selection : ContractModule.ProgramSelection
  first : Module.Member
  inputs : List Expr
  membersE : Expr
  staticsE : Expr
  cellsE : Expr
  claim : Array Expr
  /-- The base runtime of the scope in which the claim is used (`Answers.withRuntime`). -/
  baseE : Expr
  idsE : Expr
  /-- The switch of its source model: the calls of the tables of standard externs, or none. -/
  externsE : Expr
  /-- The contracts that it asks of the base runtimes (`RouteRuntime`). -/
  askedE : Expr
  /-- Whether a `cases` of its source model reads only tags below `2 ^ 32`. -/
  smallTagsE : Expr
  /-- The membership of the first declaration in the module, and that its value is its body. -/
  memE : Expr
  isCodeE : Expr
  /-- What its bodies do with closures. -/
  use : ClosureUse
  /-- The arguments of its claim about closures, none without them: its function table, the arities of
  its partial applications, and for a module that applies closures the functions that it partially
  applies and certifies itself. -/
  closures : Array Expr
  /-- A separate proof on the target when a cached value depends on word arithmetic. -/
  word? : Option Expr := none

/-- What the docstring of a claim at `smallTags = true` says of the default arms. -/
def smallTagsText : String :=
  ", where a `cases` with a default arm is taken only on tags below 2^32 (`Primitives.smallTags`)"

/-- What the docstring of a claim at the tables of standard externs says of the answers of the foreign
calls. -/
def answersText : String :=
  ", for every relation `gives` between the foreign calls and their answers, and for all changes that other \
    threads make around a call (`Source.Model.ForeignAnswers`)"

/-- What a claim asks of the base runtimes, for a docstring. -/
def contractsText (asked : Expr) (externs : Bool) : MetaM String := do
  let some names := Answers.contractNames? asked | throwError "contracts without words{indentExpr asked}"
  let names := names ++ if externs then ["the tables of standard externs"] else []
  return if names.isEmpty then "the layers of the route, and no contract" else
    s!"the layers of the route and the contracts of {", of ".intercalate names}"

/-- The code maps of the claims about closures, for a docstring. -/
def codesText : String := "at every code map with the pointers of the program (`CodePointers`)"

/-- **The contracts that the claim of a module asks of the base runtimes** (`RouteRuntime`): of each family with a
function of `lean.h` in the function map of the module (`Closing.selectedContracts`), and the registry for a
conversion of a bit vector. A function of these families handles small numbers itself and calls a function of the
runtime for big ones. A module without them asks for none. The second part is the proof that the list has the
contracts of the map. -/
def askedOf (table : ContractModule.Table) (natSelectedE arithSelectedE : Expr)
    (linear checkedStore : Bool) :
    MetaM (Expr × Expr) := do
  let lemmaE := mkAppN (mkConst ``Closing.selectedContracts_among)
    #[table.selectionE, table.intSelectedE, natSelectedE, arithSelectedE]
  -- Each premise of the lemma is about one family: when a function of it is in the map (`condition`), its contracts
  -- are in the list.
  let families ← forallTelescope (← inferType lemmaE) fun premises _ => do
    (premises.extract 1 5).mapM fun premise => do
      let .forallE _ condition (.forallE _ _ (.forallE _ member _ _) _) _ ← inferType premise
        | throwError "unexpected premise on a family of contracts"
      let some (_, check, _) := condition.eq? | throwError "unexpected condition{indentExpr condition}"
      return (member.getArg! 3, condition, ← Body.kernelTrue check)
  let mut parts := families.filterMap fun (family, _, used) => if used then some family else none
  let registry := mkConst ``Contract.registry
  if table.conversions?.isSome && !parts.contains registry then parts := parts.push registry
  if linear then parts := parts.push (mkConst ``Contract.ArrayLinear.entries)
  if checkedStore then parts := parts.push (mkConst ``OwnedCall.entries)
  let askedE ← Answers.appended parts
  let proofs ← families.mapM fun (family, condition, used) =>
    withLocalDeclD `chosen condition fun chosen => do
      mkLambdaFVars #[chosen] (← if used then Answers.subsetE family askedE else do
        let part ← mkAppOptM ``HasSubset.Subset #[none, none, some family, some askedE]
        mkAbsurd part chosen (mkConst ``Bool.false_ne_true))
  return (askedE, mkAppN lemmaE (#[askedE] ++ proofs))

/-- Prepare member inputs and independent entry checks for one module. -/
def prepareEntries (hooks : Module.Hooks) (context : Module.Context)
    (ns : Name) (inputE : Expr) (previous? : Option Module.Member := none) :
    TermElabM (Array Module.Member × Array Fact) := do
  let { f, evaluation, .. } := context
  let some index := context.members.head? | throwError "no definition of {f}"
  -- The members with the entry facts of their callees.
  let mut members : Array Module.Member := #[]
  let mut entries := #[]
  let sameRecord ← mkEqRefl context.recordE
  -- Check entries on the recorded evaluation, including any callable names.
  -- This avoids proving a second spelling of all globals for each module.
  let sameEvaluation ← mkEqRefl context.evaluationE
  for j in context.members do
    let some definition := evaluation.definitions[j]? | throwError "no definition {j}"
    let name := definition.declaration.name
    let memberNs := if j == index then ns else certificateChild (ns ++ `callee) name
    let input ← if j == index then pure inputE else addInput hooks context memberNs name j
    let ready := memberNs ++ `ready
    let proof := match previous? with
      | some previous =>
        -- The reader supplies the name proof. Only the initializer's own entry
        -- checks run again, using the reader's parameter resolver.
        let args := #[input, previous.input, sameRecord, context.evaluationE, sameEvaluation]
        let checked := mkAppN (mkConst ``Closing.Input.of_entryChecksInKernel)
          (args ++ #[toExpr true, RunCheck.trueRefl])
        mkAppN (mkConst ``Closing.Input.of_checkedRecording) (args ++ #[previous.ready, checked])
      | none =>
        mkAppN (mkConst ``Closing.Input.of_sharedChecksInKernel)
          #[input, inputE, sameRecord, context.evaluationE, sameEvaluation, RunCheck.trueRefl]
    entries := entries.push (ready, mkApp (mkConst ``Closing.Input.RouteCalleeReady) input, proof,
      s!"The body of `{name}` passes the entry checks of a callee of the counted route \
        (`Closing.Input.routeChecksWith`).")
    members := members.push
      { name, input, ready := mkConst ready, bodyReady := memberNs ++ `body_ready }
  return (members, entries)

/-- The body checks precede the module theorem, so several modules may share the reductions
of their common program. Keep the individual checks for failure diagnostics. -/
private structure PendingModule where
  bodies : Array Fact
  individually : TermElabM Unit
  finish : TermElabM (ModuleClaim × Fact)

/-- Check the independent bodies together, retaining the diagnostic of each rejected node. -/
private def checkBodies (hooks : Module.Hooks) (name : Name) (pending : Array PendingModule) :
    TermElabM Unit := do
  let facts := pending.flatMap (·.bodies)
  let separate := pending.forM (·.individually)
  if facts.isEmpty then return ← separate
  attemptOr (limits := false) (addTogether hooks name facts) fun error => do
    stepFails name error
    separate

/-- What the module of an initializer takes from the reader of its cell: both have the program of one
C file. -/
private structure SharedFacts where
  /-- A theorem `ExternsReady` about the program. -/
  externs : Name
  /-- The theorem `TableFunctions` about the program. -/
  functions : Name
  selection : ContractModule.ProgramSelection
  word : Bool

/-- A counted function map, its checked header links and the selection
of contracts used by its arithmetic and conversion targets. -/
structure SelectedTable where
  plan : ContractModule.Plan
  linksE : Expr
  linkedE : Expr
  reads : Reads
  table : ContractModule.Table
  selection : ContractModule.ProgramSelection

/-- Check the same member, header, arithmetic and conversion targets for
the ordinary route and for modules with a separate table of calls. -/
def selectTable (hooks : Module.Hooks) (context : Module.Context) (ns : Name)
    (recording : Recording) (inputE : Expr) (members : Array Module.Member)
    (membersE : Expr) (smallTags tables : Bool)
    (shared : Option ContractModule.ProgramSelection := none) : TermElabM SelectedTable := do
  let evaluation := context.evaluation
  let inputType := mkConst ``Closing.Input
  let programE := mkConst (ns ++ `program)
  let declarations := declarationsOf evaluation context.members
  let bodies := bodiesOf declarations
  unless bodies.length == context.members.length do throwError "a member of the module has no body"
  let first := members[0]!
  let declarationOf := mkConst ``Closing.Input.declaration
  let declarationsE ← mkAppM ``List.map #[declarationOf, membersE]
  let globalsE ← Counted.aritiesE declarationsE
    (Counted.memberTargetsE? evaluation context.evaluationE context.members)
  let smallTagsE := toExpr smallTags
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkApp (mkConst ``CertiLean.Source.Model.primsAt) smallTagsE) globalsE
  let nodupOf (input : Expr) : MetaM Expr :=
    mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) input]
  let namesNodupE ← nodupOf inputE
  -- The functions of `lean.h` with a header row, and the kinds of the Nat and the `Int` arithmetic
  -- that a body calls, in join bodies too.
  let headers ← Calls.headersIn evaluation context.members inputE
  let (linksE, linkedE) ← Calls.headerLinks headers
  let linkedE := Calls.externLinked headers linksE linkedE
  let natArithNodes ← (EmitC.NatArithClight.Kind.all.filter fun kind =>
      bodies.any (anyNode fun node => (Calls.natArithCall? node).any (·.1 == kind))).filterMapM
    fun kind => Calls.natArithNode? evaluation inputE namesNodupE true kind
  let (natSelectedE, natSlicedE) ← Calls.natArithSelection inputE natArithNodes
  let intArithNodes ← (EmitC.IntArithClight.Kind.all.filter fun kind =>
      bodies.any (anyNode fun node => (Calls.intArithCall? node).any (·.1 == kind))).filterMapM
    fun kind => Calls.intArithNode? evaluation inputE namesNodupE true kind
  let (arithSelectedE, arithSlicedE) ← Calls.intArithSelection inputE intArithNodes (core := true)
  let reads := readsOf recording evaluation context.members
  let request : ContractModule.Request :=
    { memberRoots := [], hooks, context, header := true, headers, linksE, linkedE,
      arrayExternals? := none, recorded := #[], ns? := none, released := false, beside := true }
  let plan : ContractModule.Plan := { (default : ContractModule.Plan) with
    declarations, declarationsE, bodies, ns, inputType, inputE, programE, first, members, membersE,
    globalsE, primitivesE, namesNodupE, arrayNodup? := fun input => some <$> nodupOf input
    array := true, counted := true, drops := true, natArith := true, natArithNodes, natSelectedE,
    natSlicedE, intArith := true, intArithNodes, arithSelectedE, arithSlicedE,
    absExternal := callsNatAbs bodies
    callsNatToInt := bodies.any (anyNode fun node => (Calls.natToIntCallee? node).isSome)
    statics := reads.statics, reads := reads.cells, tables }
  let (table, selection) ← ContractModule.tableWithSelection request plan shared
    (conversions := true)
  return { plan, linksE, linkedE, reads, table, selection }

/-- Only these facts are needed by the header functions. A caller with
visible host events can supply them without requiring all traces to be empty.
The extra conversion contracts are checked only for a selected conversion. -/
structure MapFacts where
  base : Expr
  isScalar : Expr
  refCount : Expr
  part : Expr → MetaM Expr
  registry : MetaM Expr

/-- The ordinary route obtains the header facts from its runtime premise. -/
def MapFacts.ofRuntime (runtime : Answers.Runtime) : MapFacts where
  base := runtime.base
  isScalar := runtime.fact ``RouteRuntime.isScalar
  refCount := runtime.fact ``RouteRuntime.refCount
  part among := mkAppM ``RouteRuntime.part #[runtime.proof, among]
  registry := runtime.contracts (mkConst ``Contract.registry)

/-- The simulation law required of each selected arithmetic header. -/
inductive MapScope where
  | ordinary
  | readable
  | headers
  deriving BEq

/-- Use the same checked selections for each supported storage invariant. -/
def mapProofFor (scope : MapScope) (plan : ContractModule.Plan) (table : ContractModule.Table)
    (runtime : MapFacts) (linksE linkedE amongE needE idsE givesE onE omittedE
      tablesE notExternE : Expr) (separate : Bool) : MetaM (Expr × Expr) := do
  let { inputE, membersE, first, programE, natSelectedE, natSlicedE,
        arithSelectedE, arithSlicedE, .. } := plan
  let entryOf (member : Module.Member) : Expr :=
    mkApp2 (mkConst ``Closing.Input.RouteCalleeReady.toCalleeEntryReady) member.input member.ready
  let baseE := runtime.base
  let isScalarE := runtime.isScalar
  -- The premises of the function map (`CalleeEntryReady.routeFunctions`) up to the switches, which
  -- all claims share.
  let module := #[inputE, entryOf first, membersE, linksE, linkedE, baseE, isScalarE]
  let contractsE ← runtime.part amongE
  let slices := #[idsE, table.selectionE, table.slicedE, table.intSelectedE, Calls.natToIntIdsE,
    table.intSlicedE, natSelectedE, natSlicedE, arithSelectedE, arithSlicedE, contractsE, needE]
  let selected := #[inputE, membersE, linksE, table.selectionE, table.intSelectedE,
    Calls.natToIntIdsE, natSelectedE, arithSelectedE]
  if scope == .headers && table.conversions?.isSome then
    throwError "the selected bit-vector conversions need the ordinary heap invariant"
  if scope == .readable && (table.natAbsNode?.isSome || table.conversions?.isSome) then
    throwError "the selected conversions do not supply the storage invariant of a getter"
  let (mapE, unmappedE) ← match table.natAbsNode? with
    | none =>
        let closed := #[table.staticsE, table.cellsE]
        let rule := match scope with
          | .readable => ``Closing.Input.CalleeEntryReady.readableFunctions
          | .ordinary => ``Closing.Input.CalleeEntryReady.routeFunctions
          | .headers => ``Closing.Input.CalleeEntryReady.headerFunctions
        pure (mkAppN (mkConst rule)
            (module ++ slices ++ #[givesE, onE, omittedE, tablesE, notExternE] ++ closed),
          mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatInt_unmapped)
            (selected ++ closed))
    | some node => do
        let rule := if scope == .headers then ``Closing.Input.CalleeEntryReady.headerFunctions_natAbs
          else ``Closing.Input.CalleeEntryReady.routeFunctions_natAbs
        let mapE := mkAppN (mkConst rule)
          (module ++ slices ++ #[givesE, omittedE, tablesE.beta #[RunCheck.trueRefl], notExternE,
            runtime.refCount] ++ node.claimArgs)
        if separate then
          let functionsE := mkAppN (mkConst ``Closing.Input.natAbsIntFunctions)
            (selected.push (mkConst ``Contract.NatAbs.lp64Identifiers))
          let remove := if scope == .headers then ``HeaderFunctions.withoutTables
            else ``RouteFunctions.withoutTables
          pure (← mkAppM remove #[mapE, table.staticsE, table.cellsE],
            mkApp3 (mkConst ``Closing.withoutTables_unmapped) functionsE table.staticsE
              table.cellsE)
        else pure (mapE, mapE)
  -- The calls of the `ofBitVec` conversions.
  let (mapE, unmappedE) ← match table.conversions? with
    | none => pure (mapE, unmappedE)
    | some (selectedE, slicesE) => do
        let .app _ functionsE ← inferType mapE | throwError "expected a map of the route"
        let closed := #[table.staticsE, table.cellsE]
        pure (mkAppN (mkConst ``RouteFunctions.withConversions)
            (#[needE, onE, programE, baseE, idsE, membersE, functionsE, mapE, selectedE,
              slicesE, isScalarE, runtime.refCount,
              ← runtime.registry, notExternE] ++ closed),
          mkAppN (mkConst ``Closing.withConversions_unmapped) (#[functionsE, selectedE] ++ closed))
  return (mapE, unmappedE)

/-- Assemble the map refinement and the proof that stored names are
unmapped. Both the ordinary route and checked extra tables reuse the
same links, checked slices and contracts selected for the program. -/
def mapProofAt (plan : ContractModule.Plan) (table : ContractModule.Table)
    (runtime : MapFacts) (linksE linkedE amongE needE idsE givesE onE omittedE
      tablesE notExternE : Expr) (separate : Bool) : MetaM (Expr × Expr) :=
  mapProofFor .ordinary plan table runtime linksE linkedE amongE needE idsE givesE onE omittedE
    tablesE notExternE separate

/-- Assemble the map and unmapped facts of the ordinary counted route. -/
def mapProof (plan : ContractModule.Plan) (table : ContractModule.Table)
    (runtime : Answers.Runtime) (linksE linkedE amongE needE idsE givesE onE omittedE
      tablesE notExternE : Expr) (separate : Bool) : MetaM (Expr × Expr) :=
  mapProofAt plan table (.ofRuntime runtime) linksE linkedE amongE needE idsE givesE onE
    omittedE tablesE notExternE separate

/-- The certificates of the module of `context` with the input `inputE` of its first definition under
the namespace `ns`, by the recording `recording`, at the switches `need`, with the calls of the
tables of standard externs when `externs` holds (`Answers.externsE`) and with a `cases` that reads
only tags below `2 ^ 32` when `smallTags` holds: the readiness and the body certificate of every member and
`ns.refines`, at every base runtime with the contracts of the families that the module selects (`askedOf`). Its claim is
`HeaderRouteModuleCallRefines`; when `tables` holds,
`HeaderRouteTablesModuleCallRefines` at every value of its once cells of their types; for a module
that builds closures and applies none `HeaderRouteBuiltModuleCallRefines`, and for one that
applies closures `HeaderRouteClosuresModuleCallRefines`, both at every value of the once cells when
`tables` holds. It throws at the first node that the route does not take. -/
private def prepareModule (shared : Option SharedFacts)
    (members : Array Module.Member)
    (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (ns : Name) (inputE : Expr) (need : RouteConfig) (tables externs smallTags : Bool)
    (applies : Bool) (reference? : Option Expr := none) (readable : Bool := false)
    (scheduleDirect? : Option (TermElabM Unit → TermElabM Unit) := none) :
    TermElabM PendingModule := do
  let { f, evaluation, .. } := context
  let inputs := members.toList.map (·.input)
  let membersE ← mkListLit (mkConst ``Closing.Input) inputs
  let { plan, linksE, linkedE, reads, table, selection } ←
    selectTable hooks context ns recording inputE members membersE smallTags tables
      (shared.map (·.selection))
  let { inputType, programE, declarations, bodies, first, declarationsE, globalsE, namesNodupE,
        natSelectedE, arithSelectedE, .. } := plan
  let declarationOf := mkConst ``Closing.Input.declaration
  let smallTagsE := toExpr smallTags
  let linear := usesLinear bodies
  let checkedStore := usesCheckedStore bodies
  if linear && (tables || applies || (closureUse bodies).any) then
    throwError "array marking requires a module without closed terms or closures"
  if checkedStore && (linear || !externs || !need.hasArrayCall .set) then
    throwError "checked stores require the ordinary runtime tables with array stores enabled"
  let table ← if linear then do
      unless table.otherNames.isEmpty do
        throwError "the array mark rule needs a module without other direct calls"
      let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
      let targets ← Module.memberTargets members functionsE namesNodupE
      pure { table with functionsE, targets }
    else pure table
  let (askedE, amongE) ← askedOf table natSelectedE arithSelectedE linear checkedStore
  let externsE ← Answers.externsE externs
  Answers.withRuntime programE externsE askedE fun runtime => do
  let needE := needsExpr need
  let excluded := if !linear && externs && (undefinedReason? evaluation need).isSome then
    excludedFamilies evaluation need bodies else []
  let excludedE ← mkListLit (mkConst ``Name) (excluded.map toExpr)
  let use := if applies then .applies else closureUse bodies
  if readable && (linear || checkedStore || use.any || !tables) then
    throwError "the getter needs table initializers without closure calls or checked stores"
  let jobs := members.toList.zip (declarations.zip bodies)
  let individually ← Answers.later (α := Unit) do
    for (member, declaration, code) in jobs do
      addBodyReady hooks plan table reads needE excludedE externs smallTags use member declaration code
  let facts ← if shared.isNone && members.size == 1 then pure [] else do
    let moduleE ← bodyModuleE table reads first.input
    let add (n : Name) (t v : Expr) (d : String) : TermElabM Fact := pure (n, t, v, d)
    jobs.mapM fun (member, declaration, code) =>
      if use == .applies then
        withBodyEverywhere add plan table reads moduleE needE excludedE externs smallTags member
          declaration code
      else
        withBodyReady add plan table reads moduleE needE excludedE smallTags use member declaration code
          (some (reference?.getD inputE))
  return ⟨facts.toArray, individually, ← Answers.later (do
  -- The bodies of a module that applies closures in its own program.
  if use == .applies then
    addOwnBodies hooks plan table needE excludedE externs smallTags members.toList
  -- The arguments of the claim theorem.
  let claimTheorem := match use with
    | .builds =>
      if checkedStore then ``Closing.Input.routeCheckedBuiltModuleCallRefines
      else ``Closing.Input.routeBuiltModuleCallRefines
    | .applies =>
      if checkedStore then ``Closing.Input.routeCheckedClosuresModuleCallRefines
      else ``Closing.Input.routeClosuresModuleCallRefines
    | .none =>
      if linear then ``Closing.Input.linearModuleCallRefinesOver
      else if checkedStore then
        if !tables then ``Closing.Input.checkedArrayModuleCallRefinesOver
        else if CertiLean.Runtime.declsInPlace declarations then
          ``Closing.Input.routeCheckedTablesModuleCallRefinesOver
        else ``Closing.Input.routeCheckedTablesModuleCallRefinesOverFields
      else if readable then
        if CertiLean.Runtime.declsInPlace declarations then ``Closing.Input.readableTables
        else ``Closing.Input.readableTablesFields
      else if CertiLean.Runtime.declsInPlace declarations then
        if tables then ``Closing.Input.routeTablesModuleCallRefinesOver
        else ``Closing.Input.routeModuleCallRefinesOver
      else if tables then ``Closing.Input.routeTablesModuleCallRefinesOverFields
      else ``Closing.Input.routeModuleCallRefinesOverFields
  let claimType ← inferType (mkConst claimTheorem)
  let entryOf (member : Module.Member) : Expr :=
    mkApp2 (mkConst ``Closing.Input.RouteCalleeReady.toCalleeEntryReady) member.input member.ready
  let idsE := (← ContractModule.headerRuntime programE)[1]!
  let baseE := runtime.base
  let checkedE ← mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) []
  let onE := mkApp (mkConst ``Source.Model.Externs.on) externsE
  let givesE := mkApp (mkConst ``Source.Model.Externs.gives) externsE
  let isScalarE := runtime.fact ``RouteRuntime.isScalar
  let mut arguments := #[inputE, membersE, baseE, isScalarE]
  if use == .applies then
    arguments := arguments.push (runtime.fact ``RouteRuntime.silent)
  arguments := arguments ++ #[idsE, needE]
  if use.any then arguments := arguments.push RunCheck.trueRefl
  -- The calls of the tables of standard externs.
  let inputsE := mkApp3 (mkConst ``List.cons [0]) inputType inputE membersE
  -- Ordinary table checks omit the ownership family when `ownedTables`
  -- restores it. Body validation always uses the actual exclusion list.
  let omittedE ← if checkedStore then mkListLit (mkConst ``Name) ((ownedNames ++ excluded).map toExpr)
    else pure excludedE
  let readyArguments := #[needE, programE, baseE, inputsE, omittedE]
  let unitArguments := #[needE, baseE, inputE, membersE, omittedE]
  let tableProof ← if linear then do
      let name := ns ++ `table_functions
      addTableFunctions hooks context name inputE programE
      let defined ← Verdict.definitionChecks (.runtime .arrayMarks) evaluation inputE programE namesNodupE
      pure (.inl (mkConst name, defined) : Sum (Expr × Expr) Expr)
    else if externs then do
      let name := ns ++ `externs_ready
      let gives ← Answers.current
      let readyType := mkAppN (mkConst ``ExternsReady) (#[gives] ++ readyArguments)
      -- The reader and all initializers see the same program. Reuse its table functions and its
      -- checked definitions, and ask for the refinements again when the switches differ.
      let functions := ((shared.map (·.functions)).filter (← getEnv).contains).getD (ns ++ `table_functions)
      let env ← getEnv
      unless env.contains functions do addTableFunctions hooks context functions inputE programE
      let checked? : Option Expr ← do
        let some known := (shared.map (·.externs)).filter env.contains | pure none
        -- The definitions of the program do not depend on the base runtime, and the other module may ask for more.
        let (type, proof) ← Answers.atLeast known
        let_expr ExternsReady _ switches program _ _ omitNames := type | pure none
        let known := mkAppN (mkConst ``ExternsReady.defined) (type.getAppArgs.push proof)
        pure <| some <| if switches == needE && omitNames == omittedE then known else
          restrictTables evaluation program switches omitNames known (mkConst functions) needE omittedE
      let defined ← match checked? with
        | some proof => pure proof
        | none => tablesDefined evaluation needE inputE programE namesNodupE omittedE (mkConst functions)
      let proof := mkAppN (mkConst ``ExternsReady.mk) (#[gives] ++ readyArguments ++
        #[mkApp (runtime.fact ``RouteRuntime.tables) RunCheck.trueRefl,
          mkApp (runtime.fact ``RouteRuntime.arrays) RunCheck.trueRefl, defined,
          mkApp2 (mkConst ``declaresTable_eq_false) inputsE falseE])
      discard <| hooks.addTheorem name readyType proof
        s!"The program of `{f}` defines the C functions of the tables of standard externs as their \
          contracts describe them. The module proof treats any omitted family separately \
          (`ExternsReady`)."
      let ready ← Answers.constE name
      pure (.inr (.lam `on (← mkEq onE (mkConst ``Bool.true))
        (mkAppN (mkConst ``ExternsReady.unit) (#[gives] ++ unitArguments ++ #[ready])) .default))
    else pure (.inr (mkAppN (mkConst ``ExternsUnit.none) unitArguments))
  let tableStart := arguments.size
  match tableProof with
  | .inl (functions, defined) =>
    arguments := #[inputE, membersE, baseE, idsE, needE, givesE, smallTagsE,
      toExpr (!CertiLean.Runtime.declsInPlace declarations), RunCheck.trueRefl, falseE,
      toExpr (tableFunctions evaluation), functions, RunCheck.trueRefl, defined,
      ← runtime.contracts (mkConst ``Contract.ArrayLinear.entries)]
  | .inr tablesE =>
    if checkedStore && (tables || use.any) then
      -- Recover the ownership family on the same runtime as the table proof.
      -- The body sees only `excluded`, so a store still needs the exact call.
      let store := mkAppN (mkConst ``StoreTables.checked)
        #[givesE, needE, baseE, inputE, membersE, excludedE,
          tablesE.beta #[mkBVar 0], RunCheck.trueRefl,
          ← runtime.contracts (mkConst ``OwnedCall.entries)]
      let stored := Expr.lam `on (← mkEq onE (mkConst ``Bool.true)) store .default
      arguments := arguments ++ #[externsE, smallTagsE, excludedE, stored]
    else if checkedStore then
      arguments := arguments ++ #[givesE, smallTagsE,
        toExpr (!CertiLean.Runtime.declsInPlace declarations), excludedE,
        tablesE.beta #[RunCheck.trueRefl], RunCheck.trueRefl,
        ← runtime.contracts (mkConst ``OwnedCall.entries)]
    else
      arguments := arguments ++ #[externsE, smallTagsE, excludedE, tablesE]
  -- Entry readiness already excludes every primitive for each member.
  let ordinary ← Module.memPredicate (← ContractModule.binderAt claimType arguments)
  let notExternE ← Module.forallMem inputType ordinary (members.toList.map fun m =>
    (m.input, mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.notExtern) m.input (entryOf m)))
  let nodupE := mkApp2 (mkConst ``Closing.Input.distinctMembers) membersE RunCheck.trueRefl
  arguments := arguments ++ #[notExternE, nodupE]
  let recorded ← Module.memPredicate (← ContractModule.binderAt claimType arguments)
  arguments := arguments.push (← Module.forallMem inputType recorded
    (inputs.map fun input => (input, mkApp (mkConst ``Closing.Input.declaration_mem) input)))
  arguments := arguments.push RunCheck.trueRefl
  -- The check of the setters and the deletions. The claims over worlds take it from this one, so the
  -- kernel evaluates it once, as a theorem of its own.
  let inPlaceE ← if use == .applies then do
      let name := ns ++ `in_place
      discard <| hooks.addTheorem name (← ContractModule.binderAt claimType arguments)
        RunCheck.trueRefl
        s!"The setters and the deletions of the module of `{f}` act on counted objects \
          (`Runtime.declsInPlace`)."
      pure (mkConst name)
    else pure RunCheck.trueRefl
  arguments := arguments.push inPlaceE
  -- The body certificates and the closure code checks must use this same map.
  -- Even with empty tables, the closure claims take the proof of disjointness.
  match tableProof with
  | .inl _ =>
    -- The kernel checks the member names against the index, once per member.
    let separate := mkApp3 (mkConst ``separateLinearMap_of_members) membersE notExternE
      (mkApp2 (mkConst ``declaresTable_eq_false) membersE falseE)
    arguments := arguments ++ #[table.functionsE, separate]
  | .inr tablesE =>
    let (mapE, unmappedE) ← mapProofFor (if readable then .readable else .ordinary)
      plan table (.ofRuntime runtime)
      linksE linkedE amongE needE idsE givesE onE omittedE tablesE notExternE (tables || use.any)
    arguments := arguments ++ #[table.functionsE, mapE]
    if tables || use.any then
      arguments := arguments ++ #[table.staticsE, table.cellsE, unmappedE]
      arguments := arguments.push (mkApp4 (mkConst ``Closing.Input.separateTables)
        membersE table.staticsE table.cellsE RunCheck.trueRefl)
  let tableEnd := arguments.size
  if use.any then arguments := arguments.push globalsE
  -- The members that the module partially applies and that `lean_apply_n` may call.
  let mut built : List Name := []
  if use == .applies then
    let premiseOf (built : List Name) : MetaM (Array Expr × Expr) := do
      let chosen := arguments ++
        #[← mkListLit (mkConst ``Name) (built.map toExpr), mkConst ``Interface.empty]
      return (chosen, ← ContractModule.binderAt claimType chosen)
    let contextE := (← premiseOf []).2.bindingBody!.bindingDomain!.getAppArgs[1]!
    built ← (partiallyApplied bodies).filterM fun name => do
      let some { input, .. } := members.find? (·.name == name) | return false
      Body.kernelTrue (mkApp3 (mkConst ``Closing.builtCheck) contextE (mkApp declarationOf input)
        (mkApp (mkConst ``Closing.Input.identifier) input))
    let (chosen, premise) ← premiseOf built
    arguments := chosen.push (← builtCode premise built members.toList (table.targets programE))
  arguments := arguments.push checkedE
  let calleesFor (type : Expr) (bound? : Option Expr) : TermElabM Expr := do
    let calleesType ← ContractModule.binderAt type arguments
    withWorlds use fun worlds => do
      let params := bound?.toArray ++ worlds
      let p ← Module.memPredicate (← Meta.instantiateForall calleesType params)
      let pMember ← withLocalDeclD `member inputType fun member =>
        mkLambdaFVars #[member] (mkApp p (mkApp declarationOf member)).headBeta
      let proofs ← members.toList.mapIdxM fun position member => do
        let proof ← if bound?.isSome then
            tablesCalleeAt plan table position member
              (← ownBody plan table needE excludedE externs smallTags member runtime worlds bound?)
          else if tables || use.any then tablesCallee plan table position member worlds
          else
            Module.existsCallee (mkApp pMember member.input).headBeta (Module.lookupOf member)
              (mkAppN (← Answers.constE member.bodyReady) worlds)
        return (member.input, proof)
      let mapped ← mkAppOptM ``List.forall_mem_map
        #[none, none, some declarationOf, some membersE, some p]
      mkLambdaFVars params
        (← mkAppM ``Iff.mpr #[mapped, ← Module.forallMem inputType pMember proofs])
  let callees ← calleesFor claimType none
  let declarationE := mkApp declarationOf inputE
  let tail ← mkListLit (← inferType declarationE)
    (inputs.tail.map fun input => mkApp declarationOf input)
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) (← inferType declarationE) declarationE tail
  let value := mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) inputE (entryOf first)
  let memberArguments := #[declarationE, mem, mkApp (mkConst ``Closing.Input.code) inputE, value,
    mkApp (mkConst ``Closing.Input.function) inputE, Module.lookupOf first]
  arguments := arguments.push callees
  let refines := ns ++ `refines
  let claimArguments := #[declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration),
    mkConst (ns ++ `code)]
  let summary := s!"The Clight function `{ns ++ `function}` refines the impure LCNF body \
    `{ns ++ `code}` of `{f}` with the calls of its module closed, under the counts and the tie of the counted \
    route, at every base runtime with {← contractsText askedE externs} (`EndToEnd.RouteRuntime`)\
    {if smallTags then smallTagsText else ""}{if externs then answersText else ""}"
  let switches := #[externsE, smallTagsE, askedE]
  -- The definition of each claim has the quantifier over the base runtimes.
  let overRuntimes (proof : Expr) : MetaM Expr := mkLambdaFVars #[runtime.base, runtime.proof] proof
  -- For every map `values` of the closed terms to source values and every proof `typed` of their
  -- types.
  let atValues (body : Expr → Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
    withLocalDeclD `value (← ContractModule.binderAt claimType arguments) fun values => do
    let typedType ← ContractModule.binderAt claimType (arguments.push values)
    withLocalDeclD `typed typedType fun typed => do
      let (type, proof) ← body values typed
      return (← mkForallFVars #[values, typed] type, ← mkLambdaFVars #[values, typed] proof)
  -- The additional proof is a closed term over values, the base runtime and code pointers.
  -- Keep it outside the ordinary claim so that a failed word replay loses no certificates.
  let word? ← if shared.any (·.word) then do
      let globals := if use.any then globalsE else
        mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
      let fields := !use.any && !CertiLean.Runtime.declsInPlace declarations
      let (_, proof) ← atValues fun values typed => do
        let proof ← TargetWord.moduleProof inputE membersE baseE isScalarE idsE needE
          (arguments.extract tableStart tableEnd) fields use.any (use == .applies)
          globals checkedE callees values typed memberArguments
        return (← inferType proof, ← overRuntimes proof)
      pure (some proof)
    else pure none
  let (closures, fact) ← if use.any then do
    let applies := use == .applies
    -- The claim and its proof, at a map of values and a proof of their types.
    let claim := if applies then ``HeaderRouteClosuresModuleCallRefines
      else ``HeaderRouteBuiltModuleCallRefines
    let atHeader (claim rule : Name) (arguments : Array Expr) : MetaM (Expr × Expr) := do
      let claimOf (values typed : Expr) : MetaM (Expr × Expr) := do
        let proof := mkAppN (mkConst rule) (arguments ++ #[values, typed] ++ memberArguments)
        -- The context of the program and the functions `built`, as the theorem states them.
        let conclusion := (← inferType proof).getAppArgs
        return (mkAppN (mkConst claim) (#[needE, programE, conclusion[3]!, membersE, table.staticsE,
          table.cellsE, values, globalsE] ++ (if applies then #[conclusion[10]!] else #[]) ++
            claimArguments ++ switches), proof)
      if tables then atValues fun values typed => do
          let (type, proof) ← claimOf values typed
          return (type, ← overRuntimes proof)
      else do
        -- No closed term: the value map is not read.
        let values := Expr.lam `name (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value.erased)
          .default
        let typed ← Module.memPredicate
          (← ContractModule.binderAt claimType (arguments.push values))
        let (type, proof) ← claimOf values (← Module.forallMem typed.bindingDomain! typed [])
        pure (type, ← overRuntimes proof)
    let (type, proof) ← atHeader claim claimTheorem arguments
    -- Schedule only the main module. The separate audit restores the original
    -- certificate if specialization fails or the shared limit is reached.
    if applies then
      if let some schedule := scheduleDirect? then
        schedule (← Answers.later do
          let rule := if checkedStore then ``Closing.Input.routeCheckedDirectModuleCallRefines
            else ``Closing.Input.routeDirectModuleCallRefines
          let ready ← withLocalDeclD `bound (mkConst ``Nat) fun bound => do
            calleesFor (← inferType (mkConst rule)) (some bound)
          let (type, proof) ← atHeader ``HeaderRouteDirectModuleCallRefines rule
            (arguments.pop.push ready)
          discard <| hooks.addTheorem (ns ++ `refines_direct_built) type proof
            s!"{summary}. The checked bodies run with direct closure applications at every \
              nesting depth and return bound. The code map gives a pointer for every name. \
              Calls of closures outside {built} require `RouteForeignDirect` at each depth \
              (`EndToEnd.HeaderRouteDirectModuleCallRefines`).")
    let stated := type.getForallBody.getAppArgs
    let closures := #[stated[2]!, globalsE] ++ (if applies then #[stated[8]!] else #[])
    let foreignText := if built.isEmpty then "every closure" else
      s!"every closure of a function other than {built} (these are partially applied here, and the \
        calls of their closures are runs of their bodies)"
    let others := (partiallyApplied bodies).filter fun name => !declarations.any (·.name == name)
    let othersText := if others.isEmpty then "" else
      s!". No body here runs a closure of {others}: the claim says nothing about these functions"
    let closuresText := if applies then s!"where a body applies closures: {codesText} and every \
        nesting depth of the applications. The C code runs in the base runtime with the calls of \
        `lean_apply_n` added, which run the function of a closure (`EndToEnd.nestedRouteBase`). \
        The premise `RouteForeignClosuresAt`, one for each \
        depth, says of {foreignText} that a call of it is a run of a function of the same C file \
        that keeps the counts and the tie. For the closures of functions with such a claim it is \
        the theorem `World.closuresRun`. An application in the source model passes exactly the arguments that \
        the closure misses (`MatchedApplyClosure`): the claim says nothing about a run with fewer \
        or more"
      else s!"where a body builds closures and none applies one: {codesText}{othersText}"
    pure (closures, (refines, type, proof, s!"{summary}, {closuresText} \
      (`EndToEnd.{claim.getString!}`)."))
  else if tables then do
    let header := if readable then ``HeaderReadableTables else ``HeaderRouteTablesModuleCallRefines
    let (type, proof) ← atValues fun values typed =>
      return (mkAppN (mkConst header)
          (#[needE, programE, membersE, table.staticsE, table.cellsE, values] ++ claimArguments ++
            switches),
        ← overRuntimes (mkAppN (mkConst claimTheorem) (arguments ++ #[values, typed] ++ memberArguments)))
    pure (#[], (refines, type, proof,
      s!"{summary}, over the values `value` of its closed terms, from the callers whose memory has \
        the ground statics placed and the once cells filled with these values \
        (`EndToEnd.{header.getString!}`)."))
  else
    let claim := if linear then ``HeaderLinearModuleCallRefines else ``HeaderRouteModuleCallRefines
    let type := mkAppN (mkConst claim) (#[needE, programE] ++ claimArguments ++ switches)
    let header := if linear then ", with writable carriers agreeing up to the mark on counted arrays. " ++
      "A mark requires a single-threaded array of count one" else ""
    pure (#[], (refines, type, ← overRuntimes (mkAppN (mkConst claimTheorem) (arguments ++ memberArguments)),
      s!"{summary}{header} (`EndToEnd.{claim.getString!}`)."))
  return ({ ns, selection, first, inputs, membersE, staticsE := table.staticsE, cellsE := table.cellsE,
            claim := claimArguments, baseE, idsE, externsE, askedE, smallTagsE, memE := mem,
            isCodeE := value, use, closures, word? }, fact))⟩

/-- Check a module and optionally schedule its direct closure claim. -/
private def certifyWithDirect (schedule? : Option (TermElabM Unit → TermElabM Unit))
    (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (ns : Name) (inputE : Expr) (need : RouteConfig) (tables externs smallTags : Bool)
    (applies : Bool := false) : TermElabM ModuleClaim := do
  let (members, entries) ← prepareEntries hooks context ns inputE
  addTogether hooks (ns ++ `entries_ready) entries
  let pending ← prepareModule none members hooks context recording ns inputE need tables externs
    smallTags applies (scheduleDirect? := schedule?)
  checkBodies hooks (ns ++ `bodies_ready) #[pending]
  let (claim, n, t, proof, doc) ← pending.finish
  discard <| hooks.addTheorem n t proof doc
  return claim

/-- Check a module on its own, including its table definitions. Initializers
can then reuse the checked definitions from this module. With `applies` the module is checked as one
that applies closures, also when it has no application. -/
def certifyModule (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (ns : Name) (inputE : Expr) (need : RouteConfig) (tables externs smallTags : Bool)
    (applies : Bool := false) : TermElabM ModuleClaim := do
  certifyWithDirect none hooks context recording ns inputE need tables externs smallTags applies

/-- The number of nodes of `code`, in join bodies and arms too, which bounds the walk of
`delFreeCheck`. -/
partial def nodeCount : Code .impure → Nat
  | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next | .uset _ _ _ next
  | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next => nodeCount next + 1
  | .jp declaration next => nodeCount declaration.value + nodeCount next + 1
  | .cases cases => cases.alts.foldl (init := 1) fun count alternative =>
      count + nodeCount alternative.getCode
  | _ => 1

/-- The aliases `ns.program`, `ns.function`, `ns.declaration` and `ns.code` of the input `inputE`
of the definition `name`. -/
def addAliases (hooks : Module.Hooks) (ns name : Name) (inputE : Expr) : TermElabM Unit := do
  for (suffix, field) in [(`program, ``Closing.Input.program), (`function, ``Closing.Input.function),
      (`declaration, ``Closing.Input.declaration), (`code, ``Closing.Input.code)] do
    let value := mkApp (mkConst field) inputE
    hooks.addDefinition (ns ++ suffix) (← inferType value) value s!"The {suffix} of `{name}`."

/-- The proof that the entries of `allE`, a list over `type`, at `positions` are a part of it. -/
def subsetE (type allE : Expr) (positions : List Nat) : Expr :=
  mkApp3 (mkConst ``List.filterMap_getElem?_subset [0]) type allE (toExpr positions)

/-- The tagged word of an evaluation `out` of the body of an initializer (`initializerRun?`), or
`none` when it returns a pointer. It throws when the kernel finds no value. -/
def wordOf? (out : Expr) : MetaM (Option Nat) := do
  let some' ← Body.kernelWhnf out
  unless some'.isAppOfArity ``Option.some 2 do throwError "the evaluation has no value"
  let value ← Body.kernelWhnf (← mkAppM ``Prod.snd #[some'.appArg!])
  match value.getAppFnArgs with
  | (``CertiLean.Runtime.Value.heap, _) => return none
  | (``CertiLean.Runtime.Value.tagged, #[word]) =>
      let some word := (← Body.kernelWhnf word).rawNatLit? | throwError "no numeral {word}"
      return some word
  | _ => throwError "the evaluation returns an unboxed scalar"

/-- The proof that the initializers `cells` have their source runs one after another
(`∀ base, CellsSource base staticsE [] [] units`), by one evaluation of the body of each
(`CellSource.of_initializerRun`) from every source state, where the tagged words that the earlier ones
return are known. `claims` are their certificates, `entries` their cells, `units` their entries in the
table of the initializers and `withins` the proofs that their modules read parts of the tables. It
throws when a body has no evaluation, or when a module has a `cases` with a default arm: the evaluation
is in the model that reads every tag. -/
def sourcesProof (cells : Array CellModule) (claims : Array ModuleClaim) (entries units : List Expr)
    (staticsE : Expr) (withins : Array Expr) : MetaM Expr := do
  let unitType := mkConst ``CellUnit
  let wordType := mkConst ``Nat
  let optional (word? : Option Nat) : Expr := toExpr word?
  withLocalDeclD `base wordType fun baseE => do
    -- The words that the initializers return, and those known to each of them.
    let mut words : List (Name × Nat) := []
    let mut sources : Array (Option Nat × List (Name × Nat) × Expr) := #[]
    for ((cell, claim), entry) in (cells.zip claims).zip entries.toArray do
      unless claim.smallTagsE.isConstOf ``Bool.false do
        throwError "a `cases` with a default arm in the module of {cell.read.name}"
      let known := words
      let arguments := #[claim.claim[0]!, claim.staticsE, claim.cellsE, mkRawNatLit cell.members.length,
        claim.claim[3]!]
      let stateType := mkConst ``CertiLean.Runtime.State
      let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
      let atState (body : Expr → MetaM Expr) : MetaM Expr :=
        withLocalDeclD `value valueType fun value => withLocalDeclD `state stateType fun state => do
          let known := mkApp2 (mkConst ``valuesWithWords) (toExpr known) value
          mkLambdaFVars #[value, state]
            (← body (mkAppN (mkConst ``initializerRun?) (arguments ++ #[known, state])))
      let word? ← withLocalDeclD `value valueType fun value =>
        withLocalDeclD `state stateType fun state => do
          let known := mkApp2 (mkConst ``valuesWithWords) (toExpr known) value
          wordOf? (mkAppN (mkConst ``initializerRun?) (arguments ++ #[known, state]))
      let checked ← atState fun _ => return RunCheck.trueRefl
      sources := sources.push (word?, known,
        mkAppN (mkConst ``CellSource.of_initializerRun) #[claim.claim[0]!, baseE, claim.staticsE,
          claim.cellsE, toExpr known, entry, claim.claim[3]!, optional word?,
          mkRawNatLit cell.members.length, RunCheck.trueRefl, checked])
      if let some word := word? then words := (cell.read.name, word) :: words
    let mut proof := mkConst ``True.intro
    for i in (List.range cells.size).reverse do
      let (word?, known, source) := sources[i]!
      proof := mkAppN (mkConst ``CellsSource.cons) #[baseE, staticsE,
        ← mkListLit Once.cellType (entries.take i), toExpr known, units[i]!,
        ← mkListLit unitType (units.drop (i + 1)), optional word?, falseE, withins[i]!, source,
        proof]
    mkLambdaFVars #[baseE] proof

/-- The theorem that gives the claim at the built memories (`EndToEnd.BuiltRuns`) from the claim of
a module, for each predicate of the route. -/
def builtRule? : Name → Option Name
  | ``HeaderRouteModuleCallRefines => some ``RouteModuleCallRefinesOver.builtRuns
  | ``HeaderRouteTablesModuleCallRefines => some ``RouteTablesModuleCallRefinesOver.builtRuns
  | ``HeaderRouteBuiltModuleCallRefines => some ``RouteBuiltModuleCallRefines.builtRuns
  | ``HeaderRouteClosuresModuleCallRefines => some ``RouteClosuresModuleCallRefines.builtRuns
  | _ => none

/-- Adds `f.certified.refines_built`: the claim `refines` of a module from every memory in which
each object of the heap is held at its block (`EndToEnd.BuiltRuns`), under the premises of
`refines`. With `tables` the claim is at every value of the once cells of their types. -/
def addBuilt (hooks : Module.Hooks) (refines : Name) (tables : Bool) : TermElabM Unit := do
  let refinesE ← Answers.constE refines
  Answers.withOwnRuntime (← inferType refinesE) fun _ => do
  let (type, proof) ← forallBoundedTelescope (← inferType refinesE)
    (some (if tables then 2 else 0)) fun binders claim => do
      let some rule := claim.getAppFn.constName?.bind builtRule?
        | throwError "no claim at the built memories for{indentExpr claim}"
      let proof ← mkAppM rule #[← Answers.atRuntime (mkAppN refinesE binders)]
      return (← mkForallFVars binders (← instantiateMVars (← inferType proof)),
        ← mkLambdaFVars binders proof)
  let cellsText := if tables then ", where the statics are placed and the once cells are filled \
    with the values `value`" else ""
  discard <| hooks.addTheorem (refines.appendAfter "_built") type proof
    s!"The claim `{refines}` holds from every memory in which each object of the heap is held at \
      its block{cellsText}, and the call returns in such a memory (`EndToEnd.BuiltRuns`). The \
      objects meet the layout and count conditions of `ObjectHeld`. `HeapHeld` says which \
      parts of an object are asked and which layouts are left out."

/-- A closure in a ground object requires the actual code pointers even when
the initializer only reads it. Direct constants require the ordered publication protocol. -/
private def staticCodes (evaluation : Evaluation) (recording : Recording)
    (reads : Reads) (cells : Array CellModule) : Bool :=
  (cells.any (fun c => !c.reads.statics.isEmpty) ||
    !reads.statics.isEmpty) &&
    (StaticInitial.plan evaluation recording (groundOf reads cells)).toOption.any
      (fun plan => !plan.functions.isEmpty)

/-- Try the source run `run` of the initializers of a function on an account of its own (`withOwnAccount`), under the
limit of the step around it, counted from the start of `run`. So what the claim leaves of a shared limit does not
decide whether its initializers are shown to terminate, and no limit gets larger. `dropped` gets the error. -/
def onSourceAccount {α : Type} (run : TermElabM α) (dropped : Exception → TermElabM Unit) : TermElabM (Option α) := do
  return (← withOwnAccount 0 (ContractCells.boundedOr run dropped (whole := true))).1

/-- `work`, with the error `instead` in the place of the one of the kernel when it rejects a proof for another reason
than a limit: that one names two terms that differ, with all tables of the module. The trace has them, and
the report their start (`stepFails`). -/
private def inShort {α : Type} (instead : String) (work : TermElabM α) : TermElabM α :=
  tryCatchRuntimeEx work fun error => do
    if (← isKernelLimit error) || !(← error.toMessageData.toString).startsWith "(kernel)" then throw error
    stepFails (.mkSimple "proofs about the initializers") error
    throwError instead

/-- `run`, which adds a claim with a source run of the initializers, on the account of `onSourceAccount`.
It throws the reason when it adds none. -/
private def withSourceRun (run : TermElabM Unit) : TermElabM Unit := do
  let failure ← IO.mkRef (none : Option Exception)
  let short := inShort "the kernel does not evaluate the run of the initializers in the source to its end" run
  discard <| onSourceAccount short fun error => failure.set (some error)
  if let some error ← failure.get then throw error

/-- The proofs available after the initializer stores. Each step reports its
own failure and retains the claims established by the other steps. -/
private structure FilledClaims where
  /-- Add the claim with a source run of the initializers. It throws the reason when there is none. -/
  evaluated : TermElabM Unit
  /-- Add the claim for every terminating run of the initializers. The calls of initializers that build
  closures depend on the run, and then it adds nothing. -/
  assumed : TermElabM Unit := pure ()
  /-- A separate replay with an explicit 64-bit platform hypothesis. -/
  platform : TermElabM Unit := pure ()
  /-- Direct proof using the word operations of the target header. -/
  word : TermElabM Unit := pure ()

/-- The steps in the scope of this call, which they need when they run later. -/
private def FilledClaims.inScope (claims : FilledClaims) : MetaM FilledClaims :=
  return { evaluated := ← Answers.later claims.evaluated, assumed := ← Answers.later claims.assumed
           platform := ← Answers.later claims.platform, word := ← Answers.later claims.word }

/-- A reader after startup can be a counted module, or a consumer of
the same initialized heap. The latter builds `AfterCells.WithTables`
from the verified initializer prefix, its storage flags and its header. -/
inductive Consumption where
  | counted (claim : ModuleClaim)
  | checked (step : Expr → Expr → Expr → MetaM Expr)
  /-- Consume a checked final publication from a replay in dependency order. -/
  | publication (step : Expr → Expr → Expr → MetaM Expr)

/-- The declarations shared by a reader and all of its initializers.
No proof of the reader's body is needed to check the stores. -/
structure StartupFile where
  ns : Name
  selection : ContractModule.ProgramSelection
  first : Module.Member
  inputs : List Expr
  membersE : Expr
  staticsE : Expr
  cellsE : Expr
  idsE : Expr
  askedE : Expr
  consume : Consumption
  /-- A checked reader may keep the initializer closures at their installed code pointers. -/
  atCodes? : Option (Expr → Expr → MetaM Expr) := none
  /-- Extend the initializer invariant by any facts needed by the reader. -/
  adjust : RouteConfig → RouteConfig := id
  /-- The reader can check an extra invariant on the final source heap in one replay. -/
  replayOrdered : Name := ``OrderedRuns.replay

/-- Use the ordinary module's chosen contracts and its own table expressions. -/
def ModuleClaim.startup (m : ModuleClaim) : StartupFile where
  ns := m.ns
  selection := m.selection
  first := m.first
  inputs := m.inputs
  membersE := m.membersE
  staticsE := m.staticsE
  cellsE := m.cellsE
  idsE := m.idsE
  askedE := m.askedE
  consume := .counted m

/-- Name the transport theorem for the order in which the program
initializes its direct assignments, once cells and statics. -/
private def StartupFile.consumeAt (file : StartupFile) (prefixProof need : Expr)
    (decimal mixed planned once : Bool) : MetaM Expr := do
  let .checked step := file.consume | return prefixProof
  let rule := if decimal then ``DecimalStarts.mapWarm
    else if mixed then ``OrderedRuns.mapWarm
    else match planned, once with
      | true, true => ``StaticFilledRuns.mapWarm
      | true, false => ``StaticConstantRuns.mapWarm
      | false, true => ``FilledCellRuns.mapWarm
      | false, false => ``FilledConstantRuns.mapWarm
  mkAppM rule #[← step prefixProof need file.idsE, prefixProof]

/-- Check initializer entries and body witnesses together before any
reader consumes those declarations. Numeric literals use the existing
specialized execution rules. -/
private def checkInitializers (hooks : Module.Hooks) (context : Module.Context)
    (recording : Recording) (ns : Name) (cells : Array CellModule)
    (externs : Bool) (need : RouteConfig) (main : StartupFile) (readable : Bool) :
    TermElabM (Array ModuleClaim × NameMap (Name × Module.Member) × Bool × Bool) := do
  let { evaluation, .. } := context
  let reuse := main.ns == ns
  -- Entry checks must exist before the body checks refer to them.
  let mut prepared := #[]
  let mut entriesToCheck := #[]
  let mut literals : NameMap (Name × Module.Member) := {}
  let mut decimal := false
  let mut words := false
  for cell in cells do
    let c := cell.read.name
    let scope := certificateChild (ns ++ `initAt) c ++ `certified
    let some index := cell.members.head? | throwError "no definition of {c}"
    let cellContext := { context with f := c, members := cell.members }
    let cellInputE ← addInput hooks context scope c index
    addAliases hooks scope c cellInputE
    let (members, checks) ← prepareEntries hooks cellContext scope cellInputE (some main.first)
    entriesToCheck := entriesToCheck.push (scope ++ `entries_ready, checks)
    let wide := Numbers.word (declarationsOf evaluation cell.members)
    if !cell.read.direct && (wide || decimalCell evaluation cell.members) then
      let some member := members[0]? | throwError "no entry for {c}"
      literals := literals.insert c (scope, member)
      words := words || wide
      decimal := decimal || !wide
      continue
    prepared := prepared.push (cellContext, scope, cellInputE, members)
  -- Shared checks belong to the reader, like its other initializer proofs.
  addInitializerFacts hooks (ns ++ `init.entries) entriesToCheck
  let first := (prepared[0]?.map (·.2.1)).getD main.ns
  let word := !readable && !words &&
    (initializerCall? evaluation cells CellReplay.SizeWord.supports).isSome
  let pending ← prepared.mapM fun (cellContext, scope, cellInputE, members) => do
    let shared := {
      externs := (if !reuse || scope == first then main.ns else first) ++ `externs_ready
      functions := main.ns ++ `table_functions, selection := main.selection, word }
    let module ← prepareModule (some shared) members hooks cellContext recording
      scope cellInputE need true externs (takesDefaults (declarationsOf evaluation cellContext.members))
      (applies := false) (reference? := some main.first.input) (readable := readable)
    return module
  let bodies := prepared.zipWith (fun row m => (row.2.1 ++ `bodies_ready, m.bodies)) pending
  attemptOr (limits := false) (addInitializerFacts hooks (ns ++ `init.bodies) bodies) fun error => do
    stepFails (ns ++ `init.bodies) error
    pending.forM (·.individually)
  -- Each initializer has its own externs proof. Check its final refinement
  -- jointly with the other refinements over the very same program.
  let (claims, refinements) := (← pending.mapM (·.finish)).unzip
  addTogether hooks (ns ++ `init.refinements) refinements
  return (claims, literals, decimal, words)

/-- The data of the counted reader needed for the closure-builder case. -/
private structure ReaderRun where
  claim : ModuleClaim
  reader : Expr
  own : Array Expr
  same : Expr
  proof : Expr
  storage : Array Expr
  last : Array Expr

/-- Establish the reader at the prefix's final tie. A separate checked
file will use that tie when the complete set of slots is available. -/
private def readerAt (main : StartupFile) (ns : Name) (evaluation : Evaluation)
    (members : List Nat) (need : RouteConfig) (needE base scalarsE : Expr) :
    MetaM (Expr × Expr × Option ReaderRun) := do
  let reuse := main.ns == ns
  let trueE := RunCheck.trueRefl
  match main.consume with
  | .checked _ | .publication _ => do
    let program := mkConst (ns ++ `program)
    let held := mkApp5 (mkConst ``AfterCells.tied) needE program main.idsE (mkConst ``noCode) main.cellsE
    let proof := mkApp5 (mkConst ``AfterCells.tied_fromTie)
      program main.idsE main.cellsE needE (mkConst ``noCode)
    pure (held, proof, none)
  | .counted main => do
    let last := main.claim ++ #[main.externsE, main.smallTagsE, scalarsE]
    let own := #[base, mkConst (ns ++ `program)] ++ main.closures.extract 0 1 ++
      #[main.idsE, main.membersE, main.staticsE, main.cellsE] ++ main.closures.extract 1 3 ++ last
    let (after, fromTie) := match main.use with
      | .none => (``AfterCells.tables, ``RouteTablesModuleCallRefinesOver.fromTie)
      | .builds => (``AfterCells.built, ``RouteBuiltModuleCallRefines.fromTie)
      | .applies => (``AfterCells.closures, ``RouteClosuresModuleCallRefines.fromTie)
    let reader := if reuse then
        needsExpr (needsOf evaluation (bodiesOf (declarationsOf evaluation members)))
      else needE
    let afterE := mkAppN (mkConst after) (if main.use == .applies then #[reader] ++ own else own)
    let same ← mkEqRefl scalarsE
    let mainE ← Answers.valuesAt (main.ns ++ `refines)
    let run := mkAppN (mkConst fromTie) (#[reader] ++ own ++ #[same, trueE, mainE])
    let storage := #[toExpr need.stringWrites, toExpr need.floats, toExpr need.byteWrites, same, trueE]
    let runsE := if reuse && main.use == .none then
        -- The larger tie still proves caller readiness if the reader has no closure operations.
        mkAppN (mkConst ``RouteTablesModuleCallRefinesOver.atFilled)
          (#[reader] ++ own ++ #[mainE] ++ storage)
      else if reuse then
        mkAppN (mkConst ``AfterCells.FromTie.atFilled)
          (#[afterE, reader, mkConst (ns ++ `program), main.idsE, main.cellsE, run, scalarsE] ++ storage)
      else run
    pure (afterE, runsE, some ⟨main, reader, own, same, mainE, storage, last⟩)

/-- A counted reader can run directly at the installed code map. A
checked reader first keeps the exact tie and then uses the warm cells. -/
private def builderReader (file : StartupFile) (regular : Option ReaderRun)
    (program contextE needE scalarsE : Expr) (reuse : Bool) : MetaM (Expr × Expr × Expr) := do
  match regular with
  | none =>
    unless file.atCodes?.isSome do
      throwError "the initialized closures require a proof at their code pointers"
    let after := mkApp4 (mkConst ``ReaderAtCodes.tied) needE program file.idsE file.cellsE
    let ready := mkApp5 (mkConst ``ReaderAtCodes.tied_ready) program file.cellsE contextE file.idsE needE
    return (← mkEqRefl scalarsE, after, ready)
  | some ⟨caller, reader, own, same, mainE, storage, _⟩ =>
    -- Reuse the reader's proof at the actual code map. A reader that applies
    -- closures retains its foreign call premise at every nesting depth.
    let onCodes := match caller.use with
      | .none => ``RouteTablesModuleCallRefinesOver.onCodes
      | .builds => ``RouteBuiltModuleCallRefines.onCodes
      | .applies => ``RouteClosuresModuleCallRefines.onCodes
    let extra := if caller.use == .none then #[contextE] else #[]
    let readyReader := mkAppN (mkConst onCodes)
      (#[reader] ++ own ++ #[same] ++ extra ++ #[mainE])
    let atCodes := (← inferType readyReader).getAppArgs[0]!
    let checked := if reuse then
        mkAppN (mkConst ``ReaderAtCodes.Ready.atFilled)
          (#[atCodes, reader, program, contextE, caller.idsE, caller.cellsE, readyReader, scalarsE] ++ storage)
      else readyReader
    return (same, atCodes, checked)

/-- Apply the reader to the actual closure-bearing tie of a fully replayed
initializer sequence. Preserve the sequence and every call and store. -/
private def StartupFile.useCodes (file : StartupFile) (run need : Expr)
    (decimal ordered : Bool) : MetaM Expr := do
  let some step := file.atCodes? | return run
  let rule := if decimal then ``DecimalBuilderRuns.project
    else if ordered then ``OrderedBuilderRuns.project else ``BuilderRuns.project
  mkAppM rule #[← step need file.idsE, run]

/-- Prove what `ns.refines_initial_cells` needs from the reader and each initializer.
The reader may use fewer components of the invariant than its initializers.
Each initializer can read ground statics, earlier assignments and earlier cells. When a
direct assignment reads a once cell, `InitializerOrder` records the execution order of
the two tables. Return the claim in its two forms: with a source run, whose
initializers can read the results of earlier ones, and with the termination premise,
for when that run cannot be proved. Any premise on foreign closures stays. -/
private def prepareFilled (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (ns : Name) (inputE : Expr) (reads : Reads) (cells : Array CellModule)
    (scalars externs : Bool) (main : StartupFile)
    (imported? : Option (Name × String) := none) (readable : Bool := false) :
    TermElabM FilledClaims := do
  let { evaluation, .. } := context
  let trueE := RunCheck.trueRefl
  let inputType := mkConst ``Closing.Input
  let unitType := mkConst ``CellUnit
  let need := main.adjust (filledConfig evaluation externs scalars)
  let needE := needsExpr need
  let reuse := main.ns == ns
  let (claims, literals, decimal, words) ←
    checkInitializers hooks context recording ns cells externs need main readable
  -- The base runtime has the contracts that the module or an initializer asks for, and those that only the initializers
  -- use: on the digits of a first decimal constant, and with a word literal also in the conversions.
  let own ← if words then Numbers.asked decimal else if decimal then pure #[← Numbers.digits] else pure #[]
  let asked ← Answers.appended (#[main.askedE] ++ claims.map (·.askedE) ++ own)
  Answers.withRuntime (mkConst (ns ++ `program)) (← Answers.externsE externs) asked fun runtime => do
  let claims := claims.map ({ · with baseE := runtime.base })
  -- An additional reader has its own header under `again`, but callers of
  -- its public theorem also use the initializer tables by name. Define each
  -- table there directly unless the first reader already owns that name.
  let env ← getEnv
  let owner := certileanNamespace env context.f
  let tableName (suffix : Name) :=
    if ns == owner ++ `again && !env.contains (owner ++ suffix) then owner ++ suffix
    else ns ++ suffix
  let addTable (suffix : Name) (value : Expr) (doc : String) : TermElabM Expr := do
    let name := tableName suffix
    hooks.addDefinition name (← inferType value) value doc
    Answers.constE name
  let ground := groundOf reads cells
  let direct := cells.filter (·.read.direct)
  let count := direct.size
  let inspect := main.consume matches .publication _
  let mixed := readable || inspect || words || decimal || direct.any fun c => !c.reads.cells.isEmpty
  let statics := ground ++ direct.map fun cell => (cell.read.name, cell.read.cName)
  let inputs := claims.foldl (init := main.inputs) fun inputs claim => inputs ++ claim.inputs
  let membersE ← addTable `once_members (← mkListLit inputType inputs)
    "The members of the module and of the modules of all the initializers."
  let staticsE ← addTable `once_statics (← Statics.staticsExpr ground)
    "The ground statics that the module and its initializers read."
  let cellReads := cells.toList.map (·.read)
  let typeE (read : InitializerRead) := mkApp2 (mkConst ``Lean.Expr.const) (toExpr read.typeName)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Lean.Level))
  let entries ← cellReads.mapM fun read => do
    let slot := Once.identifierE read.cName
    let state := if read.direct then slot else Once.identifierE (read.cName ++ "_once")
    mkAppM ``Prod.mk #[toExpr read.name, ← mkAppM ``Prod.mk #[typeE read,
      ← mkAppM ``Prod.mk #[slot, state]]]
  let (units, claimsAt) ← Numbers.units entries (cellReads.map (·.name)) literals claims
      fun entry claim =>
    mkAppN (mkConst ``CellUnit.mk)
      #[entry, claim.claim[3]!, claim.claim[0]!, claim.staticsE, claim.cellsE, claim.externsE,
        claim.smallTagsE]
  let paired := cellReads.zip units
  let constantsE ← if count == 0 then mkListLit unitType [] else
    addTable `direct_units (← mkListLit unitType ((paired.filter (·.1.direct)).map Prod.snd))
      "The direct initializers in declaration order."
  let once := paired.filter (!·.1.direct)
  let unitsE ← addTable `once_units (← mkListLit unitType (once.map Prod.snd))
    "The initializers of the once cells that the module reads and of those that these read in turn, \
      each after the initializers of the cells that it reads: the closed term with its slot and its \
      cell, its body, its module and the closed terms that they read."
  -- Explicit deletion requires the replay's check of the resulting heap,
  -- even when no initializer builds a closure.
  let applies := claims.any (·.use == .applies)
  let owns := imported?.any (definedSlot evaluation recording)
  let builders := owns || claims.any (·.use.any) || staticCodes evaluation recording reads cells ||
    cells.any fun c => (bodiesOf (declarationsOf evaluation c.members)).any
      (anyNode (· matches .del ..))
  if inspect && (builders || words || decimal) then
    throwError "the final publication needs closure-free initializers without numeric helpers"
  if readable && (builders || words || decimal) then
    throwError "the getter needs initializers without builders or numeric helpers"
  if words && builders then
    throwError "the initializer chain needs both a word literal and a closure code map"
  -- A linked slot must survive the whole store sequence, even when every
  -- store fills a once cell and no direct assignment appears in the order.
  let ordered := mixed || count != 0 || imported?.isSome
  let targetWords := imported?.isNone && !main.atCodes?.isSome && claims.any (·.word?.isSome)
  if imported?.isSome && (!builders || applies || need.byteWrites) then
    throwError "a linked reader needs cell builders without byte writes or initializer callbacks"
  let program := mkConst (ns ++ `program)
  let startup := if applies then
      mkApp3 (mkConst ``nestedRouteBase) program runtime.base (mkRawNatLit 1)
    else runtime.base
  -- The rules for a first decimal constant take the contract on its digits last, after one other premise.
  let withDigits (proof : Expr) : MetaM Expr := do
    unless decimal do return proof
    let entries ← Numbers.digits
    let meets ← runtime.contracts entries
    let meets := if applies then
        mkAppN (mkConst ``nestedRouteBase_contracts) #[program, runtime.base, entries, meets, mkRawNatLit 1]
      else meets
    let .forallE name premise _ _ ← inferType proof
      | throwError "expected a premise before the contract on the digits"
    withLocalDeclD name premise fun given => mkLambdaFVars #[given] (mkApp2 proof given meets)
  -- A closure reader states its claim at the module context. The other
  -- readers can use the context at the entry declaration.
  let contextE := match main.consume with
    | .counted m => m.closures[0]?.getD (mkApp (mkConst ``Closing.Input.directContext) inputE)
    | .checked _ | .publication _ => mkApp (mkConst ``Closing.Input.directContext) inputE
  let atCodes (proof : Expr → MetaM Expr) : MetaM Expr := do
    let type ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.CompCert.V318.Concrete.Value)
    withLocalDeclD `other type fun other => do
      mkLambdaFVars #[other] (← proof other)
  let aritiesE ← if builders || targetWords then do
      let pairs ← ((cellReads.drop decimal.toNat).zip claims.toList).filterMapM fun (read, claim) => do
        if !claim.use.any then return none
        return some (← mkAppM ``Prod.mk #[toExpr read.name, claim.closures[1]!])
      let type := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) (mkConst ``GlobalInfo)
      pure (mkApp (mkConst ``CellBuilder.arities) (← mkListLit type pairs))
    else pure (mkConst ``CellBuilder.arities)
  let identifierType := mkConst ``Clight.Ident
  let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name) identifierType
  let pairE (name : Name) (identifier : Expr) : Expr :=
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Name) identifierType (toExpr name) identifier
  let initsE ← addTable `once_inits
    (← mkListLit pairType (cellReads.map fun read => pairE read.name (Once.identifierE read.initName)))
    "The identifier of the initializer of each direct constant and once cell in execution order."
  -- The members and the closed terms of the module `own` are parts of the tables, the cells of
  -- `filledE`.
  let withinCells (ownReads : Reads) (filledE : Expr) :=
    let positions := ownReads.cells.map fun read =>
      (once.findIdx? (·.1.name == read.name)).getD cellReads.length
    subsetE Once.cellType filledE positions
  let withinE (own : StartupFile) (ownReads : Reads) (offset : Nat) (available filledE : Expr) :
      MetaM Expr := do
    let staticPositions := ownReads.statics.toList.map fun entry =>
      (statics.findIdx? (·.1 == entry.1)).getD statics.size
    mkAppM ``And.intro #[subsetE inputType membersE (List.range' offset own.inputs.length),
      ← mkAppM ``And.intro #[subsetE pairType available staticPositions,
        withinCells ownReads filledE]]
  -- The declarations of the program, as `filledCellRuns` states them.
  let declarationsE ← mkAppM ``Array.toList
    #[mkApp (mkConst ``EmitC.Resolve.InternalizedDeclarations.declarations)
      (mkApp (mkConst ``Recording.internalized) (mkApp (mkConst ``Closing.Input.recording) inputE))]
  let recordedType ← withLocalDeclD `member inputType fun member => do
    mkLambdaFVars #[member] (← mkAppM ``Membership.mem
      #[declarationsE, mkApp (mkConst ``Closing.Input.declaration) member])
  let rfl (type value : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) type value
  let optional (type : Expr) : Expr := mkApp (mkConst ``Option [0]) type
  let some' (type value : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) type value
  let globType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType (mkConst ``Clight.GlobDef)
  let clightParameterType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType
    (mkConst ``Clight.CType)
  let noneOf (type : Expr) : Expr :=
    rfl (mkApp (mkConst ``List [0]) type) (mkApp (mkConst ``List.nil [0]) type)
  let parametersE ← mkAppM ``And.intro #[noneOf clightParameterType,
    noneOf (mkApp (mkConst ``Param) (mkConst ``Purity.impure))]
  -- The entry world and the entry heap of a certificate.
  let atEntry (proof : Expr → Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `entry ContractModule.blockAllocation fun entry =>
    withLocalDeclD `entryHeap ContractModule.heapType fun entryHeap => do
      mkLambdaFVars #[entry, entryHeap] (← proof entry entryHeap)
  -- Each cell is ready after the cells before it.
  let mut offset := main.inputs.length
  let mut ready : Array Name := #[]
  let mut withins : Array Expr := #[]
  let mut casts : Array (Nat × MetaM Expr) := #[]
  let mut wordSteps : Array (Expr → MetaM Expr) := #[]
  for (cell, i) in cells.zipIdx do
    let c := cell.read.name
    let initE := Once.identifierE cell.read.initName
    let init := EmitC.LP64ClightContext.sourceIdentifier cell.read.initName
    let some index := evaluation.lowered.definitions.findIdx? (·.1 == init)
      | throwError "no function {cell.read.initName}"
    let initial? := literals.find? c
    let claim? := claimsAt[i]!
    let functionE ← match initial?, claim? with
      | some (_, member), _ => pure (mkApp (mkConst ``Closing.Input.function) member.input)
      | _, some claim => pure claim.claim[1]!
      | _, _ => throwError "no initializer for {c}"
    let definitionE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType
      (mkConst ``Clight.GlobDef) initE (mkApp (mkConst ``Clight.GlobDef.function)
        (mkApp (mkConst ``Clight.Fundef.internal) functionE))
    let listedE := rfl (optional pairType) (some' pairType (pairE c initE))
    let definedE := rfl (optional globType) (some' globType definitionE)
    if let some (scope, { input, ready := entry, .. }) := initial? then
      let unit := units[i]!
      let same ← mkAppM ``And.intro #[rfl (mkConst ``Name) (toExpr c),
        ← mkAppM ``And.intro #[rfl (mkConst ``Lean.Expr) (typeE cell.read),
          ← mkAppM ``And.intro #[← mkEqRefl (mkApp (mkConst ``CellUnit.code) unit),
            ← mkEqRefl (mkApp (mkConst ``CellUnit.calls) unit)]]]
      if !decimal || i != 0 then
        let some defined ← definesWords? input | throwError "missing word helper for {c}"
        let line := mkApp2 (mkConst ``Closing.Input.of_lineCalleeCheck) input trueE
        let proof := mkAppN (mkConst ``NumberInit.Literal.checked)
          #[input, initsE, unit, initE, mkRawNatLit i, mkRawNatLit index, listedE, definedE,
            line, defined, parametersE, same, trueE]
        let name := scope ++ `cell_ready
        discard <| hooks.addTheorem name (← inferType proof) proof
          s!"The initializer of `{c}` calls the allocating branch of `lean_uint64_to_nat`."
        ready := ready.push name
        casts := casts.push (i, Answers.constE name)
        continue
      let line := mkAppN (mkConst ``lineReady_of_decimalBody) #[input, entry,
        noneOf (mkApp (mkConst ``Param) (mkConst ``Purity.impure)), trueE]
      let step := mkAppN (mkConst ``DecimalStart.of_ready)
        #[input, initsE, unit, initE, mkRawNatLit index, listedE, definedE, line, parametersE, same, trueE]
      let proof := mkApp step (← mkDecideProof (← ContractModule.binderAt (← inferType step) #[]))
      let name := scope ++ `cell_ready
      discard <| hooks.addTheorem name (← inferType proof) proof
        s!"The initializer of `{c}` reads its decimal string from the initialized globals."
      ready := ready.push name
      if words then casts := casts.push (i, Answers.constE name)
      continue
    let some claim := claim? | throwError "no initializer for {c}"
    let (ownDeclarationsE, declarationE) := (claim.claim[0]!, claim.claim[2]!)
    let earlier := if mixed then (cellReads.take i).countP (·.direct) else min count i
    let available ← if count == 0 then pure staticsE else
      Statics.staticsExpr (statics.extract 0 (ground.size + earlier))
    let filledE ← mkListLit Once.cellType <| if mixed then
        ((cellReads.take i).zip entries).filterMap fun (u, e) => if u.direct then none else some e
      else (entries.take i).drop count
    let recordedE ← Module.forallMem inputType recordedType
      (claim.inputs.map fun input => (input, mkApp (mkConst ``Closing.Input.declaration_mem) input))
    let sameE ← mkAppM ``And.intro #[rfl (mkConst ``Name) (toExpr c),
      ← mkAppM ``And.intro #[rfl (mkConst ``Lean.Expr) (typeE cell.read), claim.isCodeE]]
    let bodies := bodiesOf (declarationsOf evaluation cell.members)
    let fuel := bodies.foldl (init := 1) fun count body => count + nodeCount body
    unless builders || delFreeCheck fuel bodies do
      throwError "the initializer of {c}: a function of its module deletes an object (`del`)"
    let within ← withinE claim.startup cell.reads offset available filledE
    if mixed && (!decimal || words) && !builders then
      if let some step := Numbers.candidate? evaluation (declarationsOf evaluation cell.members)
          claim.selection cell.reads.cells claim.first.input main.idsE initsE units[i]! initE i index
          listedE definedE parametersE within then
        casts := casts.push (i, step)
    let builderStep (word : Bool) (other : Expr) : MetaM Expr := do
      let codes := mkApp3 (mkConst ``codePointerMap) program contextE other
      let pointers := if claim.use.any then
          #[mkApp3 (mkConst ``codePointers_codePointerMap) program claim.closures[0]! other]
        else #[]
      let refines ← if word then do
          let some proof := claim.word? | throwError "missing word initializer"
          TargetWord.atCodes proof claim.externsE claim.askedE codes pointers[0]?
            (applies && claim.use != .applies)
        else Answers.valuesAt (claim.ns ++ `refines) fun ref => do
          if claim.use == .applies then return ← mkAppM ``CellBuilder.withoutApplications #[ref, pointers[0]!]
          let simple := mkAppN ref (#[codes] ++ pointers)
          if applies then mkAppM ``CellBuilder.oneLayer #[simple] else pure simple
      let runtime := if applies then startup else claim.baseE
      let rule := mkConst (if word then ``CellBuilder.readyOver else ``CellBuilder.ready)
      pure <| mkAppN rule
        (#[needE, codes, mkApp aritiesE units[i]!, runtime, claim.idsE, declarationsE, initsE,
          available, membersE, filledE] ++ (if word then #[mkConst ``CellReplay.SizeWord.basis] else #[]) ++
          #[inputE, claim.membersE, units[i]!, initE, functionE,
          declarationE, mkRawNatLit i, mkRawNatLit index, listedE, definedE, parametersE, recordedE,
          rfl (← inferType ownDeclarationsE) ownDeclarationsE, claim.memE, sameE, within, refines])
    if targetWords then wordSteps := wordSteps.push (builderStep true)
    let proof ← if builders then atCodes (builderStep false)
    else atEntry fun entry entryHeap => do
      let rule := if readable then ``Cached.readyWithBytes else ``CellReady.of_route
      return mkAppN (mkConst rule)
        #[needE, claim.idsE, claim.baseE, inputE, declarationsE, initsE, membersE, claim.membersE,
          available, filledE, units[i]!, initE, functionE, declarationE, mkRawNatLit i,
          mkRawNatLit index, mkRawNatLit fuel, listedE, definedE, parametersE, recordedE,
          rfl (← inferType ownDeclarationsE) ownDeclarationsE, claim.memE, sameE, within, trueE,
          ← Answers.valuesAt (claim.ns ++ `refines), entry, entryHeap]
    let name := claim.ns ++ `cell_ready
    discard <| hooks.addTheorem name (← instantiateMVars (← inferType proof)) proof
      s!"The initializer of `{c}` is ready after the earlier assignments \
        by `{claim.ns ++ `refines}`."
    ready := ready.push name
    withins := withins.push (← mkAppM ``And.right #[within])
    offset := offset + claim.inputs.length
  -- All initializers are ready, so they fill the cells in their order.
  let readyE ← if words then Numbers.ready casts ready else if builders then atCodes fun other => do
    let later ← (ready.extract decimal.toNat ready.size).foldrM (init := mkConst ``True.intro)
      fun name later => do mkAppM ``And.intro #[mkApp (← Answers.constE name) other, later]
    -- The decimal initializer has no partial application, so the table has no arities for it.
    let some first := if decimal then ready[0]? else none | return later
    mkAppM ``And.intro #[← Answers.constE first,
      ← mkAppM ``And.intro #[← mkEqRefl (mkApp aritiesE units[0]!), later]]
  else atEntry fun entry entryHeap => do
    let chain (names : Array Name) := names.foldrM (init := mkConst ``True.intro) fun name later => do
      let ref ← Answers.constE name
      let step := if decimal && some name == ready[0]? then ref else mkApp2 ref entry entryHeap
      mkAppM ``And.intro #[step, later]
    if mixed || count == 0 then chain ready else
      mkAppM ``And.intro #[← chain (ready.extract 0 count), ← chain (ready.extract count ready.size)]
  let items := (evaluation.fileUnit Config.lp64InlineClosure).items
  let strings := ground.toList.filterMap fun (name, cName) =>
    match EmitC.ToClight.pointerGroundValue? items 1 cName with
    | some (.string data) => some (name, data)
    | _ => none
  -- What holds of the function after the initializers, and the proof that it does wherever the counted
  -- route can start, from the claim of its module.
  let scalarsE := toExpr scalars
  let required := mixed || (unheld? items recording.internalized.declarations ground.toList).isSome
  let namesE := toExpr ground.toList
  -- Marking a list visits each cons and its head, then the final nil.
  -- Even a 128-element table therefore needs more than 256 visits.
  let walkFuel := mkRawNatLit 512
  let allUnits ← if mixed || ((builders || targetWords) && ordered) then mkListLit unitType units
    else if count == 0 then pure unitsE else mkAppM ``List.append #[constantsE, unitsE]
  let makePlan : TermElabM (Expr × Expr) := do
    let .ok plan := StaticInitial.plan evaluation recording ground
      | throwError "no static plan for the initializers"
    let itemsE ← mkAppM ``EmitC.Surface.TranslationUnit.items
      #[← mkAppM ``EmitC.Program.Certificate.surfaceUnit
        #[mkApp (mkConst ``Closing.Input.programCertificate) inputE]]
    return (itemsE, mkAppN (mkConst ``StaticPlan.ofTables)
      #[itemsE, toExpr plan.positions, toExpr plan.splits, toExpr plan.functions])
  let allCellsE := mkApp4 (mkConst ``List.map [.zero, .zero]) unitType Once.cellType
    (mkConst ``CellUnit.cell) unitsE
  let order := paired.foldr (init := mkConst ``InitializerOrder.done) fun (read, unit) rest =>
    mkApp2 (mkConst (if read.direct then ``InitializerOrder.assign else ``InitializerOrder.fill))
      unit rest
  let tableE := rfl (mkApp (mkConst ``List [0]) pairType) staticsE
  if readable then
    let (itemsE, plan) ← makePlan
    let planE ← addTable `initializer_plan plan
      "The static objects read by the module and the initializers."
    let sound := mkAppN (mkConst ``StaticPlan.sound_of_check)
      #[planE, itemsE, ← mkEqRefl (mkApp (mkConst ``EmitC.ToClight.shapeTable) itemsE), trueE]
    let rule := mkConst ``Cached.withBytes
    let args := #[needE, runtime.base, inputE, main.idsE, planE, namesE, sound, trueE, trueE,
      staticsE, tableE, membersE, trueE, allUnits, order, ← mkEqRefl allUnits, trueE, trueE]
    let args ← checkCellTable (← inferType rule) args false once.length
    let allStaticsE ← if count == 0 then pure staticsE else Statics.staticsExpr statics
    let inside ← withinE main reads 0 allStaticsE allCellsE
    let proof := mkAppN rule (args ++ #[mkApp (mkConst ``RouteNeeds.filled_marksAll) scalarsE,
      initsE, trueE, trueE, readyE, main.membersE, main.staticsE, main.cellsE, inside])
    return ← FilledClaims.inScope { evaluated := do
      discard <| hooks.addTheorem (ns ++ `cached_ready) (← instantiateMVars (← inferType proof)) proof
        "The ordered calls and stores retain the initialized object, scalar and string bytes." }
  let (afterE, runsE, regular) ← readerAt main ns evaluation context.members need needE runtime.base scalarsE
  -- Both the host-width implication and the header proof evaluate precisely
  -- the same target replay. Check it once at the actual plan and share it.
  let targetProof := ns ++ `initializer_words
  let targetReplay (start : TermElabM Expr) : TermElabM Unit := do
    if (initializerCall? evaluation cells CellReplay.SizeWord.supports).isSome then
      withSourceRun do
        let run ← start
        let checked ← if builders && targetWords then do
            let .forallE _ premise _ _ ← inferType run | throwError "missing replay check"
            let some (_, test, _) := premise.eq? | throwError "missing target condition"
            unless test.isAppOfArity ``CellBuilder.check 6 do throwError "expected builder replay"
            let check := mkAppN (mkConst ``CellReplay.SizeWord.builders) test.getAppArgs
            discard <| hooks.addTheorem targetProof (← mkEq check (toExpr true)) trueE
              "The source initializers finish with the target word operations."
            Answers.constE targetProof
          else pure trueE
        let proof ← Numbers.targetReplayUsing run checked
        discard <| hooks.addTheorem (ns ++ `refines_initial_cells_lp64)
          (← instantiateMVars (← inferType proof)) proof
          s!"On LP64 the initializers run and place the cached values read by `{context.f}`."
  -- Portable and target replays use exactly the same static plan, addresses,
  -- C initializers and checks on the order of publication.
  let builderArgs (rule itemsE planE : Expr) : MetaM (Array Expr) := do
    let sound := mkAppN (mkConst ``StaticPlan.sound_of_check)
      #[planE, itemsE, ← mkEqRefl (mkApp (mkConst ``EmitC.ToClight.shapeTable) itemsE), trueE]
    let named := mkAppN (mkConst ``StaticPlan.named_of_check) #[planE, contextE, trueE]
    let mut args := #[needE, startup, inputE, main.idsE, planE, namesE, sound, contextE, named, trueE]
    if ordered then
      args := args ++ #[staticsE, tableE, membersE, trueE, allUnits, order, ← mkEqRefl allUnits,
        trueE, trueE]
    else
      args := args ++ #[membersE, trueE, unitsE]
    checkCellTable (← inferType rule) args (!ordered) once.length
  let wordRun (prepared : Option (Expr × Expr)) : TermElabM Unit := do
    unless targetWords do return
    withSourceRun do
      let (itemsE, planE) ← match prepared with
        | some pair => pure pair
        | none => do
          let (items, plan) ← makePlan
          pure (items, ← addTable `word_plan plan "The static table for the target word operations.")
      let target := mkConst ``CellReplay.SizeWord.target
      let rule := if decimal then mkApp (mkConst ``DecimalBuilderRuns.checkedOver) target
        else if ordered then mkConst ``StartupBuilderRunsOver.checked
        else mkApp (mkConst ``BuilderRunsOver.checked) target
      let args ← builderArgs rule itemsE planE
      let steps ← atCodes fun other => do
        let rest ← wordSteps.foldrM (init := mkConst ``True.intro) fun step rest => do
          mkAppM ``And.intro #[← step other, rest]
        unless decimal do return rest
        mkAppM ``And.intro #[← Answers.constE ready[0]!,
          ← mkAppM ``And.intro #[← mkEqRefl (mkApp aritiesE units[0]!), rest]]
      let (same, atCodes, checked) ← builderReader main regular program contextE needE scalarsE reuse
      let available ← if count == 0 then pure staticsE else Statics.staticsExpr statics
      let within ← withinE main reads 0 available allCellsE
      let proof := mkAppN rule (args ++ #[mkApp (mkConst ``RouteNeeds.filled_marksAll) scalarsE,
        initsE] ++ (if ordered && !decimal then #[target] else #[]) ++ #[declarationsE, aritiesE, steps,
        walkFuel, main.membersE, main.staticsE, main.cellsE, within, scalarsE, same, atCodes, checked])
      let replay ← if (← getEnv).contains targetProof then do
          let done ← Answers.constE targetProof
          let some (_, test, _) := (← inferType done).eq? | throwError "missing replay equality"
          -- Share the small-step check without unfolding either evaluator in the consumer.
          mkEqTrans (mkAppN (mkConst ``CellReplay.SizeWord.target_check) test.getAppArgs) done
        else pure trueE
      let proof := mkApp (← withDigits proof) replay
      discard <| hooks.addTheorem (ns ++ `refines_word_cells)
        (← instantiateMVars (← inferType proof)) proof
        s!"The initializers of `{context.f}` use the word operations of the checked LP64 header."
  if builders then
    let (itemsE, plan) ← makePlan
    let planE ← addTable `initializer_plan plan
      "The static objects read by the module and the initializers."
    let (same, atCodes, checked) ← builderReader main regular program contextE needE scalarsE reuse
    let rule := if owns then
        mkApp (mkConst ``LiveRoot.Origin.checkedOrder) (mkConst ``LiveRoot.Origin.defined)
      else mkConst (if imported?.isSome then ``LiveRoot.checked
        else if decimal then ``DecimalBuilderRuns.checked
        else if ordered then ``OrderedBuilderRuns.checked else ``BuilderRuns.checked)
    let args ← builderArgs rule itemsE planE
    let available ← if count == 0 then pure staticsE else Statics.staticsExpr statics
    let access := imported?.isSome && LiveRoot.directAccess (declarationsOf evaluation context.members)
    let ending ← match imported? with
      | some key =>
        orderedReader ns key access inputE contextE needE
          (subsetE inputType membersE (List.range main.inputs.length)) (withinCells reads allCellsE)
      | none => pure #[← withinE main reads 0 available allCellsE,
          scalarsE, same, atCodes, checked]
    let calls ← if imported?.isSome then do
        let contract ← if decimal then runtime.contracts (← Numbers.digits)
          else pure (mkConst ``True.intro)
        pure #[toExpr decimal, readyE, contract]
      else pure #[readyE]
    let proof := mkAppN rule (args ++ #[mkApp (mkConst ``RouteNeeds.filled_marksAll) scalarsE,
      initsE, declarationsE, aritiesE] ++ calls ++
      #[walkFuel, main.membersE, main.staticsE, main.cellsE] ++ ending)
    let proof ← if imported?.isSome then pure proof else withDigits proof
    let save (complete : Expr) : TermElabM Unit := do
      let complete ← main.useCodes complete needE decimal ordered
      let (suffix, doc) := match imported? with
        | none => (`refines_initial_cells,
            "The initializers publish their results at the program code pointers before the reader runs.")
        | some key => (if owns then `refines_defined_graph else if access then `refines_imported_graph
            else `refines_graph,
            s!"The original file's initializers preserve the slot where the caller supplies `{key.1}`.")
      let statement ← inferType complete
      let statement ← if imported?.isSome then do
          let .forallE n domain result info := statement | throwError "missing caller code map"
          unless result.isAppOfArity ``LiveRoot.Ordered 18 ||
              result.isAppOfArity ``LiveRoot.Origin.Ordered 19 do throwError "missing ordered reader"
          pure (.forallE n domain (mkApp result.appFn! result.appArg!.headBeta) info)
        else pure statement
      discard <| hooks.addTheorem (ns ++ suffix) statement complete doc
    -- As for the other runs, check the C certificates first, then the source execution.
    -- The final claim is available only after successful replay.
    let name := ns ++ `initializer_runs
    discard <| hooks.addTheorem name (← inferType proof) proof
      "Given the successful source replay, the initializer calls and stores establish the reader."
    let ordinaryRun : TermElabM Unit := do
      let start ← Answers.constE name
      let ordinary := save (mkApp start trueE)
      let some q := platform? evaluation cells | return ← ordinary
      let .forallE _ premise _ _ ← inferType start | return ← ordinary
      let some (_, check, _) := premise.eq? | return ← ordinary
      unless check.isAppOfArity ``CellBuilder.check 6 do return ← ordinary
      -- A fixed answer suffices for the whole sequence, including stored closures.
      -- Try both answers only when the direct check cannot resolve the platform query.
      attemptOr ordinary (limits := false) fun error => do
        stepFails (ns.str "source run of the initializers") error
        let both := mkAppN (mkConst ``CellReplay.builders_of_both)
          (#[toExpr q] ++ check.getAppArgs ++ #[trueE, trueE])
        save (mkApp start both)
    -- Only attempt the additional mark after an ordinary replay failed
    -- and a real allocation was present. The kernel checks every source
    -- call, the fresh object and its persistent child at the mark.
    let evaluated := withSourceRun do
      if !(certified.callerHeaps.get (← getOptions)) || imported?.isSome || !ordered ||
          decimal || applies || need.byteWrites ||
          (initializerCall? evaluation cells fun f =>
            f == ``Thunk.mk || f == ``Thunk.pure || f == ``ST.Prim.mkRef).isNone then
        return ← ordinaryRun
      attemptOr ordinaryRun (limits := false) fun error => do
        stepFails (ns.str "source run of the initializers") error
        let (tables, verify, after, graph) ← publicationReader ns inputE contextE needE walkFuel
        let proof := mkAppN (mkConst ``CellPublication.checked)
          (args ++ #[mkApp (mkConst ``RouteNeeds.filled_marksAll) scalarsE,
            initsE, declarationsE, aritiesE, readyE, walkFuel] ++ tables ++
            #[ending[0]!, ← mkEqRefl (toExpr false), trueE, verify, after, graph, trueE])
        let .forallE n domain result info ← inferType proof | throwError "missing caller code map"
        unless result.isAppOfArity ``CellPublication.Runs 16 do throwError "missing checked reader"
        discard <| hooks.addTheorem (ns ++ `refines_graph)
          (.forallE n domain (mkApp result.appFn! result.appArg!.headBeta) info) proof
          "After the checked initializers and marks the nullary reader returns in the same memory."
    return ← FilledClaims.inScope {
      evaluated
      platform := targetReplay (Answers.constE name), word := wordRun (some (itemsE, planE)) }
  -- A plan fixes the addresses and objects of ground statics. Where it is optional,
  -- keep the ordinary ground route unless it enables a checked source run, which the
  -- kernel tries under the limits of a theorem.
  let unplanned ← IO.mkRef (none : Option Exception)
  let plan? ← if required then some <$> makePlan
    else if ground.isEmpty || !cells.any (fun c => !c.reads.statics.isEmpty) then pure none
    else ContractCells.boundedOr (dropped := fun error => unplanned.set (some error)) do
      let (itemsE, planE) ← makePlan
      unless ← checkTrue (ns ++ `initializer_plan) (mkAppN (mkConst ``CellReplay.acceptPlan)
          #[planE, itemsE, namesE, walkFuel, allUnits]) do throwError "the kernel does not accept it"
      return (itemsE, planE)
  let usePlan := plan?.isSome
  -- A source run that fails without a plan also says why there is none.
  let withSourceRun (run : TermElabM Unit) : TermElabM Unit := do
    let some why ← unplanned.get | withSourceRun run
    tryCatchRuntimeEx (withSourceRun run) fun error =>
      throwError "{error.toMessageData} (no plan of the static objects: {why.toMessageData})"
  let (theoremName, project) := if decimal then
      (``AfterCells.FromTie.decimalStarts, ``DecimalStarts.builtMemory)
    else if mixed then
      (``AfterCells.FromTie.orderedRuns, ``OrderedRuns.builtMemory)
    else match usePlan, count == 0 with
    | true, true => (``AfterCells.FromTie.staticFilledRuns, ``StaticFilledRuns.builtMemory)
    | true, false => (``AfterCells.FromTie.staticConstantRuns, ``StaticConstantRuns.builtMemory)
    | false, true => (``AfterCells.FromTie.filledCellRuns, ``FilledCellRuns.builtMemory)
    | false, false => (``AfterCells.FromTie.filledConstantRuns, ``FilledConstantRuns.builtMemory)
  let theoremType ← inferType (mkConst theoremName)
  let mut arguments := #[afterE, needE, runtime.base, inputE, main.idsE]
  if let some (itemsE, plan) := plan? then
    let planE ← addTable `initializer_plan plan
      "The static objects read by the module and the initializers."
    let sound := mkAppN (mkConst ``StaticPlan.sound_of_check)
      #[planE, itemsE, ← mkEqRefl (mkApp (mkConst ``EmitC.ToClight.shapeTable) itemsE), trueE]
    arguments := arguments ++ #[planE, namesE, sound, trueE, trueE]
    if mixed || count != 0 then arguments := arguments ++ #[staticsE, tableE]
  else
    arguments := arguments ++ #[staticsE, namesE, tableE, trueE, toExpr strings, trueE]
  arguments := arguments ++ #[membersE, trueE]
  if mixed then
    arguments := arguments ++ #[allUnits, order, ← mkEqRefl allUnits, trueE, trueE]
  else if count == 0 then arguments := arguments.push unitsE
  else arguments := arguments ++ #[constantsE, unitsE, trueE, trueE]
  let apart := !mixed && (count == 0 || !usePlan)
  arguments ← checkCellTable theoremType arguments apart once.length
  arguments := arguments ++ #[mkApp (mkConst ``RouteNeeds.filled_marksAll) scalarsE, initsE]
  if usePlan && count == 0 && !mixed then arguments := arguments.push declarationsE
  let allStaticsE ← if count == 0 then pure staticsE else Statics.staticsExpr statics
  let inside ← withinE main reads 0 allStaticsE allCellsE
  let applyReady (proof : Expr) :=
    arguments ++ #[proof, main.membersE, main.staticsE, main.cellsE, inside, runsE]
  if let .publication step := main.consume then
    unless mixed && usePlan do throwError "the final publication needs a checked static plan"
    return ← FilledClaims.inScope { evaluated := withSourceRun do
      let read ← step order needE main.idsE
      let result ← inferType read
      unless result.isAppOfArity ``AfterCells.FromPublication 10 do
        throwError "expected a reader of the last publication"
      let fields := result.getAppArgs
      unless fields[0]!.isApp && fields[0]!.appArg! == order do
        throwError "expected the reader at this initializer order"
      -- Keep the reader’s own projections in the statement. The kernel checks
      -- the same subset evidence against these tables as against their literals.
      let proof := mkAppN (mkConst ``AfterCells.FromPublication.ordered)
        ((arguments.set! 0 fields[0]!.appFn!) ++ #[readyE, fields[4]!, fields[5]!, fields[6]!,
          inside, fields[8]!, fields[9]!, read, walkFuel, trueE])
      discard <| hooks.addTheorem (ns ++ `refines_initial_cells) (← inferType proof) proof
        "Replay the source initializers, their calls and stores, then run the checked reader." }
  arguments := applyReady readyE
  -- The numeric replay at the base runtime of the scope, for the postcondition `after`.
  let numeric (args : Array Expr) (after runs : Expr) (save : Expr → TermElabM Unit) : TermElabM Unit := do
    let all ← Numbers.allReaders args program walkFuel main.cellsE decimal
    let name := ns ++ `initializer_numbers
    discard <| hooks.addTheorem name (← inferType all) all
      "Numeric initialization supplies every postcondition obtained from its final tie."
    save (mkApp2 (← Answers.constE name) after runs)
  -- A reused reader may already have its held-heap theorem.
  unless regular.isNone || need.byteWrites || (← getEnv).contains (main.ns ++ `refines_built) do
    addBuilt hooks (main.ns ++ `refines) true
  if words && regular.isNone then throwError "a word initializer needs its conversion contracts"
  if words then return ← FilledClaims.inScope { evaluated := withSourceRun <| numeric arguments afterE runsE fun proof => do
    discard <| hooks.addTheorem (ns ++ `refines_initial_cells) (← inferType proof) proof
      "The checked word and conversion initializers place each value before its first read." }
  -- Check the common initializer prefix once. Its final invariant is a parameter:
  -- both the caller and the held-heap claim instantiate the same checked theorem.
  -- A byte writer keeps the full storage tie until graph construction.
  let filled ← do
    let common ← withLocalDeclD `after (mkConst ``AfterCells) fun after => do
      mkLambdaFVars #[after] (← withDigits (mkAppN (mkConst theoremName) (arguments.pop.set! 0 after)))
    let name := ns ++ `initializer_runs
    discard <| hooks.addTheorem name (← inferType common) common
      "The initializer calls and stores establish every postcondition that follows from the final tie."
    let runs ← Answers.constE name
    unless need.byteWrites do
      let switches := needE.getArg! 0
      let held := mkApp3 (mkConst ``AfterCells.held) switches (mkConst (ns ++ `program)) main.cellsE
      let heldProof := mkApp4 (mkConst ``AfterCells.held_fromTie) switches (mkConst (ns ++ `program))
        main.idsE main.cellsE
      let fromHeld := mkApp2 runs held heldProof
      let starts ← mkAppM project #[fromHeld]
      discard <| hooks.addTheorem (ns ++ `refines_built_cells) (← inferType starts) starts
        "For every terminating source initialization, the initializer calls give a held heap with \
          the module's tables filled (`AfterCells.builtMemory`, `BuiltRuns.afterCells`)."
    main.consumeAt (mkApp2 runs afterE runsE) needE decimal mixed usePlan (count == 0)
  let summary := s!"The Clight function `{ns ++ `function}` refines the impure LCNF body \
    `{ns ++ `code}` of `{context.f}` with the calls of its module closed after the initializers \
    `{unitsE.getAppFn.constName!}` of its once cells"
  let placed := if scalars then ScalarForm.complete.text else ""
  let use := regular.map (·.claim.use)
  let codes := if use == some .none then "" else s!", {codesText}"
  let premise := if use == some .applies then "The premise `RouteForeignClosuresAt` of the module on \
      the closures of other functions stays (`AfterCells.closures`), and none on the memory."
    else "No premise on the memory or on the arguments is left."
  let rest := s!"{premise} A call refinement from that memory, not the startup of the program."
  if count != 0 || usePlan then
    let order := if mixed then "initializers in dependency order"
      else if count == 0 then "once initializers"
      else "direct initializers and then the once initializers"
    let save (proof : Expr) (start : String) := do
      discard <| hooks.addTheorem (ns ++ `refines_initial_cells)
        (← instantiateMVars (← inferType proof)) proof
        s!"{start} Their calls and stores place the values read by `{context.f}`. {rest}"
    -- Check the replay equation as part of the theorem itself. Prechecking it
    -- would run every initializer a second time in the kernel.
    let planRun : TermElabM Expr := do
      let rule := if decimal then ``DecimalStarts.replay
        else if mixed then main.replayOrdered
        else if count == 0 then ``StaticFilledRuns.replay else ``StaticConstantRuns.replay
      return mkApp (← mkAppM rule #[filled]) walkFuel
    let ordinary : TermElabM Unit := do
      let proof ← if usePlan then do
          let start ← planRun
          if let some q := platform? evaluation cells then
            let .forallE _ premise _ _ ← inferType start | throwError "expected replay premise"
            let some (_, check, _) := premise.eq? | throwError "expected replay check"
            if check.isAppOfArity ``CellReplay.fromPlan 5 then
              let proof := mkAppN (mkConst ``CellReplay.fromPlan_of_both)
                (#[toExpr q] ++ check.getAppArgs ++ #[trueE, trueE])
              pure (mkApp start proof)
            else pure (mkApp start trueE)
          else pure (mkApp start trueE)
        else do
          -- Without ground statics we know the exact starting heap. Replay can
          -- inspect earlier results, including unboxed scalars and array elements.
          unless ground.isEmpty do
            throwError "the initializers read static objects, and no static plan fixes their addresses"
          let replay ← mkAppM ``FilledConstantRuns.replay #[filled]
          pure (mkApp3 replay (← mkEqRefl staticsE) walkFuel trueE)
      save proof s!"The {order} run in the source."
    -- Try the numeric replay only when a signed cast was recorded and the
    -- ordinary check failed. The two attempts share a single source budget.
    let evaluated := withSourceRun do
      if casts.isEmpty || regular.isNone then return ← ordinary
      attemptOr ordinary (limits := false) fun error => do
        stepFails (ns.str "source run of the initializers") error
        let args := applyReady (← Numbers.ready casts ready)
        -- The branches for big numbers call functions of the runtime with contracts of their own.
        Answers.widened (← Numbers.asked decimal) fun atWider =>
          numeric (args.map atWider) (atWider afterE) (atWider runsE) fun proof =>
            save proof s!"The {order} run with both branches of the signed conversions."
    -- The checked initializer refinements are valid for any terminating source runs.
    return ← FilledClaims.inScope {
      evaluated
      assumed := save filled s!"Assume the {order} terminate in the source."
      platform := if usePlan then targetReplay planRun else pure ()
      word := wordRun none }
  let evaluated : TermElabM Expr :=
    attemptOr (limits := false)
      (do
        let sources ← sourcesProof cells claims entries units staticsE withins
        let mut arguments := #[filled, sources]
        for _ in [0:2] do
          let proof ← mkAppM ``FilledCellRuns.evaluated arguments
          let .forallE _ type _ _ ← whnf (← inferType proof)
            | throwError "unexpected statement of {``FilledCellRuns.evaluated}"
          arguments := arguments.push (← mkDecideProof type)
        mkAppM ``FilledCellRuns.evaluated arguments)
      fun e => do
        stepFails (ns.str "evaluation of the once cells") e
        if !ground.isEmpty then
          -- Try the unrestricted proof first. An allocation may need a
          -- concrete next address before the kernel can follow a new pointer.
          let check (rule : Name) (doc : String) : TermElabM Expr := do
            let replay ← mkAppM rule #[filled, walkFuel]
            let goal ← ContractModule.binderAt (← inferType replay) #[]
            let proof ← forallBoundedTelescope goal (some 2) fun xs _ => mkLambdaFVars xs trueE
            let name := ns ++ `init.source
            discard <| hooks.addTheorem name goal proof doc
            return mkApp replay (← Answers.constE name)
          let unrestricted := check ``FilledCellRuns.replayFrom
            "The source initializers run from every starting state and table of ground values."
          let proof ← attemptOr unrestricted (limits := false) fun error => do
            stepFails (ns ++ `init.source) error
            check ``FilledCellRuns.replayGround
              "The source initializers run at every possible initial heap size and ground table."
          return proof
        -- A single kernel proof of the run serves both this claim and its
        -- specialization to caller graphs over the initialized heap.
        let name := ns ++ `init.source
        let check := mkApp2 (mkConst ``CellReplay.check) walkFuel unitsE
        discard <| hooks.addTheorem name (← mkEq check (mkConst ``Bool.true)) trueE
          "The sequence of source initializers runs from the empty heap."
        mkAppM ``FilledCellRuns.replay
          #[filled, ← mkEqRefl staticsE, walkFuel, ← Answers.constE name]
  let save (runs : Bool) (proof : Expr) : TermElabM Unit := do
    let claim ← instantiateMVars (← inferType proof)
    -- Without closures the claim has a name that gives its parts.
    let type := match regular with
      | some ⟨m, _, _, _, _, _, last⟩ => if m.use == .none then
          mkAppN (mkConst (if runs then ``CountedEvaluatedCellRuns else ``CountedFilledCellRuns))
            (claim.getAppArgs.pop ++ last)
        else claim
      | none => claim
    let stated := s!"{summary} (`{type.getAppFn.constName!.replacePrefix `CertiLean .anonymous}`)"
    let reached := s!"and the function refines from every memory reached from there by emitted closure \
      placements and constructor objects{placed}{codes}. {rest}"
    discard <| hooks.addTheorem (ns ++ `refines_initial_cells) type proof <|
      if runs then s!"{stated}: the initializers run in the source from the initial memory \
        of the program, one after another, by one evaluation of each body; they run in C and fill the \
        cells with the values that they return, {reached}"
      else s!"{stated}: for all terminating source runs of the initializers from the initial memory of \
        the program, one after another, they run in C and fill the cells with the values that they \
        return, {reached}"
  FilledClaims.inScope { evaluated := withSourceRun do save true (← evaluated), assumed := save false filled }

/-- Establish every store of an external-table reader before applying
its postcondition. A failure here leaves the already checked warm
statement available. No startup theorem is published without replay. -/
def startup (hooks : Module.Hooks) (context : Module.Context) (recording : Recording)
    (input : Expr) (root : StartupFile) : TermElabM Unit := do
  let reads := readsOf recording context.evaluation context.members
  if reads.isEmpty then return
  let (cells, scalars) ← match fillablePlan root.atCodes?.isSome recording context.evaluation
      context.members reads with
    | .ok pair => pure pair
    | .error why => throwError "{why}"
  -- Initialize imported modules before local publications. The kernel
  -- rechecks each dependency at its actual position in the resulting order.
  let cells ← if root.consume matches .publication _ then do
      let env ← getEnv
      let rank (u : CellModule) :=
        ((env.getModuleIdxFor? u.read.name).map (·.toNat)).getD env.header.moduleNames.size
      pure (inDependencyOrder (cells.toList.mergeSort fun a b => rank a ≤ rank b).toArray)
    else pure cells
  Answers.within hooks fun hooks => do
    let proofs ← prepareFilled hooks context recording root.ns input reads cells scalars true root
    proofs.evaluated

/-- Recheck the actual linked initializers under the storage invariant needed
by a later getter. Reuse the existing recording and its evaluation certificate. -/
def readableStartup (hooks : Module.Hooks) (context : Module.Context)
    (recording : Recording) (original ns : Name) : TermElabM Unit := do
  let { f, evaluation, members, .. } := context
  let reads := readsOf recording evaluation members
  -- Keep the same order of imported assignments as in the original replay.
  let env ← getEnv
  let moduleIndex (name : Name) :=
    ((env.getModuleIdxFor? name).map (·.toNat)).getD env.header.moduleNames.size
  let (cells, _) ← match fillable recording evaluation members reads moduleIndex with
    | .ok pair => pure pair
    | .error why => throwError "{why}"
  let bodies := bodiesOf (declarationsOf evaluation members)
  let externs := takesTables bodies || cells.any fun cell =>
    takesTables (bodiesOf (declarationsOf evaluation cell.members))
  let need := filledConfig evaluation externs true
  let some index := members.head? | throwError "no definition of {f}"
  let input ← addInput hooks context ns f index
  addAliases hooks ns f input
  Answers.within hooks fun hooks => do
    let main ← certifyModule (replayReader hooks original ns) context recording ns input
      need true externs (takesDefaults (declarationsOf evaluation members))
    let proofs ← prepareFilled hooks context recording ns input reads cells true externs
      main.startup (readable := true)
    proofs.evaluated

/-- The certificates of the module of `context` with the input `inputE` of its first definition,
by the recording `recording`: those of `certifyModule` and `f.certified.refines_reached`, the
claim from every reached memory with no premise on the arguments; when every parameter is an
object also `f.certified.refines_trees`, which builds the caller memory and the arguments from
argument trees (`EndToEnd.CountedTreeRuns`). A module that reads scalar fields has no claim from
argument trees, and its claim `refines_reached` asks that every scalar field is set;
`f.certified.refines_reached_complete` is the claim without this premise, from the memories where
each constructor object is placed with all its scalar fields. `f.certified.refines_built` covers
held heaps without byte writes, including caller arrays and strings (`addBuilt`). A module that reads closed terms has
the claim `HeaderRouteTablesModuleCallRefines` at every value of its once cells of their types,
and its reached form at the memories where the statics are placed and the cells filled. A module that
builds or applies closures has its reached form at the code maps of the program
(`HeaderRouteBuiltModuleCallRefines.reachedRuns`,
`HeaderRouteClosuresModuleCallRefines.reachedRuns`). A module that reads once cells, in each of these
forms, has also `f.certified.refines_initial_cells` after the initializers: by
`ContractCells.addCounted` when it has no closures and reads no scalar field, no initializer reads a cell or calls a
function with a contract and that takes them, else by `prepareFilled` when the route takes every initializer and the
initial memory holds every ground static (`fillable`), as steps of their own by `optional`: when no source run of the
initializers is proved, that step fails, and `ContractCells.addCounted` at the contracts of the initializers or else
the claim for every terminating run takes its place. A module that
reads closed terms and no once cell, in each of these forms, has also
`f.certified.refines_initial_statics`, the claim from the initial memory, which holds the static
objects of these terms (`StaticInitial.add`), as a step of its own by `optional` that adds nothing
when it fails. A function with scalar or small `Nat` or `Int` arguments and such a result, or one that returns
an argument, has also `f.certified.total` (`addTotal`), and `total` then has its scope, else the reason. A function
whose body the shape checker takes, such as `List.isEmpty`, has also `f.certified.refines_any_memory` and the claims
derived from it (`addAnyMemory`), which hold at any memory without the premises of `refines` on the whole heap.
Each claim at the tables of standard externs holds for every relation of answers
(`Answers.within`). It throws at the first node of the module that the route does not take. -/
def certify (hooks : Module.Hooks) (optional : String → TermElabM Unit → TermElabM Unit)
    (context : Module.Context) (recording : Recording) (inputE : Expr)
    (total : IO.Ref (Except String TotalScope)) : TermElabM Unit :=
    Answers.within hooks fun hooks => do
  let optional ← Answers.deferred optional
  let { f, evaluation, .. } := context
  let ns := context.recordE.constName!.modifyBase Name.getPrefix
  let programE := mkConst (ns ++ `program)
  let reads := readsOf recording evaluation context.members
  let tables := !reads.isEmpty
  let declarations := declarationsOf evaluation context.members
  let bodies := bodiesOf declarations
  let need := needsOf evaluation bodies
  let needE := needsExpr need
  let externs := takesTables bodies
  let smallTags := takesDefaults declarations
  let env ← getEnv
  let moduleIndex (name : Name) :=
    ((env.getModuleIdxFor? name).map (·.toNat)).getD env.header.moduleNames.size
  -- The initializers of the constants and the once cells.
  let filled := if reads.isEmpty then .ok (#[], false) else
    fillable recording evaluation context.members reads moduleIndex
  let root := certileanNamespace env f
  let direct? := if ns == root || ns == root ++ `again then
      some (optional "direct closure applications") else none
  let main ← certifyWithDirect direct? hooks context recording ns inputE need tables externs
    smallTags
  -- The claims below hold for every base runtime with the contracts that the module asks for.
  Answers.withRuntime programE main.externsE main.askedE fun runtime => do
  let main := { main with baseE := runtime.base }
  let optional ← Answers.deferred optional
  addTotal hooks optional context ns total
  optional "any memory" do addAnyMemory hooks context ns inputE
  if usesLinear bodies then
    if certified.callerHeaps.get (← getOptions) then
      optional "source graphs" do
        let claim ← Answers.constE (ns ++ `refines)
        let runs ← Answers.atRuntime claim
        let found := mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE
        let graph ← mkAppM ``LinearModuleCallRefinesOver.graphRuns #[runs, falseE, found]
        discard <| hooks.addTheorem (ns ++ `refines_graph) (← inferType graph) graph
          "The caller graph supplies every counted array header. The source step of a mark \
            requires a single-threaded count of one at the call."
    return
  -- The initial memory holds the static objects of the closed terms, of every kind.
  if !reads.statics.isEmpty && reads.cells.isEmpty then
    optional "initial statics" do
      StaticInitial.add hooks evaluation recording ns inputE reads.statics
  let refines := ns ++ `refines
  unless need.byteWrites do
    optional "held heaps" do addBuilt hooks refines tables
  -- That every run keeps the lock protocol, for a C file with lock calls and a module that passes the check.
  if let some lists := Locks.lists? (evaluation.definitions.map (·.declaration)) declarations
      (if main.use == .applies then partiallyApplied bodies else []) then
    optional "lock protocol" do
      let declarationsE := main.claim[0]!
      let closed := if tables || main.use.any then some #[main.staticsE, main.cellsE] else none
      Locks.add hooks ns lists declarationsE #[main.externsE, main.smallTagsE] closed
        (main.closures[1]?.getD (mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE)) main.closures[2]?
  if reads.cells.isEmpty && certified.callerHeaps.get (← getOptions) then
    optional "source graphs" do
      let env ← getEnv
      if (need.byteWrites || env.contains (ns ++ `refines_built)) &&
          (!tables || env.contains (ns ++ `refines_initial_statics)) then
        addGraph hooks ns inputE reads.statics
      else if tables && !need.byteWrites && env.contains (ns ++ `refines_built) &&
          !env.contains (ns ++ `static_plan) then
        addExternalGraph hooks evaluation recording ns inputE reads.statics context.members
  -- The claim with the cells stored at the values of their initializers, which run on their own. It has no form for
  -- closures, for reads of scalar fields and for initializers that read cells. With `contracts` an initializer
  -- may call functions with a contract.
  let use := closureUse bodies
  let closedCells (contracts : Bool) : TermElabM Unit := do
    if !tables || use.any || need.scalars then return
    if let .ok cells := closure recording evaluation reads.cells then
      if cells.any (!·.reads.cells.isEmpty) then return
    -- The strings of the statics whose pointer globals hold one, as the checks of the kernel read them.
    let items := (evaluation.fileUnit Config.lp64InlineClosure).items
    let strings := reads.statics.toList.filterMap fun (name, cName) =>
      match EmitC.ToClight.pointerGroundValue? items 1 cName with
      | some (.string data) => some (name, data)
      | _ => none
    discard <| ContractCells.addCounted hooks context reads.cells reads.statics strings inputE contracts
  let reachedSummary := s!"The claim `{refines}` holds from every memory reached from the initial \
    memory of the program by emitted closure placements and constructor objects"
  let forms := scalarForms need
  if use.any then
    let applies := use == .applies
    let premiseText := if applies then ", under the premise `RouteForeignClosuresAt` of the claim"
      else ", with no premise on the arguments"
    let cellsText := if tables then " where the statics are placed and the once cells are filled \
      with the values `value`" else ""
    for form in forms do
      let refinesE ← Answers.constE refines
      let (type, proof) ← forallBoundedTelescope (← inferType refinesE)
        (some (if tables then 2 else 0)) fun binders claim => do
          -- The arguments of the claim: 8 before the functions `built` of a module that applies
          -- closures.
          let stated := claim.getAppArgs
          let last := if applies then 9 else 8
          let (held, premise) := form.premise needE programE <|
            mkAppN (mkConst ``Closing.TablesWarm) #[main.membersE,
              mkApp (mkConst ``CertiLean.CompCert.V318.Concrete.CheckedProgram.input) programE,
              main.staticsE, main.cellsE, stated[6]!]
          let proof ← mkAppOptM (claim.getAppFn.constName! ++ `reachedRuns)
            ((stated.extract 0 8 ++ stated.extract last stated.size ++ #[held] ++
              stated.extract 8 last ++ #[premise, mkAppN refinesE binders, runtime.base, runtime.proof])
              |>.map some)
          return (← mkForallFVars binders (← instantiateMVars (← inferType proof)),
            ← mkLambdaFVars binders proof)
      discard <| hooks.addTheorem (form.name refines) type proof
        s!"{reachedSummary}{form.text}{cellsText}, {codesText} \
          (`EndToEnd.CountedStaticReachedRunsAt`){premiseText}: the counts and every part of the \
          tie hold there (`EndToEnd.ClosureStaticReached.routeTie`)."
  else if tables then
    for form in forms do
      let ref ← Answers.constE refines
      let (type, proof) ← forallBoundedTelescope (← inferType ref) (some 2)
        fun binders _ => do
          let refinesE ← Answers.atRuntime (mkAppN ref binders)
          let proof ← if form == .unread then
              mkAppOptM ``CountedStaticReachedRuns.of_route
                (#[needE, main.baseE, programE, main.idsE, main.membersE, main.staticsE,
                  main.cellsE, binders[0]!] ++ main.claim ++
                    #[main.externsE, main.smallTagsE, falseE, refinesE] |>.map some)
            else form.reachedRuns needE programE refinesE
          return (← mkForallFVars binders (← instantiateMVars (← inferType proof)),
            ← mkLambdaFVars binders proof)
      let reachedClaim := if form == .unread then ``CountedStaticReachedRuns
        else ``CountedStaticReachedRunsAt
      discard <| hooks.addTheorem (form.name refines) type proof
        s!"{reachedSummary}{form.text}, where the once cells are filled with the values `value` \
          (`EndToEnd.{reachedClaim.getString!}`), with no premise on the arguments: the counts, \
          the statics and every part of the tie hold there \
          (`EndToEnd.ClosureStaticReached.routeTie`)."
    closedCells (contracts := false)
  else
    let refinesE ← Answers.atRuntime (← Answers.constE refines)
    for form in forms do
      let reached ← if form == .unread then
          mkAppOptM ``CountedReachedRuns.of_route
            (#[needE, main.baseE, programE, main.idsE] ++ main.claim ++
              #[main.externsE, main.smallTagsE, falseE, refinesE] |>.map some)
        else
          form.reachedRuns needE programE
            (← mkAppM ``RouteModuleCallRefinesOver.warm #[refinesE])
      let (reachedClaim, tie) := if form == .unread then
          (``CountedReachedRuns, ``ClosureEntryReached.routeTie)
        else (``CountedStaticReachedRunsAt, ``ClosureStaticReached.routeTie)
      discard <| hooks.addTheorem (form.name refines)
        (← instantiateMVars (← inferType reached)) reached
        s!"{reachedSummary}{form.text} (`EndToEnd.{reachedClaim.getString!}`), with no premise on \
          the arguments: the counts and every part of the tie hold there \
          (`{tie.replacePrefix `CertiLean .anonymous}`)."
    -- When every parameter is an object, also the claim that builds the caller memory itself. The
    -- constructor objects of its argument trees have the scalar fields zero, so it says nothing
    -- about a body that reads one.
    unless need.scalars do
      discard <| Counted.addTrees hooks (refines.appendAfter "_reached")
        (mkApp (mkConst ``Closing.Input.emptyInitialWorld) inputE) ``CountedReachedRuns.treeRuns
  -- The claim after the direct assignments and the once cells.
  if reads.isEmpty then return
  let initialized : TermElabM Bool := return (← getEnv).contains (ns ++ `refines_initial_cells)
  let storedGraph : TermElabM Unit := do
    if (← initialized) && certified.callerHeaps.get (← getOptions) && !reads.cells.isEmpty then
      optional "graphs after cell stores" do
        if (← Assumed.unresolved f) != .something then addStoredGraph hooks ns
  if ← initialized then return ← storedGraph
  -- The next choice after the claim about the runs of the initializers one after another, which says more.
  let closedAtContracts : TermElabM Unit := do
    optional "initializers at the contracts" do closedCells (contracts := true)
  let (cells, scalars) ← match filled with
    | .ok modules => pure modules
    | .error reason =>
      noteDropped (ns ++ `refines_initial_cells) reason
      closedAtContracts
      if !(← initialized) && certified.callerHeaps.get (← getOptions) &&
          !reads.cells.isEmpty && !need.byteWrites then
        if let some key := suppliedSlot? evaluation recording reads.statics then
          let own := { reads with statics := reads.statics.filter (·.1 != key.1) }
          if let .ok (cells, scalars) := fillable recording evaluation context.members own moduleIndex then
            let linked ← IO.mkRef (none : Option FilledClaims)
            optional "linked initializer calls" do
              unless (← getEnv).contains (ns ++ `refines_built) do return
              let tables := externs || cells.any fun cell =>
                takesTables (bodiesOf (declarationsOf evaluation cell.members))
              let attempts ← prepareFilled hooks context recording ns inputE own cells scalars tables
                main.startup (some key)
              linked.set (some attempts)
            optional "linked initializer replay" do
              if let some attempts ← linked.get then attempts.evaluated
      return ← storedGraph
  if cells.isEmpty then return
  -- The first step checks the C functions and stores, the second the source
  -- executions. The third takes the place of the second when that fails, and the
  -- report still names what is missing. Forward.checkMembers audits each step and
  -- keeps the shared limit of a linked retry across all of them.
  let claims ← IO.mkRef ({ evaluated := pure () } : FilledClaims)
  optional "filled cells" do
    -- Every store is required for the source replay. A separate reserve for
    -- that replay is wasted when the stores stop early. Both steps still
    -- share the original limit, including the limit of a linked retry.
    inShort "the kernel rejects a proof about the C code of the initializers or their stores" do
      -- The module and all initializers run in one base runtime, with the contracts that any of them asks for.
      -- Each has the bound on the tags of a `cases` only when a body of its own has a default arm.
      let useTables := externs || cells.any fun cell =>
        takesTables (bodiesOf (declarationsOf evaluation cell.members))
      let full := filledConfig evaluation useTables scalars
      -- Recheck the reader only if its runtime or storage layout must change.
      -- The kernel checks the projection of the initialized heap.
      let reader ← if externs == useTables && need.scalars == scalars &&
          full.storesFor need && (need.closures || cells.any (·.read.direct) ||
            !staticCodes evaluation recording reads cells) &&
          !cells.any (fun c =>
            (closureUse (bodiesOf (declarationsOf evaluation c.members))).any) then
          pure main
        else do
          let some index := context.members.head? | throwError "no definition of {f}"
          let scope := certificateChild (ns ++ `initAt) f ++ `certified
          let again ← addInput hooks context scope f index
          addAliases hooks scope f again
          certifyModule (replayReader hooks ns scope) context recording scope again full true
            useTables smallTags
      claims.set (← prepareFilled hooks context recording ns inputE reads cells scalars useTables reader.startup)
  optional "initializer source runs" do (← claims.get).evaluated
  -- Evaluating initializers does not by itself prove the call after later
  -- placements and stores. Keep both claims when a module reads once cells.
  let evaluated ← initialized
  if !evaluated || !reads.cells.isEmpty then closedAtContracts
  if !evaluated && (← initialized) then return ← storedGraph
  -- A platform-specific replay supplements the general claim. Its failure
  -- must leave the proof for arbitrary terminating source runs available.
  optional "LP64 initializer source runs" do
    unless ← initialized do (← claims.get).platform
  optional "target word initializers" do
    unless ← initialized do (← claims.get).word
  optional "claim for terminating initializers" do
    unless ← initialized do (← claims.get).assumed

  if certified.callerHeaps.get (← getOptions) then
    let graph (word : Bool) : TermElabM Unit := do
      let env ← getEnv
      let some (initial, target) := graphInitial? env ns word | return
      -- Polymorphic arguments may contain arrays. A graph states exactly which
      -- heaps it covers. The report checks its argument domain before selecting it.
      if (← Assumed.unresolved f) == .something then return
      let type := Answers.opened initial.type
      let type := if target then type.getForallBody else type
      if builderGraphs.any (type.isAppOf ·.1) &&
          type.appFn!.appArg!.appArg!.isConstOf ``Bool.false then
        let atInit := certificateChild (ns ++ `initAt) f ++ `certified.refines
        let source := if env.contains atInit then atInit else ns ++ `refines
        unless env.contains (source.appendAfter "_built") do addBuilt hooks source true
      addCellGraph hooks ns f word
    optional "graphs after initialization" (graph false)
    if (initializerCall? evaluation cells CellReplay.SizeWord.supports).isSome then
      optional "graphs after word initialization" (graph true)

/-- A second body checker can accept the same selected definitions
without evaluating the recording or discovering its members twice. -/
def untakenUnless (f : Name) (recording : Recording) (roots : List Name)
    (alternative : Evaluation → List Nat → Bool) : Option String :=
  match evaluate Config.lp64InlineClosure recording with
  | .ok evaluation =>
    match selectedMembers f evaluation roots [] with
    | .error reason => some reason
    | .ok members => match checkModule recording evaluation members with
      | .ok _ => none
      | .error reason => if alternative evaluation members then none else some reason
  | .error _ => some s!"the module of {f} has no evaluation at the inline-closure header"

/-- Why the route does not take `f` with the requested members `roots` at its recording
(`candidate`), at the inline-closure header; none when it may take `f`. -/
def untaken? (f : Name) (recording : Recording) (roots : List Name := []) : Option String :=
  untakenUnless f recording roots fun _ _ => false

/-- Whether the route may take `f` at its recording with at least one direct or once
initializer (`fillable`). -/
def fills (f : Name) (recording : Recording) : Bool :=
  (do
    let evaluation ← (evaluate Config.lp64InlineClosure recording).toOption
    let members ← (candidate f recording evaluation).toOption
    let reads := readsOf recording evaluation members
    guard !reads.isEmpty
    let (units, _) ← (fillable recording evaluation members reads).toOption
    guard !units.isEmpty : Option Unit).isSome

/-- Count the nodes at the root once, independently of its proof route. -/
def rootNodes (evaluation : Evaluation) (members : List Nat) : Nat :=
  ((members.head?.bind (evaluation.definitions[·]?)).map fun definition =>
    match definition.declaration.value with
    | .code code => code.size
    | .extern _ => 0).getD 0

/-- Generate the selected counted proof and schedule additional checked
claims under the same audit and resource limit. -/
def buildSelectedWith
    (extra : Module.Hooks → (String → TermElabM Unit → TermElabM Unit) → Module.Context →
      Name → Recording → Expr → TermElabM Unit)
    (f ns : Name) (recording : Recording) (evaluation : Evaluation)
    (members : List Nat) : DecisionM Certified := do
  let nodes := rootNodes evaluation members
  -- `addTotal` sets it for every module that `certify` takes.
  let total ← IO.mkRef (.error "no termination claim was tried" : Except String TotalScope)
  let (axioms, kernelHeartbeats, costs) ←
    Forward.checkMembers f ns "G (counted route)" evaluation members
      (fun hooks optional context input => do
        certify hooks optional context recording input total
        extra hooks optional context ns recording input)
      (words := let bodies := bodiesOf (evaluation.definitions.map (·.declaration))
        callsWords bodies || bodies.any NumberInit.Literal.accepts)
  -- With closed terms, the claim at a memory where they are placed and filled, when it is stated.
  let (env, scope) := (← getEnv, ← total.get)
  let stated? (name : Name) := if env.contains (ns ++ name) then some (ns ++ name) else none
  let total? := stated? `total
  let reason := match scope with
    | .error reason => reason
    | .ok _ => s!"the proof of {ns ++ `total} did not pass its audit or stopped at its limit"
  return {
    fragment := "contract", returns? := none,
    refines := (stated? `refines_initial_cells).getD (ns ++ `refines),
    total?, returnsValue? := stated? `returnsValue, returnsAtCalls? := stated? `returnsAtCalls
    totalScope? := if total?.isSome then scope.toOption else none
    totalReason? := if total?.isSome then none else
      some s!"the counted route states no total; {reason}"
    axioms, kernelHeartbeats, nodes, costs }

/-- Produce the counted claims for a selected set of definitions. The
caller can reuse its evaluation and member discovery. -/
def buildSelected (f ns : Name) (recording : Recording) (evaluation : Evaluation)
    (members : List Nat) : DecisionM Certified :=
  buildSelectedWith (fun _ _ _ _ _ _ => pure ()) f ns recording evaluation members

/-- Check the counted route in the namespace of the supplied recording. A reader
and a supplemental proof of its initializers can use different header settings. -/
def buildAt (f ns : Name) (recording : Recording) (roots : List Name) : DecisionM Certified := do
  let .ok evaluation := evaluate Config.lp64InlineClosure recording
    | reject "K (kernel evaluation)" "the counted route: the evaluation at the inline-closure \
        header fails"
  let members ← match candidate f recording evaluation roots with
    | .ok members => pure members
    | .error reason => reject "S (selection)" s!"the counted route: {reason}"
  buildSelected f ns recording evaluation members

/-- Check `f` and every definition reached from it or `roots` at the inline-closure header. -/
def build (f : Name) (recording : Recording) (roots : List Name := []) : DecisionM Certified := do
  buildAt f (certileanNamespace (← getEnv) f) recording roots

end CertiLean.Tactic.Certify.CountedRoute
