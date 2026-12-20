/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CoveredWarm
import CertiLean.EndToEnd.Closing.ReadReached
import CertiLean.Simulation.Concrete.Body.StaticsRun
import CertiLean.Tactic.Certify.CoveredRoute
import CertiLean.Tactic.Certify.Once
import CertiLean.Tactic.Certify.Statics

/-!
# The covered route after reads of ground statics, in certify

`certify?` is the covered route of `certilean` for a module whose bodies begin with reads of
ground statics or once cells and go on with nodes of the covered check (`takes`): `let x := c` of a
closed constant `c` with no parameter whose global holds a pointer to its value (`Statics.static?`
at an object type: a simple ground declaration, whose global points to its static object, or an
ordinary constant, also of another unit), or, for owned reads, of a closed term `c` read from its
once cell (`Once.onceRead?`). It adds the input of every member
(`Module.addMembers`) and the theorem that the function has a counted signature with the claim of
its kind for every map of values of the tables, from `Closing.Input.exists_readModule` at the call
table of the members over `Closing.moduleFunctions` with the ground statics that the bodies read,
the once targets of the closed terms that they read (`Once.targetE`), the profile
`BodyProfile.headerWarm` of the first input's certificate and one kernel evaluation of `checkReads`
per member. Two kinds:

* borrowed reads (`checkCoveredReads`), when the bodies use a read local only where a borrowed
  local may stand: the claim `CoveredEntryRefinesWarmFrom`, from the image of the arguments after
  every caller state whose objects are uncounted (static strings included), at every caller
  world;
* owned reads (`checkPersistentReads`), else: a read local may also be passed to a call or
  returned, and the claim `ReadCallRefines true` holds at every closed call from a source state
  where the value of each ground static and of each once cell is persistent and no unboxed scalar.

Both claims have the premise `Closing.TablesWarm`: the caller's memory holds the value of each
ground static at its global and of each once cell in its warm cell. The borrowed one also has that
every object of the caller's state is uncounted.
With owned reads it also adds the claim from the memories reached from an initial world with
statics (`addReached`): `ReadCallReached true`, where the caller's memory is related to the source
state with its counts and valid reserved blocks (`ReadCallRefines.staticReached`).

It covers every module whose bodies pass `readsTaken` of one kind, have costs and read a ground
static or, with owned reads, a once cell; the certify verdict takes it at the inline-closure header
where the covered route (`CoveredRoute.takes`) does not, since `CoveredRoute.nodesTaken` takes no
read, and takes the owned kind only after every other route rejects the body, so that a body that
another route certifies, such as the ground route or the once route, keeps that route's claim.
That order is a priority of the verdict, not a bound of the claim of either kind. A `cases` on a
read local and a projection of a read passed on without an `inc` are outside it.
-/

open Lean Lean.Meta Lean.Elab Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd CertiLean.EmitC

namespace CertiLean.Tactic.Certify.CoveredReadRoute

/-- Whether a `let` reads a ground static by the function table `functions`: an application with
no argument of a name that `Statics.static?` gives at an object type, as
`BodyModule.checkGroundRead` asks. -/
def groundRead (functions : Resolve.FunctionTable) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      Direct.isObjectType declaration.type &&
        (Statics.static? functions name arguments declaration.type).isSome
  | _ => false

/-- Whether a body passes one of the locals `reads` or a projection of one of `reads` or of the
owned locals `owned` to a full application or a constructor, returns it or cases on it before an
`inc` that is not persistent, or cases on one of `owned`, which `checkCoveredBody` does not take:
the arguments of its calls and the fields of its constructors are consumed owned locals, its
returns are owned locals, a borrowed read local or a projection is owned only after such an `inc`
(the `inc` of a read local is persistent: it owns nothing), and its `cases` are on `UInt8` locals.
The covered route asks it with the read locals borrowed (`passes [] reads`), the persistent kind
with them owned (`passes reads []`). -/
partial def passes (owned reads : List FVarId) : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .fap _ arguments | .ctor _ arguments => arguments.any fun
            | .fvar id => reads.contains id
            | _ => false
        | _ => false) ||
        passes owned (match declaration.value with
          | .oproj _ id =>
              if reads.contains id || owned.contains id then declaration.fvarId :: reads else reads
          | _ => reads) next
  | .inc id _ _ persistent next =>
      passes owned (if persistent then reads else reads.erase id) next
  | .dec _ _ _ _ _ next => passes owned reads next
  | .cases cases =>
      reads.contains cases.discr || owned.contains cases.discr ||
        cases.alts.any fun alternative => passes owned reads alternative.getCode
  | .return id => reads.contains id
  | _ => false

/-- Whether `checkReads persistent` reads a body, without the types and the owned locals: `let`s of
`groundRead` and, when `persistent`, of a once read (`Once.onceRead?`) of an object cell (no
`Once.scalarKind?`: the claim asks that no value of a cell be an unboxed scalar) at its head,
when `persistent` also projections of a read local (borrowed, `projections`), projections of
other locals, calls with arguments of members (`members`) on locals that are not borrowed
projections, unboxed scalar literals of a local with no object type, `Nat` literals below
`UInt32.size` of a local with an object type, boxed scalars (`boxedScalarLet`), constructors with
fields or scalar data of locals that are not borrowed projections, increments (a projection with a
nonpersistent increment is no longer borrowed) and the stores `sset` and `uset` between the reads,
then
a body that `CoveredRoute.nodesTaken` takes and that does not pass a read local (borrowed, or owned
when `persistent`) or a projection of one to a call, return it or case on it (`passes`), the locals
read before being `reads`. -/
def readsTaken (persistent : Bool) (functions : Resolve.FunctionTable) (members : Name → Bool) :
    List FVarId → List FVarId → Code .impure → Bool
  | reads, projections, .let declaration next =>
      if groundRead functions declaration ||
          persistent && (Once.onceRead? functions (.let declaration next)).any
            fun read => (Once.scalarKind? read.once).isNone then
        readsTaken persistent functions members (declaration.fvarId :: reads) projections next
      else if persistent && (match declaration.value with
          | .oproj _ id => reads.contains id
          | _ => false) then
        readsTaken persistent functions members reads (declaration.fvarId :: projections) next
      else if persistent && (match declaration.value with
          | .oproj _ _ => true
          | .fap name arguments =>
              !arguments.isEmpty && members name &&
                arguments.all fun | .fvar id => !projections.contains id | _ => false
          | _ => false) then
        readsTaken persistent functions members reads projections next
      else if persistent && (match declaration.value with
          | .lit (.uint8 _) | .lit (.uint16 _) | .lit (.uint32 _) | .lit (.uint64 _)
          | .lit (.usize _) => !Direct.isObjectType declaration.type
          | .lit (.nat n) => decide (n < UInt32.size) && Direct.isObjectType declaration.type
          | .erased => boxedScalarLet declaration
          | .ctor info arguments =>
              boxedScalarLet declaration ||
                !(info.size == 0 && info.usize == 0 && info.ssize == 0) &&
                  arguments.all fun | .fvar id => !projections.contains id | _ => false
          | _ => false) then
        readsTaken persistent functions members reads projections next
      else rest reads projections (.let declaration next)
  | reads, projections, .inc id count check persistentInc next =>
      if persistent then
        readsTaken persistent functions members reads
          (if persistentInc then projections else projections.erase id) next
      else rest reads projections (.inc id count check persistentInc next)
  | reads, projections, .sset objectId wordIndex offset valueId type next =>
      if persistent then readsTaken persistent functions members reads projections next
      else rest reads projections (.sset objectId wordIndex offset valueId type next)
  | reads, projections, .uset objectId index valueId next =>
      if persistent then readsTaken persistent functions members reads projections next
      else rest reads projections (.uset objectId index valueId next)
  | reads, projections, code => rest reads projections code
where
  /-- The body after the reads: `CoveredRoute.nodesTaken` takes it and it does not pass a read
  local or a projection of one to a call, return it or case on it (`passes`). -/
  rest (reads projections : List FVarId) (code : Code .impure) : Bool :=
    CoveredRoute.nodesTaken members code &&
      !(bif persistent then passes reads projections code else passes [] reads code)

/-- The ground statics that the bodies `bodies` read, in the order of their first read
(`Statics.staticReads`). -/
def statics (functions : Resolve.FunctionTable) (bodies : List (Name × Code .impure)) :
    Array (Name × String) :=
  bodies.foldl (fun found (_, code) => Statics.staticReads functions code found) #[]

/-- The once reads of the bodies `bodies` (`Once.codeReads`), the first read of each closed term,
in order. -/
def onceReads (functions : Resolve.FunctionTable) (bodies : List (Name × Code .impure)) :
    List Once.Read :=
  bodies.foldl (fun reads (_, code) => (Once.codeReads functions code).foldl
    (fun reads read => if reads.any (·.name == read.name) then reads else reads ++ [read]) reads) []

/-- Whether certify takes the definition `index` of `evaluation` by the covered route after
reads of the kind `persistent`: the bodies of its module (`CoveredRoute.bodies?`) pass
`readsTaken persistent` at calls of members, have costs (`CoveredRoute.moduleCosts?`) and they read a
ground static or, when `persistent`, a once cell. -/
def takesAt (persistent : Bool) (evaluation : Evaluation) (index : Nat) : Bool :=
  match CoveredRoute.bodies? evaluation index with
  | some bodies =>
      bodies.all (fun (_, code) =>
          readsTaken persistent evaluation.functions (fun name => bodies.any (·.1 == name)) [] []
            code) &&
        (CoveredRoute.moduleCosts? bodies).isSome &&
        (!(statics evaluation.functions bodies).isEmpty ||
          persistent && !(onceReads evaluation.functions bodies).isEmpty)
  | none => false

/-- Whether certify takes the definition `index` of `evaluation` by the covered route after reads
of either kind (`takesAt`). -/
def takes (evaluation : Evaluation) (index : Nat) : Bool :=
  takesAt false evaluation index || takesAt true evaluation index

/-- The premise of the claim of the kind `persistent`, as the report states it: with borrowed
reads `CoveredRoute.premise` (`ImageUnshared` of the arguments placed by a heap image), with owned
reads the premises of `ReadCallRefines true` at every caller source state (`CoveredCallAbove`);
for both, the caller's memory holds the value of each ground static at its global
(`Closing.TablesWarm`). -/
def premise (persistent : Bool) : String :=
  let warm := "the caller's memory holds the value of each ground static that the bodies read at \
    its global (TablesWarm)"
  bif persistent then
    s!"at every caller source state where the value of each ground static and of each once cell \
      that the bodies read is persistent and no unboxed scalar, the owned arguments and a frame \
      have the ownership invariant Entry, the children of every object are present, the heap is a \
      cascade heap, every heap argument is allocated, the parameters have their types and the m_rc \
      word of every object encodes its count (CountsReady); {warm}; the claim is about one thread: \
      the semantics has no interleaving"
  else s!"{CoveredRoute.premise}; {warm}; every object of the caller's state is uncounted"

/-- The statement and the proof of the claim of the kind `persistent` of the first of the inputs
`members`, as terms: `members` are the module's inputs (constants, the claimed one first),
`callees` the generated callees of their readinesses, `table` the call table (a
`BodyModule (input.headerProgram inline) (Closing.moduleFunctions members)` with ground statics
and once targets),
`costs` a term of type `Name → Nat`, `fuels` and `budgets` per member the fuel and budget of
`checkReads persistent`, and `cost` the claimed cost. The statement: for every map `value` of
values of the IR types of the cells of `table`, a counted signature with the declaration, the
Clight function and cost `cost` at which the claim holds at `Closing.TablesWarm`: with borrowed
reads `CoveredEntryRefinesWarmFrom` (from the image of the arguments after every caller state
whose objects are uncounted, at every caller world), with
owned reads `ReadCallRefines true` at the ground statics and the slots of the once cells (every
closed call from a source state where the values of the ground statics and of the once cells are
persistent and no unboxed scalars). The proof is `Closing.Input.exists_readModule` at the profile
`BodyProfile.headerWarm` of the first input's certificate, then
`CoveredReadModule.coveredEntryRefinesWarmFrom` or `ReadModule.callRefines`: per member its
generated
callee with three equations (`rfl` and `Closing.moduleFunctions_of_mem`), one kernel evaluation of
`checkReads persistent` and one of the budget bound (`validate_rfl`); per member its context by one
kernel check (`validate_rfl`); the names, the modeled externs, the parameters and the tables apart
decided by the kernel; the cost by one kernel evaluation of `costs`. -/
def refinesTerms (persistent : Bool) (inline : Ident) (members callees : Array Ident)
    (table costs : Term) (fuels budgets : Array Nat) (cost : Nat) : MacroM (Term × Term) := do
  let input := members[0]!
  let list ← `([$members,*])
  let declarations ← `(List.map Closing.Input.declaration $list)
  let nodup := mkIdent `nodup
  let value := mkIdent `value
  let mut proofs : Array Term := #[]
  let mut contexts : Array Term := #[]
  for i in [0:members.size] do
    let mut mem ← `(List.Mem.head _)
    for _ in [0:i] do mem ← `(List.Mem.tail _ $mem)
    proofs := proofs.push (← `(⟨$(callees[i]!) _ _, rfl, rfl,
      (Closing.moduleFunctions_of_mem $nodup $mem).trans rfl, $(quote fuels[i]!),
      $(quote budgets[i]!), Nat.le_of_ble_eq_true (by validate_rfl), by validate_rfl⟩))
    contexts := contexts.push (← `(by validate_rfl))
  let fold (items : Array Term) : MacroM Term := do
    items.foldrM (fun proof rest => `(List.forall_mem_cons.mpr ⟨$proof, $rest⟩))
      (← `(List.forall_mem_nil _))
  let calleesProof ← fold proofs
  let contextsProof ← fold contexts
  let stored ← `(Closing.tablesStored ($table).statics ($table).cells $value)
  let warm ← `(Closing.TablesWarm $list (($input).headerProgram $inline).input ($table).statics
    ($table).cells $value)
  let primitives ← `((Source.Model.prims.withWarmCells $stored).withPartialApply
    (GlobalInfo.ofDecls $declarations))
  let claim ← if persistent then
      `(ReadCallRefines true $warm Program.GeneratedMainInlineHeader.identifiers.projection
        $primitives $declarations
        (($table).statics ++ ($table).cells.map fun entry => (entry.1, entry.2.2.1)) $value
        ($input).declaration.name signature)
    else
      `(CoveredEntryRefinesWarmFrom $warm Program.GeneratedMainInlineHeader.identifiers.projection
        $primitives $declarations ($input).declaration.name signature)
  let kind := quote persistent
  let type ← `(∀ $value : Name → SourceValue,
      (∀ entry ∈ ($table).cells, GeneratedValueType ($value entry.1) entry.2.1) →
      ∃ signature : CountedSignature
          ($input).programCertificate (($input).headerProgram $inline)
          (($input).headerRuntime $inline),
        signature.callee.declaration = ($input).declaration ∧
          signature.callee.lowered.function = ($input).function ∧
          signature.cost = $(quote cost) ∧ $claim)
  let refines ← if persistent then `(ReadModule.callRefines module.1 named.1)
    else `(CoveredReadModule.coveredEntryRefinesWarmFrom module.1.covered named.1)
  let proof ← `(by
    intro $value valueTyped
    have $nodup : (List.map (·.declaration.name) $list).Nodup := by decide +kernel
    exact (Closing.Input.exists_readModule $kind $input $inline (members := $list) $table $value
        (BodyProfile.headerWarm ($input).programCertificate []
          (($input).inlineHeader_build_eq $inline)
          (GlobalInfo.ofDecls $declarations) $stored) $costs $calleesProof $contextsProof
        (by decide +kernel) $nodup (by decide +kernel) valueTyped (by decide +kernel)).elim
      fun _ module => (module.2 $input (List.Mem.head _)).elim fun signature named =>
        ⟨signature, named.2.1, named.2.2.1, named.2.2.2.trans (by validate_rfl), $refines⟩)
  return (type, proof)

/-- The claim of owned reads `refines` from the memories reached from an initial world with
statics, named after it as `refines_reached`: its statement `type` with `ReadCallReached` in place
of `ReadCallRefines`, proved under the value map and its typing by `ReadCallRefines.staticReached`
at the counted signature of `refines`; the name and the kernel's heartbeats. `none`, with the
environment and the messages restored, when the claim does not elaborate or the kernel rejects
it, also at a resource limit: `refines` stays the claim. -/
def addReached? (hooks : Module.Hooks) (refines : Name) (type : Expr) :
    TermElabM (Option (Name × Nat)) := do
  let name := refines.appendAfter "_reached"
  let env ← getEnv
  let messages := (← getThe Core.State).messages
  tryCatchRuntimeEx (do
    if env.contains name then
      throwError "covered: {name} exists already"
    let reachedType := type.replace fun
      | .const ``ReadCallRefines levels => some (.const ``ReadCallReached levels)
      | _ => none
    let refinesId := mkIdent (`_root_ ++ refines)
    let value ← Term.withoutErrToSorry do
      let value ← Term.elabTermEnsuringType (← `(fun value typed =>
          ($refinesId value typed).elim fun signature claim =>
            ⟨signature, claim.1, claim.2.1, claim.2.2.1,
              ReadCallRefines.staticReached claim.2.2.2⟩)) reachedType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars value
    if value.hasMVar || value.hasSorry then
      throwError "covered: the reached claim of {refines} has holes"
    let heartbeats ← hooks.addTheorem name reachedType value
      s!"The claim of owned reads `{refines}` holds from every memory reached from an initial \
        world with statics by emitted closure placements, constructor objects and stores into the \
        reserved blocks (`ReadCallReached true`, by `ReadCallRefines.staticReached`): every such \
        memory is related to its source state, has the counts and holds the reserved blocks as \
        valid blocks (`EndToEnd.ClosureStaticReached.ready`, \
        `EndToEnd.ClosureStaticReached.countsReady`), so the counted call keeps only the caller \
        premise of `{refines}` on the memory. From any other memory the claim is `{refines}`, \
        under `CountsReady` at the entry headroom."
    return some (name, heartbeats))
    fun _ => do
      setEnv env
      modifyThe Core.State fun state => { state with messages }
      return none

/-- The covered route after reads for `context.f` (`takes`), with borrowed reads when
`takesAt false` takes the bodies and else with owned reads: `f.certified.inline_closure`, the
inputs and line readinesses of the other members (`Module.addMembers` with the inline-closure
header), and `refinesName`, the claim of `refinesTerms` of that kind at the call table with one
target per member over `Closing.moduleFunctions`, the ground statics of the bodies (`statics`,
`Statics.staticsExpr`) and, with owned reads, the once targets of their once reads (`onceReads`,
`Once.targetE` carried to the header program by `OnceTarget.cast` at
`Closing.Input.program_eq_headerProgram`), the costs `CoveredRoute.moduleCosts?` and per member the
`CoveredRoute.fuel` and `CoveredRoute.budget` of its body. `none`, with the environment and the
messages restored, when the route does not take the bodies, a member is not of the line route or
the kernel rejects a check, also at a resource limit. With owned reads, also the claim from the
memories reached from an initial world with statics (`addReached?`), when it is proved. -/
def certify? (hooks : Module.Hooks) (context : Module.Context) (refinesName : Name) :
    TermElabM (Option CoveredRoute.Outcome) := do
  let some index := context.members.head? | return none
  let some bodies := CoveredRoute.bodies? context.evaluation index | return none
  let some costs := CoveredRoute.moduleCosts? bodies | return none
  unless takes context.evaluation index && bodies.length == context.members.length do
    return none
  let persistent := !takesAt false context.evaluation index
  let env ← getEnv
  let messages := (← getThe Core.State).messages
  tryCatchRuntimeEx (do
    let ns := certileanNamespace (← getEnv) context.f
    let inputE := mkConst (ns ++ `input)
    let inlineName := ns ++ `inline_closure
    let inlineHeartbeats ← hooks.addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{context.f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let (others, memberCosts) ← Module.addMembers hooks context true
    let members : Array Module.Member :=
      #[{ name := bodies.head!.1, input := inputE, ready := mkConst (ns ++ `ready),
          bodyReady := .anonymous }] ++ others
    let membersE ← mkListLit (mkConst ``Closing.Input) (members.toList.map (·.input))
    let programE := mkApp2 (mkConst ``Closing.Input.headerProgram) inputE (mkConst inlineName)
    let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
      ((← Module.memberTargets members functionsE namesNodupE) programE)
    let sameE := mkApp2 (mkConst ``Closing.Input.program_eq_headerProgram) inputE
      (mkConst inlineName)
    let oncesE ← mkListLit (mkApp (mkConst ``OnceTarget) programE)
      (← (if persistent then onceReads context.evaluation.functions bodies else []).mapM
        fun read => do mkAppM ``OnceTarget.cast #[sameE, ← Once.targetE inputE read])
    let tableE := mkAppN (mkConst ``BodyModule.mk) #[programE, functionsE, targetsE,
      ← Statics.staticsExpr (statics context.evaluation.functions bodies), oncesE]
    let ident (name : Name) : Ident := mkIdent (`_root_ ++ name)
    let entries ← bodies.toArray.mapM fun (name, _) =>
      `(($(quote name), $(quote (costs name))))
    let costsStx ← `(fun name => (List.lookup name [$entries,*]).getD 0)
    let (typeStx, valueStx) ← liftMacroM <| refinesTerms persistent (ident inlineName)
      (members.map (ident ·.input.constName!))
      (members.map (ident <| ·.ready.constName! ++ `callee))
      (← Term.exprToSyntax tableE) costsStx (bodies.toArray.map (CoveredRoute.fuel ·.2))
      (bodies.toArray.map (CoveredRoute.budget costs ·.2)) (costs bodies.head!.1)
    let (type, value) ← Term.withoutErrToSorry do
      let type ← Term.elabType typeStx
      let value ← Term.elabTermEnsuringType valueStx type
      Term.synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars type, ← instantiateMVars value)
    if type.hasMVar || value.hasMVar || value.hasSorry then
      throwError "covered: the claim of {context.f} has holes"
    let heartbeats ← hooks.addTheorem refinesName type value
      s!"The Clight function `{ns ++ `function}` of the program of the C file of `{context.f}` \
        checked against the inline-closure header refines the impure LCNF body of `{context.f}`, \
        which begins with reads of ground statics, in the module of the declarations of its \
        members `{ns ++ `callee}`s: for every map of values of the tables, a counted signature \
        with the declaration, the Clight function and cost {costs bodies.head!.1} at which \
        `{if persistent then "ReadCallRefines true" else "CoveredEntryRefinesWarmFrom"}` holds \
        (claim level 1, from `Closing.Input.exists_readModule {persistent}`, one kernel \
        evaluation of `checkReads {persistent}` per member), with the premise \
        {premise persistent}."
    let reached ← if persistent then addReached? hooks refinesName type else pure none
    return some { cost := costs bodies.head!.1,
                  theorems := #[(inlineName, inlineHeartbeats)] ++ memberCosts ++
                    #[(refinesName, heartbeats)] ++ reached.toArray,
                  premise := premise persistent })
    fun _ => do
      setEnv env
      modifyThe Core.State fun state => { state with messages }
      return none

end CertiLean.Tactic.Certify.CoveredReadRoute
