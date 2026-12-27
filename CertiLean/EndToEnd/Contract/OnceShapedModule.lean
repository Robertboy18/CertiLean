/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.OnceModule
public import CertiLean.Contract.OnceShapedTails
public import CertiLean.EndToEnd.Contract.HeaderWarmShaped
public import CertiLean.Simulation.Concrete.Body.Scalar.FreeRun
public import CertiLean.Simulation.Concrete.Jump.ShapedCallsRun

/-!
# The contract module route with once reads and shaped members

The claim of a module whose members read once cells and whose bodies are certified by the counted
shaped validator: every member refines its body under the closed calls of the module and the
contracts over the warm cells, from arguments of the parameter shapes of the member in a heap
below its frontier. The members may case on objects, at the claims of their shapes.

It is the module knot on shaped arguments at the tie of the
framed ghost of every entry world and entry heap, over the primitives that read the stored values
of the cells. A member may instead call itself in tail position when its body calls no other
member of the module: it is then certified alone, at a function map without its own name, by the
counted shaped validator with self tail calls (`closedCallRunShapedTailsAtWarm_of_ready`). It holds
for every program, every module and every table of once cells.

`tailLeaf` gives the premises of that alternative other than the shapes and the certificate of the
body from checks that the kernel decides: distinct names in the module and `letsAll` of
`letCallsOnly` at the member's own name and the names of no member, at the function map without
the member's name (`functionsWithout`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature ParametersShaped CallsShaped ModuleShaped ObjectShape ShapeImplies
    HeapInvariant checkModule checkModule_sound)
open CertiLean.Source.Ownership.Invariant (LetsHold)

/--
The claim of the contract module route with once reads at shaped members: for every entry world
`entry` and entry heap `entryHeap`, in the model of the top-half primitives that read the stored
values of `statics` (`Primitives.withWarmCells statics.stored`) and whose calls of the
declarations of the module `P` run their bodies (`Primitives.closeCalls P`), every terminating run
of the body `code` of `declaration` entered with arguments of the parameter types and of the
parameter shapes of `shapes`, from a state below its heap frontier, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a `ClightCallRunAtWarm` under the
counts at headroom `0` of the tie `MpzTied (MpzGhost.withWord entry entryHeap) entry` of
`function` in `clightModel program (ContractLayer.extend (base ghost) ghost)` at the ghost
`ghost = MpzGhost.withWord entry entryHeap`, from `state` to `Source.Model.leave state bodyState`
with `result`, from every caller world where the cells of `statics` are warm
(`OnceStatics.Warm`).
-/
def ContractOnceShapedModuleCallRefinesOver (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (statics : OnceStatics) (shapes : ShapeContext) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    state.HeapBelowNext →
    bindParams
        (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells statics.stored).closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model ((Source.Model.prims.withWarmCells statics.stored).closeCalls P))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunAtWarm (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
      (statics.Warm program.input) program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- `ContractOnceShapedModuleCallRefinesOver` at the inline-closure header: at the base runtime of
`HeaderContractOnceModuleCallRefines`, the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers, whose runs are in `clightModel program
(headerContractRuntime program entry entryHeap)` from the caller worlds where the once cells of
`statics` are warm, on arguments of the parameter shapes of `shapes`. -/
def HeaderContractOnceShapedModuleCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (shapes : ShapeContext) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractOnceShapedModuleCallRefinesOver
    (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection)
    program Program.GeneratedMainInlineHeader.identifiers.projection statics shapes P function
    declaration code

/--
**The shaped members of a module with once reads refine under the closed calls of the module and
the contracts from warm caller worlds.**

For a checked program assembled from `certified` (`checkedProgramInput`), a base runtime `base`
of every ghost, projection identifiers `projectionIds`, a module `P` whose bodies pass the shape
check under the signature `signature` (`module`), a function map `functions` and a table `cells`
of once cells, none of whose names is a declaration of `P` (`undeclared`) or is mapped by
`functions` (`unmapped`) or has a result shape under `signature` (`cellResults`, as no modeled
extern has, `primResults`): if for every entry world and entry heap every declaration `d` of `P`
has a generated callee at the runtime `ContractLayer.extend (base ghost) ghost` of the ghost
`MpzGhost.withWord entry entryHeap`, emitted in the context of the function section `resolved`,
whose lowered function `functions` maps the name of `d` to, whose context calls no cell's name as
a standard extern, with a body certified by `CountedShapedReadyAt` with the once reads of `cells`
at the claims `claims` and the parameter shapes of `d` under `signature`, whose `body` arms pass
`ContractLine.checkCounted excluded checked`, over the top-half primitives with the partial
applications at the arities of `P`, or, for a member `d` whose parameters have distinct names,
whose name no other declaration of `P` has and whose `let`s call only its own name and names of
no declaration of `P`, a body certified alone: at the module `[d]`, whose bodies pass the shape
check under `signature`, by `CountedShapedReadyAt` with self tail calls (`tails = true`) at a
function map that maps no function at the name of `d` and every other name as `functions` does
(`callees`), the `lean_obj_tag` callee runs on the discriminant
of every object `cases` at every claimed shape under the counts of the tie (`tagRuns`), no
declaration of `P` has the name of a modeled extern (`notExtern`) and the primitive calls refine
under the counts of the tie at `functions` (`primitiveRuns`), then for every value `value` of the
generated type of each cell (`valueTyped`) the function that `functions` maps the name of a
declaration of `P` to refines its body on shaped arguments under the closed calls of the module
and the contracts over the warm cells with the stored values `value`
(`ContractOnceShapedModuleCallRefinesOver base`).

It is `closedCallRunShapedTailsAtWarm_of_ready` at the tie of the framed ghost
(`MpzGhost.withWord_framed`, with its laws, `MpzGhost.Framed.keepsJump` among them) with no
ground static, at the premise that the cells
are warm (`OnceStatics.Warm.warmTransport`, `.warmMono`), over the primitives that read the stored
values: the bodies are certified over them (`CountedShapedReadyAt.withWarmCells`), their calls are
shaped (`CallsShaped.withWarmCells` of `CallsShaped.prim`), a closed call of the name of a cell is
a primitive call (`closedCall_read`), which returns its stored value
(`Primitives.withWarmCells_call_eq`, `OnceStatics.stored_of_mem`), and the primitive calls refine
there (`CallsRefineWith.withWarmCells`), since `functions` maps no cell.
-/
theorem contractOnceShapedModuleCallRefinesOver_of_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {signature : ShapeSignature} (module : ModuleShaped P signature)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared : ∀ entry ∈ cells, ∀ d ∈ P, d.name ≠ entry.1)
    (unmapped : ∀ entry ∈ cells, functions entry.1 = none)
    (cellResults : ∀ entry ∈ cells, signature.result entry.1 = none)
    {claims : ObjectShape → Prop} {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap), ∀ d ∈ P,
        ∃ callee : GeneratedCallee program
            (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
              (MpzGhost.withWord entry entryHeap)),
          callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
            functions d.name = some callee.lowered.function ∧
            (∀ cellEntry ∈ cells, ∀ info cName,
              Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            (CountedShapedReadyAt certified program
                (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
                  (MpzGhost.withWord entry entryHeap)) projectionIds P
                (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee []
                cells claims (signature.locals d.name) false
                (fun leaf => ContractLine.checkCounted excluded checked leaf = true) callee.code ∨
              (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup ∧
                (∀ d' ∈ P, d'.name = d.name → d' = d) ∧
                LetsHold
                  (Source.LetCallsIn (fun name => name = d.name ∨ ∀ d' ∈ P, d'.name ≠ name)
                    fun _ => False)
                  callee.code ∧
                ModuleShaped [d] signature ∧
                ∃ functions' : Name → Option Clight.Function, functions' d.name = none ∧
                  (∀ name function, functions' name = some function →
                    functions name = some function) ∧
                  CountedShapedReadyAt certified program
                    (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
                      (MpzGhost.withWord entry entryHeap)) projectionIds [d]
                    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [d])) functions'
                    callee [] cells claims (signature.locals d.name) true
                    (fun leaf => ContractLine.checkCounted excluded checked leaf = true)
                    callee.code))
    (tagRuns :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) {shapes : ShapeContext}
        {ids : GeneratedMain.InlineHeaderClight.Identifiers} {tagBase : Runtime.Interface}
        {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program tagBase ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)] discriminant)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (primitiveRuns :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))
          projectionIds P functions Source.Model.prims.call)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractOnceShapedModuleCallRefinesOver base program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ (signature.locals declaration.name) P
      function declaration code := by
  intro entry entryHeap
  have framed := MpzGhost.withWord_framed entry entryHeap
  let statics : OnceStatics := ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩
  have cellOf :
      ∀ name, (statics.stored name).isSome = true → ∃ cellEntry ∈ cells, cellEntry.1 = name := by
    intro name stored
    obtain ⟨_, _, found⟩ := OnceStatics.exists_mem_of_stored stored
    obtain ⟨cellEntry, cellMember, same⟩ := List.mem_map.mp found
    exact ⟨cellEntry, cellMember, congrArg Prod.fst same⟩
  have storedCell :
      ∀ cellEntry ∈ cells, statics.stored cellEntry.1 = some (value cellEntry.1) := by
    intro cellEntry cellMember
    obtain ⟨name, type, slot, cell⟩ := cellEntry
    exact OnceStatics.stored_of_mem (statics := statics)
      (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) cellMember)
  have storedUnmapped : ∀ name, (statics.stored name).isSome = true → functions name = none := by
    intro name stored
    obtain ⟨cellEntry, cellMember, rfl⟩ := cellOf name stored
    exact unmapped cellEntry cellMember
  exact closedCallRunShapedTailsAtWarm_of_ready
    (primitives := Source.Model.prims.withWarmCells statics.stored) (pointers := [])
    (warm := statics.Warm program.input) checkedProgramInput value
    (fun d dMember =>
      let ⟨callee, named, baseContext_eq, functionLookup, externs, ready⟩ :=
        callees entry entryHeap d dMember
      have cellExterns :
          ∀ name info cName, (statics.stored name).isSome = true →
            Direct.requireFunction callee.directContext name = .ok info →
              info.callMode ≠ .standardExtern cName := fun name info cName found required => by
        obtain ⟨cellEntry, cellMember, rfl⟩ := cellOf name found
        exact externs cellEntry cellMember info cName required
      ⟨callee, named, baseContext_eq, functionLookup,
        fun _ _ _ _ => StaticValues.placed_nil _ _ _ _ _,
        match ready with
        | .inl ready =>
          .inl (CountedShapedReadyAt.withWarmCells (stored := statics.stored) cellExterns
            storedUnmapped ready)
        | .inr ⟨nodup, unique, calls, alone, functions', unmappedSelf, agrees, readyAlone⟩ =>
          .inr ⟨nodup, notExtern d dMember, unique, calls, alone, framed.keepsJump entry,
            (fun _ pointer => nomatch pointer),
            fun cellEntry cellMember => (undeclared cellEntry cellMember d dMember).symm,
            functions', unmappedSelf, agrees,
            CountedShapedReadyAt.withWarmCells (stored := statics.stored) cellExterns
              (fun name found => by
                cases mapped : functions' name with
                | none => rfl
                | some _ => cases (agrees _ _ mapped).symm.trans (storedUnmapped name found))
              readyAlone⟩⟩)
    (framed.keeps projectionIds entry) (framed.keepsIncrementZero entry)
    (framed.keepsReplaceStore entry) (framed.keepsPreserveTarget entry)
    (framed.keepsLetAssign entry)
    (OnceStatics.Warm.warmTransport _ statics) (OnceStatics.Warm.warmMono _ statics) valueTyped
    (fun _ _ _ warmed => warmed)
    (fun slice claim shape => tagRuns entry entryHeap slice claim shape)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CallsShaped.withWarmCells (CallsShaped.prim primResults) fun name found => by
      obtain ⟨cellEntry, cellMember, rfl⟩ := cellOf name found
      exact cellResults cellEntry cellMember)
    module (fun _ static => nomatch static)
    (fun cellEntry cellMember => fun call =>
      closedCall_read
        (primitives :=
          (Source.Model.prims.withWarmCells statics.stored).withPartialApply
            (GlobalInfo.ofDecls P))
        (fun primitive =>
          CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedCell cellEntry cellMember)
            primitive)
        (undeclared cellEntry cellMember) call)
    (fun name _ _ _ _ call d dMember same => by
      cases found : statics.stored name with
      | none =>
        rw [CertiLean.Runtime.Primitives.withWarmCells_call_other found] at call
        exact primsCall_outside notExtern _ _ _ _ _ call d dMember same
      | some _ =>
        obtain ⟨cellEntry, cellMember, rfl⟩ := cellOf name (by rw [found]; rfl)
        exact undeclared cellEntry cellMember d dMember same)
    (CallsRefineWith.withWarmCells
      (run := fun _ function resultTyped arguments =>
        ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))
          projectionIds function resultTyped arguments)
      (primitiveRuns entry entryHeap)
      fun name _ found => storedUnmapped name (Option.isSome_iff_exists.mpr ⟨_, found⟩))
    member isCode mapped

/-- Whether the `let` `declaration` applies (`fap`) only names that pass `allowed` and applies no
function partially (`pap`). -/
def letCallsOnly (allowed : Name → Bool) (declaration : LetDecl .impure) : Bool :=
  match declaration.value with
  | .fap callee _ => allowed callee
  | .pap .. => false
  | _ => true

/-- A `let` that passes `letCallsOnly allowed` applies only names that pass `allowed` and applies
no function partially (`Source.LetCallsIn`), for every predicate `allowed` and `let`. -/
theorem letCallsOnly_sound {allowed : Name → Bool} {declaration : LetDecl .impure}
    (checked : letCallsOnly allowed declaration = true) :
    Source.LetCallsIn (fun name => allowed name = true) (fun _ => False) declaration := by
  constructor
  · intro callee arguments value
    simpa [letCallsOnly, value] using checked
  · intro callee arguments value
    simp [letCallsOnly, value] at checked

/-- The function map `functions` without the name `name`: none at `name`, `functions` elsewhere. -/
def functionsWithout (name : Name) (functions : Name → Option Clight.Function) :
    Name → Option Clight.Function :=
  fun other => if other = name then none else functions other

/-- **A member that calls only itself and names of no member.** For a member `d` of a list `P` of
declarations of distinct names (`namesNodup`), whose body `code` passes `letsAll` of
`letCallsOnly` at the name of `d` and the names of no declaration of `P` (`leaves`), every function
map `functions`, every proposition `A` that holds and every predicate `Ready` of function maps
that holds of `functionsWithout d.name functions`: `d` is the only declaration of `P` of its name,
every `let` of `code` applies only the name of `d` or names of no declaration of `P` and applies no
function partially, `A` holds, and some function map with no function at the name of `d` that maps
every name only to the function `functions` maps it to has `Ready`. At `A` the shapes of the module
`[d]` and at `Ready` the certificate of the body of `d` alone, these are the premises of the second
alternative of `callees` in
`Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked`. -/
theorem tailLeaf {P : List (Decl .impure)} {d : Decl .impure} {code : Code .impure}
    (namesNodup : (P.map (·.name)).Nodup) (member : d ∈ P)
    (leaves :
      letsAll
          (letCallsOnly fun name =>
            decide (name = d.name) || P.all fun d' => !decide (d'.name = name))
          code = true)
    {functions : Name → Option Clight.Function} {A : Prop}
    {Ready : (Name → Option Clight.Function) → Prop} (holds : A)
    (ready : Ready (functionsWithout d.name functions)) :
    (∀ d' ∈ P, d'.name = d.name → d' = d) ∧
      LetsHold
        (Source.LetCallsIn (fun name => name = d.name ∨ ∀ d' ∈ P, d'.name ≠ name) fun _ => False)
        code ∧
      A ∧
      ∃ functions' : Name → Option Clight.Function, functions' d.name = none ∧
        (∀ name function, functions' name = some function → functions name = some function) ∧
        Ready functions' := by
  refine ⟨fun _ other same => eq_of_mem_of_map_nodup namesNodup other member same,
    Source.Ownership.Invariant.LetsHold.imp (fun declaration checked => ?_) code
      (letsAll_sound code leaves),
    holds, functionsWithout d.name functions, by simp [functionsWithout],
    fun name function found => ?_, ready⟩
  · obtain ⟨calls, partials⟩ := letCallsOnly_sound checked
    refine ⟨fun callee arguments value => ?_, partials⟩
    have allowed := calls callee arguments value
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at allowed
    exact allowed
  · unfold functionsWithout at found
    split at found
    · cases found
    · exact found

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/--
**The shaped members of a module with once reads refine under its closed calls, the counts and the
contracts over the warm cells, over a runtime that includes the `lean_is_scalar` layer (claim
compiler IR → C refinement under the contract scope).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
a runtime `runtime` that includes the `lean_is_scalar` layer (`isScalar`), projection identifiers
`projectionIds`, the slices of the selected contracts, a module `members` none of whose names is a
modeled extern (`notExtern`) and that passes `checkModule` at the shape signature `signature`
(`moduleChecked`), which claims no result shape for the modeled externs (`primResults`) and the
cells (`cellResults`), and a table `cells` of once cells, none of whose names is a declaration of
the module (`undeclared`): if at every entry world and entry heap every declaration `d` of the
module has a generated callee at `ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)`,
emitted in the context of the function section of `input`, whose lowered function
`input.contractModuleCellFunctions … cells` maps the name of `d` to, whose context calls no cell's
name as a standard extern, with a body certified by `CountedShapedReadyAt` with the once reads of
`cells` at the constructor claims and the parameter shapes of `d` under `signature`, whose `body`
arms pass `ContractLine.checkCounted excluded checked`, or certified alone with self tail calls as
in `contractOnceShapedModuleCallRefinesOver_of_ready`, at a module `[d]` that passes `checkModule`
at `signature` (`callees`), then for every value `value` of
the generated type of each cell (`valueTyped`) every member refines its body on shaped arguments
(`ContractOnceShapedModuleCallRefinesOver (fun _ => runtime)`).

`contractOnceShapedModuleCallRefinesOver_of_ready` at the base runtime `runtime` of every ghost,
the shapes of the module (`checkModule_sound`), the `lean_obj_tag` callee at every constructor
claim (`ObjectTagCalleeRuns.of_constructorClaim`) and the primitive calls of
`CalleeEntryReady.countedModulePrimitivesRefineAt`, which refine at the map without the cells
since it maps a name only where `input.contractModuleFunctions` maps it to the same function.
-/
theorem CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule (members.map Input.declaration) signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared : ∀ entry ∈ cells, ∀ d ∈ members.map Input.declaration, d.name ≠ entry.1)
    (cellResults : ∀ entry ∈ cells, signature.result entry.1 = none)
    {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleCellFunctions members links selection false intIds cells
                  d.name = some callee.lowered.function ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (CountedShapedReadyAt input.programCertificate input.program
                  (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds
                  (members.map Input.declaration)
                  (Source.Model.prims.withPartialApply
                    (GlobalInfo.ofDecls (members.map Input.declaration)))
                  (input.contractModuleCellFunctions members links selection false intIds cells)
                  callee [] cells (fun claimed => ∃ layouts, claimed = .constructor layouts)
                  (signature.locals d.name) false
                  (fun leaf => ContractLine.checkCounted excluded checked leaf = true)
                  callee.code ∨
                (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup ∧
                  (∀ d' ∈ members.map Input.declaration, d'.name = d.name → d' = d) ∧
                  LetsHold
                    (Source.LetCallsIn
                      (fun name => name = d.name ∨ ∀ d' ∈ members.map Input.declaration,
                        d'.name ≠ name)
                      fun _ => False)
                    callee.code ∧
                  checkModule [d] signature = true ∧
                  ∃ functions' : Name → Option Clight.Function, functions' d.name = none ∧
                    (∀ name function, functions' name = some function →
                      input.contractModuleCellFunctions members links selection false intIds cells
                        name = some function) ∧
                    CountedShapedReadyAt input.programCertificate input.program
                      (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap))
                      projectionIds [d]
                      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [d])) functions'
                      callee [] cells
                      (fun claimed => ∃ layouts, claimed = .constructor layouts)
                      (signature.locals d.name) true
                      (fun leaf => ContractLine.checkCounted excluded checked leaf = true)
                      callee.code))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleCellFunctions members links selection false intIds cells
        declaration.name = some function) :
    ContractOnceShapedModuleCallRefinesOver (fun _ => runtime) input.program projectionIds
      ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩ (signature.locals declaration.name)
      (members.map Input.declaration) function declaration code := by
  have restricts : ∀ name function,
      input.contractModuleCellFunctions members links selection false intIds cells name =
          some function →
        input.contractModuleFunctions members links selection false intIds name =
          some function := by
    intro name function mapped
    unfold contractModuleCellFunctions at mapped
    split at mapped
    · cases mapped
    · exact mapped
  exact contractOnceShapedModuleCallRefinesOver_of_ready (base := fun _ => runtime) rfl
    (checkModule_sound moduleChecked) primResults undeclared
    (fun entry cellMember => by
      unfold contractModuleCellFunctions
      have named : (cells.any fun cellEntry => cellEntry.1 == entry.1) = true :=
        List.any_eq_true.mpr ⟨entry, cellMember, beq_self_eq_true entry.1⟩
      simp only [named, ↓reduceIte])
    cellResults
    (fun entry entryHeap d dMember =>
      let ⟨callee, named, baseContext_eq, functionLookup, externs, ready⟩ :=
        callees entry entryHeap d dMember
      ⟨callee, named, baseContext_eq, functionLookup, externs,
        match ready with
        | .inl ready => .inl ready
        | .inr ⟨nodup, unique, calls, alone, rest⟩ =>
          .inr ⟨nodup, unique, calls, checkModule_sound alone, rest⟩⟩)
    (fun _ _ => fun slice claim shape => .of_constructorClaim slice claim shape)
    (fun _ found => by
      obtain ⟨member, memberIn, rfl⟩ := List.mem_map.mp found
      exact notExtern member memberIn)
    (fun entry entryHeap name arguments state finalState result typed function found =>
      ready.countedModulePrimitivesRefineAt notExtern links linked isScalar sliced
        (MpzGhost.withWord_framed entry entryHeap) name arguments state finalState result typed
        function (restricts name function found))
    value valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
