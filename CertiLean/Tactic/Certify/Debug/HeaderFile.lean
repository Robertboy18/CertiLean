/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.ThunkClaim
public import CertiLean.Tactic.Certify.Debug.HeaderRuntime
public import CertiLean.Tactic.Certify.CheckedTable.Startup

/-!
# A checked sleep implementation inside a larger file

The wrapper can be a callee of a recursive reader using static pointers,
once cells and selected header functions. The reader uses its own checked
forwarding thunk. Its typed source execution is independent of the value
map of the initialized file.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Header

local notation "projection" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}

/-- The timer wrapper, its forwarding closure, the direct callee of that
closure and the ordinary header contracts selected by this file. -/
structure SleepCode where
  host : Closing.Input
  outer : Closing.Input
  inner : Closing.Input
  asked : List Contract.Entry

/-- The silent callback uses only the same selected header contracts.
No host operation is added to this base. -/
noncomputable def base (program : CheckedProgram) (asked : List Contract.Entry) :=
  headerRouteBaseAt asked .none program

/-- Calls in this file use the verified thunk and actual cell contents. -/
noncomputable def source (file : CheckedTable.File input) (code : SleepCode)
    (gives : Source.Model.ForeignAnswers) (value : Name → SourceValue) :=
  let apply := MatchedApplyClosure (Thunk.calls code.outer.declaration.name)
  file.source (table apply) value apply gives

/-- Every member is checked against the selected prototypes and all
ordinary extern contracts are available in the eventful model. -/
theorem unit (file : CheckedTable.File input) (asked : List Contract.Entry)
    (defined : TablesDefined file.need input.program file.excluded)
    (ordinary : Closing.Input.declaresTable (input :: file.members) = false)
    (declares : input.externsCheck = true) (gives : Source.Model.ForeignAnswers) :
    ExternsUnit gives file.need (model input.program gives (base input.program asked) asked)
      input file.members file.excluded := by
  have ready : Closing.Input.TablesFile file.need input file.members file.excluded :=
    ⟨defined, Closing.Input.of_externsCheck declares input.contains, ordinary⟩
  exact ready.unit (.refl _) (.refl input.contains.nodup) input.starts
    (fun ghost => (Debug.tables input.program gives (base input.program asked) ghost).lift _)
    (fun ghost => (Debug.arrays input.program gives (base input.program asked) ghost).lift _)

/-- The root refines at each warm memory of this file. The caller needs
no hypothesis on the execution of its compiler-generated timer thunk. -/
structure Runs (file : CheckedTable.File input) (member : Closing.Input) (code : SleepCode) : Prop where
  present : code.host ∈ file.members
  callback : Thunk.Executes code.outer code.inner
  returns : ∀ value, Thunk.SleepReturnsAt value file code.host code.outer.declaration.name
  warm : ∀ (gives : Source.Model.ForeignAnswers) (other : Name → Value) (value : Name → SourceValue),
    file.TypedCells value →
      RouteWarmModuleCallRefinesAt
        (codePointerMap input.program (input.resolved.context input.runtime) other)
        file.globals file.need (model input.program gives (base input.program code.asked) code.asked)
        (source file code gives value) (file.warm value) input.program projection
        file.declarations member.function member.declaration member.code

/-- Combine the actual function map with the verified callback proof. -/
theorem certify (file : CheckedTable.File input) (member : Closing.Input) (code : SleepCode)
    (inline : input.inlineClosure = true)
    (closures : file.need.closures = true)
    (layout : ∀ apply value, file.TypedCells value → file.Layout (table apply) value)
    (bodies : ∀ apply value {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (table apply) (bindings (enabled input.program)) value apply inline layers)
    (linked : Linked input.program (enabled input.program))
    (ready : ∀ gives, ExternsUnit gives file.need
      (model input.program gives (base input.program code.asked) code.asked) input file.members file.excluded)
    (maps : ∀ gives, RouteFunctions file.need true input.program
      (model input.program gives (base input.program code.asked) code.asked)
      projection file.declarations file.functions)
    (found : member ∈ file.members)
    (lookup : file.functions member.declaration.name = some member.function)
    (present : code.host ∈ file.members)
    (callback : Thunk.Executes code.outer code.inner)
    (returns : ∀ value, Thunk.SleepReturnsAt value file code.host code.outer.declaration.name)
    (selected : List Contract.Entry) (included : selected ⊆ code.asked)
    (available : ∀ (base : MpzGhost → Runtime.Interface) (other : Name → Value),
      RouteRuntime input.program base .none selected →
        Callbacks file base
          (codePointerMap input.program (input.resolved.context input.runtime) other)
          (Thunk.calls code.outer.declaration.name)) :
    Runs file member code where
  present := present
  callback := callback
  returns := returns
  warm := by
    intro gives other value typed
    have runtime := RouteRuntime.least code.asked .none input.program
    have callers := available _ other (runtime.any (fun _ => rfl) included)
    exact warmAt (layout _ _ typed) closures (bodies _ value)
      (layers input.program gives _ _) (ready gives) (maps gives) linked
      (includes input.program gives _ _) callers
      (fun entry heap => directAt callers (codePointers_codePointerMap _ _ other)
        entry heap applications) found lookup

/-- Run the reader at each argument graph extending the initialized values
of this file. The initializer and the timed reader have separate runtimes. -/
def afterGraphs (file : CheckedTable.File input) (member : Closing.Input)
    (code : SleepCode) : AfterCells :=
  fun value reserved first s m => ∀ (gives : Source.Model.ForeignAnswers) (other : Name → Value),
    let codes := codePointerMap input.program (input.resolved.context input.runtime) other
    AfterCells.graphs file.need.toRouteNeeds codes input.program
      (fun entry heap => model input.program gives (base input.program code.asked) code.asked
        (MpzGhost.withMalloc entry heap).headed)
      (fun v => (source file code gives v).closeCallsAt file.globals file.declarations)
      member.function member.declaration member.code value reserved first s m

/-- Initialization supplies the value map, well-typed cells, static pointers,
counts and ties required by the checked reader. -/
theorem Runs.afterTied {code : SleepCode} (runs : Runs file member code)
    (more : RouteConfig)
    (le : RouteConfig.Extends more file.need) :
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program projection noCode file.module.cells)
      (afterGraphs file member code) := by
  intro value reserved first s m warm tied gives other
  exact CheckedTable.File.graphsAfterTied (file := file) (member := member)
    (prims := source file code gives) le (runs.warm gives other)
    warm tied

end Header

end CertiLean.CompCert.V318.Concrete.Runtime.Debug
