/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.TableProfile
public import CertiLean.Tactic.Certify.Route.Closures

/-!
# A counted file using an extra table

The file carries the original call targets, statics, cells and body switches.
`source` has the ordinary model with all its runtime tables, plus the new
one. The warm cells and applications are the caller's actual relations.
The profile can thus be computed without fixing any closure results.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

/-- The wrapper that the compiler emits for a call of `getObjTagNat`. -/
def TagWrapper (input : Closing.Input) : Prop :=
  input.evaluation.lowered.definitions.lookup
      (LP64ClightContext.sourceIdentifier "lean_obj_tag_nat") =
    some (.function (.internal
      (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier)))

/-- Shared metadata for a set of declarations of one compiled file. -/
structure File (input : Closing.Input) where
  members : List Closing.Input
  globals : GlobalInfo
  functions : Name → Option Clight.Function
  module : BodyModule input.program functions
  need : RouteConfig
  smallTags : Bool := false
  /-- Evidence for exclusive deletion, shared by the checked declarations. -/
  fieldReads : CertiLean.Runtime.DeleteReads := .fields false
  excluded : List Name := []
  checked : List (Decl .impure) := []
  tag : Option (PLift (TagWrapper input)) := none

/-- The same application relation used by `Primitives.withApplyClosure`. -/
abbrev Application :=
  SourceValue → List SourceValue → CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop

namespace File

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {runtime : Runtime.Interface} {ghost : MpzGhost}

/-- All recorded member declarations, kept in order. -/
def declarations (file : File input) := file.members.map Closing.Input.declaration

/-- Ground statics and once cells give the source its stored values. -/
noncomputable def stored (file : File input) (value : Name → SourceValue) :=
  Closing.tablesStored file.module.statics file.module.cells value

/-- The standard memory and embedding requirements on caller worlds. -/
def warm (file : File input) (value : Name → SourceValue) :=
  Closing.TablesWarm file.members input.program.input file.module.statics file.module.cells value

/-- The primitive relation used to validate calls in a body. -/
noncomputable def base (file : File input) (value : Name → SourceValue) (apply : Application) :=
  ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).withApplyClosure apply

/-- The ordinary counted source with the same answers and schedules, with
the extra table available in every call frame. -/
noncomputable def source (file : File input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) (apply : Application) (gives : Source.Model.ForeignAnswers) :=
  ((((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
    (file.stored value)).withApplyClosure apply).withTable T)

/-- Wide natural literals use two extra definitions from `lean.h`.
A name alone does not justify either call. Check both complete entries
in the actual program before using the ordinary word-literal rule. -/
noncomputable def wordEvidence (input : Closing.Input) :
    Option (PLift input.DefinesWords) :=
  if ok : Closing.wordEntries.all (fun e => decide (e ∈ input.whole.definitions)) then
    some ⟨fun e mem => of_decide_eq_true (List.all_eq_true.mp ok e mem)⟩
  else none

/-- Use the same literal support before a separate call and in its suffix.
Only force the membership checks when a literal actually needs the header. -/
noncomputable def wordsOf {p : CertiLean.Runtime.Primitives}
    (input : Closing.Input) (profile : RouteProfile input.program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection input.header p) :=
  match wordEvidence input with
  | some ok => (profile.withWords ok.down).words
  | none => profile.words

/-- Use the file's actual header certificates and the runtime's counted
profile. This profile covers the closure and ordinary family nodes too. -/
noncomputable def profile (file : File input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) (apply : Application) (inline : input.inlineClosure = true)
    (layers : RouteLayers input.program runtime ghost true) :
    RouteProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header (((file.base value apply).withPartialApply file.globals).withTable T) :=
  let p := RouteProfile.closuresAt input inline file.globals layers input.contains.nodup file.smallTags
  let ready := { p with words := wordsOf input p }
  ready.withCalls ((file.base value apply).withTable T).call apply

/-- The ordinary profile keeps the checked header calls. Their proofs are
transported at each isolated node with the facts from the file layout. -/
noncomputable def standardProfile (file : File input)
    (inline : input.inlineClosure = true) (layers : RouteLayers input.program runtime ghost true) :
    RouteProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header ((Source.Model.primsAt file.smallTags).withPartialApply file.globals) :=
  let original := RouteProfile.closuresAt input inline file.globals layers input.contains.nodup file.smallTags
  let checked := match file.tag with
    | none => { original with presentedPrimitive := none }
    | some wrapper => RouteProfile.withObjectTag input inline input.contains.nodup wrapper.down original
  { checked with rowResults := none, words := wordsOf input checked }

/-- Each member is checked against its actual callee. Dispatch chooses
the profiles used to validate the extended and ordinary nodes. -/
def BodiesWith (file : File input) (T : Source.Model.CallTable Op)
    (bindings : Bindings Op) {primitives original : CertiLean.Runtime.Primitives}
    (profile : RouteProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header (primitives.withTable T))
    (base : RouteProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header original) : Prop :=
  ∀ member ∈ file.members,
    ∃ callee : JoinedCallee input.program runtime,
      callee.declaration = member.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      file.functions member.declaration.name = some callee.lowered.function ∧
      callee.directContext = member.directContext ∧
      ∃ witness : Witness Op,
        witness.check bindings T profile base
          file.module file.declarations callee true (joinsOf member.declaration)
          file.need.drops file.need.tags file.need.scalars file.need.closures
          file.excluded file.checked callee.code = true

/-- Each check uses the actual body and entry of the corresponding member. -/
def Bodies (file : File input) (T : Source.Model.CallTable Op)
    (bindings : Bindings Op) (value : Name → SourceValue) (apply : Application)
    (inline : input.inlineClosure = true) (layers : RouteLayers input.program runtime ghost true) :
    Prop :=
  file.BodiesWith T bindings (file.profile T value apply inline layers)
    (file.standardProfile inline layers)

/-- The source and the frame's larger table agree on every call that can
occur. Warm reads take their stored values and all schedules survive. -/
theorem within {name args s t v} (called : (file.source T value apply gives).call name args s t v) :
    ((((file.base value apply).withTable T).withPartialApply file.globals).withTables gives).call
      name args s t v := by
  rcases called with old | extra
  · exact CertiLean.Runtime.Primitives.withTables_mono (p := file.base value apply)
      (fun step => .inl step)
      (withTables_of_withWarmCells (externs := .tables gives)
        (primitives := Source.Model.primsAt file.smallTags) (stored := file.stored value) old)
  · exact CertiLean.Runtime.Primitives.withTables_of_call (.inr extra)

/-- If the new table uses no name with a stored value, those values are
still read without changing the source state. -/
theorem read {name args s t v}
    (fresh : ∀ op, file.stored value (T.name op) = none)
    (found : file.stored value name = some (value name))
    (called : (file.source T value apply gives).call name args s t v) :
    t = s ∧ v = value name := by
  rcases called with old | ⟨op, eq, _⟩
  · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
      (primitives := Source.Model.routePrims (.tables gives) file.smallTags) found old
  · cases eq
    cases found.symm.trans (fresh op)

/-- The ordinary names and the additional operations must each be outside
the stored cells. The ordinary primitive model supplies no table call. -/
theorem separate {inline : input.inlineClosure = true}
    {layers : RouteLayers input.program runtime ghost true}
    (unstored : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.stored value name = none)
    (outside : ∀ op, T.name op ∉ CertiLean.Runtime.Primitives.tableNames) :
    BodyFrame.Separate (file.profile T value apply inline layers) := by
  refine BodyFrame.Separate.withTable ?_ outside
  intro name listed args s t v called
  apply Source.Model.Prim.not_of_not_mem
    (CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames listed)
    (vs := args) (s := s) (s' := t) (r := v)
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    name args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (unstored name listed)] at called
  exact called

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
