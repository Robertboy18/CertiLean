/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Check
public import CertiLean.Tactic.Certify.CheckedTable.Applications

/-!
# Running a counted file with directory reads

The file retains its existing primitives, runtime tables, code pointers,
warm values and closure applications. Only the extra call adds a contract,
for the runtime's `lean_io_read_dir` and its fixed empty-array slot.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.DirectoryRead

variable {root : SourceAddress} {slot : Block} {gives : Source.Model.ForeignAnswers}
  {input : Closing.Input} {file : CheckedTable.File input} {value : Name → SourceValue}
  {codes : Name → Value} {baseRuntime : MpzGhost → Runtime.Interface}
  {inline : input.inlineClosure = true} {apply : CheckedTable.Application}
  {initial : BlockAllocation} {heap : CertiLean.Runtime.Heap}

/-- The source at the original application relation, extended only by directory reads. -/
noncomputable def source (file : CheckedTable.File input) (root : SourceAddress)
    (value : Name → SourceValue) (gives : Source.Model.ForeignAnswers) :=
  file.source (full root gives) value (Source.Model.primsAt file.smallTags).applyClosure gives

/-- The ordinary primitives and the checked warm cells leave the directory name free. -/
theorem separate (layout : file.Layout (full root gives) value) (args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call row.name args s t v := by
  intro called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    ((full root gives).name ()) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh ())] at called
  exact Source.Model.Prim.not_of_not_mem outside.1 called

/-- A checked file can read directories at any closure application relation
satisfying the ordinary counted premises. -/
theorem runWith
    {layers : RouteLayers input.program (baseRuntime (MpzGhost.withMalloc initial heap).headed)
      (MpzGhost.withMalloc initial heap).headed true}
    (layout : file.Layout (full root gives) value)
    (bodies : file.Bodies (full root gives) bindings value apply inline layers)
    (safe : (((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
      (file.stored value)).withApplyClosure apply).KeepsInPlace)
    (tables : ExternsUnit gives file.need baseRuntime input file.members file.excluded)
    (map : RouteFunctions file.need true input.program baseRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (linked : Linked input.program file.need) (placed : Placed root slot initial)
    (contracts : ContractLayer.IncludesOf [complete slot gives]
      (baseRuntime (MpzGhost.withMalloc initial heap).headed) (MpzGhost.withMalloc initial heap).headed)
    (apps : file.Applications value (baseRuntime (MpzGhost.withMalloc initial heap).headed)
      apply codes initial heap)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need baseRuntime
        (file.source (full root gives) value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) initial heap args s bound result final :=
  CheckedTable.File.run layout bodies (keepsInPlace safe root gives) tables map
    (fun _ => bindings_refine (MpzGhost.withMalloc_framed initial heap) placed linked contracts
      (separate layout) input.contains.nodup)
    apps member body lookup

/-- Without closure applications the primitive model discharges all application premises. -/
theorem runFile
    {layers : RouteLayers input.program (baseRuntime (MpzGhost.withMalloc initial heap).headed)
      (MpzGhost.withMalloc initial heap).headed true}
    (layout : file.Layout (full root gives) value)
    (bodies : file.Bodies (full root gives) bindings value
      (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (linked : Linked input.program file.need) (placed : Placed root slot initial)
    (contracts : ContractLayer.IncludesOf [complete slot gives]
      (baseRuntime (MpzGhost.withMalloc initial heap).headed) (MpzGhost.withMalloc initial heap).headed)
    (tables : ExternsUnit gives file.need baseRuntime input file.members file.excluded)
    (map : RouteFunctions file.need true input.program baseRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (closed : file.need.closures = false)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need baseRuntime (source file root value gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) initial heap args s bound result final := by
  refine runWith layout bodies ?_ tables map linked placed contracts ?_ member body lookup
  · exact (Source.Model.routePrims_keepsInPlace _ _).withWarmCells _
  · intro on
    rw [closed] at on
    cases on

/-- Higher-order callers retain the ordinary callback premise and its nesting depth. -/
theorem runMember {calls : SourceCalls} {depth : Nat}
    {layers : RouteLayers input.program
      (nestedRouteBase input.program baseRuntime (depth + 1) (MpzGhost.withMalloc initial heap).headed)
      (MpzGhost.withMalloc initial heap).headed true}
    (layout : file.Layout (full root gives) value)
    (bodies : file.Bodies (full root gives) bindings value (MatchedApplyClosure calls) inline layers)
    (linked : Linked input.program file.need) (placed : Placed root slot initial)
    (contracts : ContractLayer.IncludesOf [complete slot gives]
      (nestedRouteBase input.program baseRuntime (depth + 1) (MpzGhost.withMalloc initial heap).headed)
      (MpzGhost.withMalloc initial heap).headed)
    (tables : ExternsUnit gives file.need (nestedRouteBase input.program baseRuntime (depth + 1))
      input file.members file.excluded)
    (map : RouteFunctions file.need true input.program
      (nestedRouteBase input.program baseRuntime (depth + 1))
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : file.Callbacks value baseRuntime codes calls depth)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need
        (nestedRouteBase input.program baseRuntime (depth + 1))
        (file.source (full root gives) value (MatchedApplyClosure calls) gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) initial heap args s bound result final :=
  runWith layout bodies (CheckedTable.File.inPlace callbacks) tables map linked placed contracts
    (CheckedTable.File.Applications.ofCallbacks callbacks pointers initial heap)
    member body lookup

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
