/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.FloatText.Bindings
public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# Counted Lean callers of the floating-point formatters

A caller may read its actual warm globals and call the other checked
functions in its file. Its two opaque formatters have fixed external
answers, and the C declarations that it uses have the matching contracts.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatText

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.Inline

open CertiLean.EndToEnd CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {input : Closing.Input} {file : CheckedTable.File input}
  {a : Answers} {used : Floats.Format → Bool} {value : Name → SourceValue}
  {apply : CheckedTable.Application} {gives : Source.Model.ForeignAnswers}
  {root : BlockAllocation} {heap : CertiLean.Runtime.Heap} {codes : Name → Value}
  {base : MpzGhost → Runtime.Interface} {inline : input.inlineClosure = true}

/-- There are no ordinary primitive calls or stored cells at either of
the names for which this table supplies an opaque formatter. -/
theorem rules (layout : file.Layout (table a) value) (linked : Linked input.program a used)
    (contracts : ContractLayer.IncludesOf (entries a used)
      (base (MpzGhost.withMalloc root heap).headed) (MpzGhost.withMalloc root heap).headed) :
    ∀ callee : JoinedCallee input.program (base (MpzGhost.withMalloc root heap).headed),
      CheckedTable.Refines (bindings a used) (table a) input.program
        (base (MpzGhost.withMalloc root heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        ((file.base value apply).withPartialApply file.globals) gives callee
        (file.tie codes root heap) (declarations a used) := by
  intro callee
  refine bindings_refine (MpzGhost.withMalloc_framed root heap) contracts ?_
    input.contains.nodup linked
  intro f args s t v called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    ((table a).name f) args s t v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh f)] at called
  exact Source.Model.Prim.not_of_not_mem (outside f).1 (vs := args)
    (s := s) (s' := t) (r := v) called

/-- The standard source of a module without closure applications, with
the selected answers for the two opaque formatters. -/
noncomputable def source (file : CheckedTable.File input) (a : Answers)
    (value : Name → SourceValue) (gives : Source.Model.ForeignAnswers) :=
  file.source (table a) value (Source.Model.primsAt file.smallTags).applyClosure gives

/-- Every typed call of a member whose body has been checked executes its
Clight function. The entry tie carries all warm cells and reference counts.
The C formatter is external and its output is the selected answer. -/
theorem runFile
    {layers : RouteLayers input.program (base (MpzGhost.withMalloc root heap).headed)
      (MpzGhost.withMalloc root heap).headed true}
    (layout : file.Layout (table a) value)
    (bodies : file.Bodies (table a) (bindings a used) value
      (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (linked : Linked input.program a used)
    (contracts : ContractLayer.IncludesOf (entries a used)
      (base (MpzGhost.withMalloc root heap).headed) (MpzGhost.withMalloc root heap).headed)
    (tables : ExternsUnit gives file.need base input file.members file.excluded)
    (map : RouteFunctions file.need true input.program base
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (closed : file.need.closures = false)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need base (source file a value gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) root heap args s bound result final := by
  refine CheckedTable.File.run layout bodies ?_ tables map
    (rules layout linked contracts) ?_ member body lookup
  · exact keepsInPlace ((Source.Model.routePrims_keepsInPlace _ _).withWarmCells _) _
  · intro on
    rw [closed] at on
    cases on

end CertiLean.CompCert.V318.Concrete.Runtime.FloatText
