/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushStep
public import CertiLean.Tactic.Certify.CheckedTable.Local

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Recursive programs with binary64 appends

The body checker follows the emitted branches, including their unbox,
projection and recursive call instructions. A successful check yields a
simulation for arbitrary typed arguments. The initial state may contain
additional buffers or aliases.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open Contract (floatArrayPushEntry)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The extra operation has no competing registered meaning. -/
theorem outside (op : Unit) :
    floatTable.name op ∉ CertiLean.Source.primNames ∧
    floatTable.name op ∉ CertiLean.Runtime.Primitives.tableNames := by
  cases op
  decide +kernel

variable {input : Closing.Input} {file : CheckedTable.File input} {value : Name → SourceValue}
  {root : BlockAllocation} {heap : CertiLean.Runtime.Heap} {codes : Name → Value}
  {base : MpzGhost → Runtime.Interface} {inline : input.inlineClosure = true}

/-- Calls use the registered operation on the current heap. The call
relation does not assign a particular answer to any recursive call. -/
noncomputable def source (file : CheckedTable.File input) (value : Name → SourceValue) :=
  file.localSource floatTable value (Source.Model.primsAt file.smallTags).applyClosure

/-- Recover the operation's preservation law from the actual decrement
and allocation in each step. -/
theorem safe : (source file value).KeepsInPlace :=
  CheckedTable.keepsInPlace
    ((Source.Model.prims_keepsInPlace.withSmallTags _).withWarmCells _)
    (fun _ _ _ _ _ call => changes call)

/-- Check every call of any declared member. The program lookup and the
runtime contract refer to the same typed external, at all reference counts. -/
theorem runFile
    {layers : RouteLayers input.program (base (MpzGhost.withMalloc root heap).headed)
      (MpzGhost.withMalloc root heap).headed true}
    (layout : file.Layout floatTable value)
    (bodies : file.Bodies floatTable bindings value
      (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (linked : functionAt input.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_push") = some floatArrayPushEntry.fundef)
    (contracts : ContractLayer.IncludesOf [floatArrayPushEntry]
      (base (MpzGhost.withMalloc root heap).headed) (MpzGhost.withMalloc root heap).headed)
    (reads : file.need.floats = true) (closed : file.need.closures = false)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn)
    (args s bound result final) (typed : ParametersTyped d.params.toList args)
    (params : bindParams (CertiLean.Runtime.model
      ((source file value).closeCallsAt file.globals file.declarations))
      d.params.toList args (Source.Model.enter s) = some bound)
    (execution : Exec (CertiLean.Runtime.model
      ((source file value).closeCallsAt file.globals file.declarations)) .empty
      bound code (.returned result final)) :
    ClightCallRunAtWarm (WithCounts 0 (Invariant file.need codes (RouteStrings input.program)
      (MpzGhost.withMalloc root heap).headed root)) (file.warm value) input.program
      (base (MpzGhost.withMalloc root heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection fn (GeneratedValueType · d.type)
      (nonvoidEntries d.params.toList args) s (Source.Model.leave s final) result := by
  have framed := (MpzGhost.withMalloc_framed root heap).headed
  refine CheckedTable.File.runLocal (definitions := input.program.input.definitions)
    (gives := .none) layout bodies internal closed safe
    (steps framed) (fun held => held.1) ?_ member body lookup args s bound result final typed
    params execution
  intro callee
  refine refines reads framed input.contains.nodup linked contracts layout.outside ?_
  intro vs before after v called
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    (floatTable.name ()) vs before after v at called
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.fresh ())] at called
  exact Source.Model.Prim.not_of_not_mem (outside ()).1 (vs := vs)
    (s := before) (s' := after) (r := v) called

end CertiLean.Tactic.Certify.ScalarPush
