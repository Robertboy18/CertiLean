/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Run
public import CertiLean.Tactic.Certify.Directory.Linked
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.CheckedTable.Reached

/-!
# Directory reads at reached caller memories

The ordinary reached-memory premise supplies the warm statics and the
once cells. The extra address identifies the runtime's persistent empty
array. No assumption is made about a listing or its result.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model.DirectoryRead

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {root : SourceAddress} {slot : Block} {value : Name → SourceValue}
  {gives : Source.Model.ForeignAnswers} {base : MpzGhost → Runtime.Interface}
  {inline : input.inlineClosure = true} {codes : Name → Value}

/-- A directory call adds one entry at the fixed empty-array slot. -/
def entries (slot : Block) (gives : Source.Model.ForeignAnswers) : List Contract.Entry :=
  [complete slot gives]

/-- The root and all its helpers run without a callback premise when none
of the bodies builds or applies a closure. -/
theorem reached
    (layout : file.Layout (full root gives) value)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (full root gives) bindings value
        (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (linked : Linked input.program file.need)
    (layers : ∀ ghost, RouteLayers input.program (base ghost) ghost true)
    (contracts : ∀ ghost, ContractLayer.IncludesOf (entries slot gives) (base ghost) ghost)
    (tables : ExternsUnit gives file.need base input file.members file.excluded)
    (map : RouteFunctions file.need true input.program base
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (closed : file.need.closures = false)
    (found : member ∈ file.members)
    (lookup : file.functions member.declaration.name = some member.function)
    {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (premise : ReachedPremise file.need (file.warm value) held) :
    CountedStaticReachedRunsAt codes input.program
      (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((source file root value gives).closeCallsAt file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved allocation memory => held s reserved allocation memory ∧
        Placed root slot allocation) member.function member.declaration member.code := by
  apply CheckedTable.File.reached (T := full root gives) (gives := gives)
    (apply := (Source.Model.primsAt file.smallTags).applyClosure) premise (Placed root slot)
  intro initial placed heap
  have checked := bodies (layers (MpzGhost.withMalloc initial heap).headed)
  exact runFile layout checked linked placed (contracts _) tables map closed
    (List.mem_map_of_mem (f := Closing.Input.declaration) found) (checked.code found) lookup

/-- Higher-order callers preserve all callback obligations, including the
nesting depth. Ordinary calls use the original runtime at that depth. -/
theorem reachedWithCallbacks {calls : SourceCalls} {depth : Nat}
    (layout : file.Layout (full root gives) value)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
        (layers : RouteLayers input.program target ghost true),
      file.Bodies (full root gives) bindings value (MatchedApplyClosure calls) inline layers)
    (linked : Linked input.program file.need)
    (layers : ∀ ghost, RouteLayers input.program (base ghost) ghost true)
    (contracts : ∀ ghost, ContractLayer.IncludesOf (entries slot gives) (base ghost) ghost)
    (tables : ExternsUnit gives file.need base input file.members file.excluded)
    (map : RouteFunctions file.need true input.program base
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (pointers : CodePointers input.program (input.resolved.context input.runtime) codes)
    (callbacks : file.Callbacks value base codes calls depth)
    (found : member ∈ file.members)
    (lookup : file.functions member.declaration.name = some member.function)
    {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (premise : ReachedPremise file.need (file.warm value) held) :
    CountedStaticReachedRunsAt codes input.program
      (fun entry heap => nestedRouteBase input.program base (depth + 1)
        (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection
      ((file.source (full root gives) value (MatchedApplyClosure calls) gives).closeCallsAt
        file.globals file.declarations)
      (nonvoidEntries member.declaration.params.toList)
      (fun s reserved allocation memory => held s reserved allocation memory ∧
        Placed root slot allocation) member.function member.declaration member.code := by
  apply CheckedTable.File.reached premise (Placed root slot)
  intro initial placed heap
  have checked := bodies (RouteLayers.nested layers (depth + 1)
    (MpzGhost.withMalloc initial heap).headed)
  exact runMember layout checked linked placed (nestedRouteBase_contracts contracts _ _)
    ⟨nestedRouteBase_contracts tables.contracts _, nestedRouteBase_contracts tables.arrays _,
      tables.defined, tables.outside⟩
    (map.nested (externs := .tables gives) _) pointers callbacks
    (List.mem_map_of_mem (f := Closing.Input.declaration) found) (checked.code found) lookup

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
