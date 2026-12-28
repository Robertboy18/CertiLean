/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Slots
public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# A counted file with persistent-cell operations

Keep the actual declarations and normal arithmetic headers, with the source
table of persistent reads and exchanges. The file does not apply closures.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

variable {input : Closing.Input}

/-- The ordinary primitive operations, the installed statics and cells,
and the two returning actions on persistent references. -/
noncomputable def source (file : CheckedTable.File input) (value : Name → SourceValue) :=
  (file.base value (Source.Model.primsAt file.smallTags).applyClosure).withTable table

/-- The recursive source relation uses the declarations that were actually recorded. -/
noncomputable def prims (file : CheckedTable.File input) (value : Name → SourceValue) :=
  (source file value).closeCallsAt file.globals file.declarations

/-- Refinement at the actual entry world, keeping the slots through every call
and returning the ordinary original result relation on the C value and state. -/
def Runs (file : CheckedTable.File input) (value : Name → SourceValue)
    (codes : Name → Value) (base : MpzGhost → Runtime.Interface)
    (fn : Clight.Function) (decl : Decl .impure) (body : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    (args : List SourceValue) (state bound : CertiLean.Runtime.State) (result : SourceValue)
    (final : CertiLean.Runtime.State),
    ParametersTyped decl.params.toList args →
    bindParams (CertiLean.Runtime.model (prims file value)) decl.params.toList args
      (Source.Model.enter state) = some bound →
    Exec (CertiLean.Runtime.model (prims file value)) .empty bound body (.returned result final) →
    ClightCallRunAtWarm (WithCounts 0 (Along (file.tie codes entry heap)))
      (file.warm value) input.program (base (MpzGhost.withMalloc entry heap).headed)
      Program.GeneratedMainInlineHeader.identifiers.projection fn
      (GeneratedValueType · decl.type) (nonvoidEntries decl.params.toList args) state
      (Source.Model.leave state final) result

end CertiLean.Tactic.Certify.PersistentRef
