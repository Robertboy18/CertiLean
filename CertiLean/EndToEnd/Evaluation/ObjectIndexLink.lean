/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation.Assembly
public import CertiLean.Program.Certificate.FunctionMember
public import CertiLean.Simulation.Concrete.Cases.ObjectIndexCaller

import all CertiLean.EndToEnd.Evaluation.Assembly

/-!
# Linking the object-index caller

The two lookups are checked on the lowered translation unit. Assembly preserves the caller's
internal definition, while the link certificate supplies the callee's header slice in the very
same program. No separate evaluation or link with an empty initializer list is needed.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectIndexTarget

open CompCert.V318 Concrete Concrete.Runtime IsScalarRuntimeLayer EndToEnd GeneratedMain

/-- Use the LP64 inline-closure header with the translation unit's imported initializers. -/
def config (imports : List String) : Config := { Config.lp64InlineClosure with importedInitializers := imports }

/-- Look up the exact internal caller and unary `lean_obj_tag_nat` body, not just their symbols. -/
structure Lookups (unit : ToClight.LoweredTranslationUnit) (caller : Clight.Ident) (fn : Clight.Function) : Prop where
  caller_eq : unit.definitions.find? (·.1 == caller) = some (caller, .function (.internal fn))
  wrapper_eq : unit.definitions.find? (·.1 == symbol) = some wrapperEntry

variable {imports : List String} {evaluation : Evaluation} {recording : Recording}
  (linked : (config imports).Linked evaluation.lowered) (valid : evaluation.Valid (config imports) recording)

include valid

/-- Transport the certified header slice to the linked checked program and retain the unary callee. -/
theorem linkedBindings (member : wrapperEntry ∈ evaluation.lowered.definitions) : Bindings linked.program := by
  let cert := linked.certificate valid
  have built : InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok linked.header := linked.header_eq
  have same : cert.lp64_headerCheckedProgram imports built = linked.program := by
    suffices ∀ left right : CheckedProgram, left.input = right.input → left = right from this _ _ rfl
    rintro ⟨_, _, checked⟩ ⟨_, _, checked'⟩ rfl
    cases Except.ok.inj (checked.symm.trans checked')
    rfl
  exact ⟨Program.assemble_loweredDefinition_mem _ _ _ _ _ _ member linked.assemble_eq,
    same ▸ clight1ObjectTagNatSlice_of_certificate cert imports built⟩

/-- Resolve the caller at offset zero and run that same function under the external scalar-test
semantics. Both conclusions refer to `linked.program`. -/
theorem linkedRun {caller fn layout} (checks : Lookups evaluation.lowered caller fn)
    (matched : Layout.Matches layout fn) {runtime : Concrete.Runtime.Interface} (included : Includes runtime)
    (ignored : List CertiLean.Runtime.Value) (arity : layout.ignored.length = ignored.length)
    {state value tag} (read : Source.Model.objectTag? state value = some tag)
    {resultTyped : CertiLean.Runtime.Value → Prop} (typed : resultTyped (.tagged tag)) :
    (∃ block, (Global.ofProgram linked.program.input).findSymbol caller = some block ∧
      (Global.ofProgram linked.program.input).findFunction (.pointer block Offset.zero) = some (.internal fn)) ∧
    ClightCallRun linked.program runtime headerIds.projection fn resultTyped (ignored ++ [value]) state state
      (.tagged tag) :=
  ⟨Program.assemble_internalFunction_resolution (List.mem_of_find?_eq_some checks.caller_eq) linked.assemble_eq,
   clightCallRun included (linkedBindings linked valid (List.mem_of_find?_eq_some checks.wrapper_eq)) matched
     ignored arity read typed⟩

end CertiLean.EmitC.ObjectIndexTarget
