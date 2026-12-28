/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.Check

/-!
# Checking the directory declaration

A directory read borrows the path string. The ordinary string and array
invariants are available if a declared operation already reads strings and
the checker has enabled arrays. Both conditions are checked on the file.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.Source.Model CertiLean.Source.Model.DirectoryRead

/-- One operation supplies all outcomes of the directory read. -/
def operations : List Unit := [()]

/-- The complete operation list for the directory layout check. -/
theorem all (op : Unit) : op ∈ operations := List.mem_singleton.mpr rfl

/-- The additional table and the ordinary tables have disjoint names. -/
theorem separateTables (root : SourceAddress) (gives : ForeignAnswers) (op : Unit) :
    (full root gives).name op ∉ CertiLean.Runtime.Primitives.tableNames := outside.2

/-- Detect a string-reading runtime definition by its actual C identifier. -/
def readsStrings (program : CheckedProgram) : Bool :=
  CallFamily.kinds.any fun kind => kind.all.any fun op =>
    (routeTable kind).readsStrings op &&
    (functionAt program.input.definitions (LP64ClightContext.sourceIdentifier (kind.symbol op))).isSome

/-- The ordinary tie supplies the path at every invocation. -/
theorem strings_of_check {program : CheckedProgram}
    (checked : readsStrings program = true) : RouteStrings program := by
  obtain ⟨kind, _, hit⟩ := List.any_eq_true.mp checked
  obtain ⟨op, _, valid⟩ := List.any_eq_true.mp hit
  obtain ⟨reads, someFn⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨fn, found⟩ := Option.isSome_iff_exists.mp someFn
  exact .inr ⟨kind, op, reads, _, fn, rfl, mem_of_functionAt found⟩

/-- The full Clight declaration including the parameter and result types. -/
def Matches (program : CheckedProgram) : Prop :=
  functionAt program.input.definitions (LP64ClightContext.sourceIdentifier row.symbol) =
    some (ForeignCalls.callee row)

/-- Every linked run uses the declaration and read invariants checked on this file. -/
theorem linked_of_check {program : CheckedProgram} {need : RouteConfig}
    (checked : Matches program) (arrays : need.arrays = true)
    (strings : readsStrings program = true) : Linked program need :=
  ⟨mem_of_functionAt checked, arrays, strings_of_check strings⟩

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
