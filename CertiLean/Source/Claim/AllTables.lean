/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Claim.ArrayCopy
import CertiLean.Source.Claim.ExactCall
import CertiLean.Source.Claim.CallFamily

/-!
# The primitives with the calls of all tables

The calls of standard externs outside the primitives come in tables: the `Array` table, the exported
`Nat` functions, the exact quotients and the runtime tables (`CallFamily`). A claim about a body
that may call any of them is over the primitives with the calls of all of them. The operations that
write an array do it on arrays with any number of references (`ArrayOp.countedTable`).

* `Primitives.withTables p`: the primitives `p` with the calls of every table. It is the one
  definition that names the tables of the claims over all of them.
* `Primitives.withTablesIf on p`: `p.withTables` when `on = true`, else `p`. A claim with this switch
  covers the modules with calls of the tables and those without at once.
* `ArrayOp.alone_of_withTables`, `NatCallOp.alone_of_withTables`, `ExactOp.alone_of_withTables`,
  `FamilyOp.alone_of_withTables`: at the name of an operation the calls over all tables are those
  over its own table. `ArrayOp.step_of_withTables` and the others: where `p` has no call of the name,
  such a call is a step of the operation.
* `Primitives.call_of_withTables`: at a name of no operation there are only the calls of `p`.
* `Primitives.tableNames`, `Primitives.call_of_notMem_tableNames`,
  `Primitives.notMem_primNames_of_mem_tableNames`: the names of all operations, which are no modeled
  externs.

Proof scope: none by itself.
-/

namespace CertiLean.Runtime

open Lean CertiLean.Source.Model

/-- The primitives `p` with the calls of every runtime table added to its calls. -/
def Primitives.withRuntimeTables (p : Primitives) : Primitives :=
  { p with
    call := fun function values state later result =>
      p.call function values state later result ∨
        ∃ kind : CallFamily, kind.table.Call function values state later result }

/-- The primitives `p` with the calls of every table of standard externs added to its calls: those
of the `Array` table, on arrays with any number of references, the exported `Nat` functions, the
exact quotients and the runtime tables. -/
def Primitives.withTables (p : Primitives) : Primitives :=
  ((p.withTable ArrayOp.countedTable).withNatCalls.withTable ExactOp.table).withRuntimeTables

/-- The primitives `p`, with the calls of every table of standard externs when `on = true`. Only the
calls depend on `on`. -/
def Primitives.withTablesIf (on : Bool) (p : Primitives) : Primitives :=
  { p with
    call :=
      match on with
      | true => p.withTables.call
      | false => p.call }

/-- **The source primitives of a claim of the counted route**: `prims`, at `externs = true` with the
calls of every table of standard externs, and at `smallTags = true` with a `cases` that reads only
tags below `2 ^ 32` (`primsAt`). A claim at `false` and `false` is over `prims`. -/
abbrev _root_.CertiLean.Source.Model.routePrims (externs smallTags : Bool) : Primitives :=
  (Source.Model.primsAt smallTags).withTablesIf externs

/-- **More calls of `p` give more calls over all tables.** -/
theorem Primitives.withTables_mono {p q : Primitives} {function : Name} {values : List Value}
    {state later : State} {result : Value}
    (le : p.call function values state later result → q.call function values state later result)
    (call : p.withTables.call function values state later result) :
    q.withTables.call function values state later result :=
  call.imp_left (Or.imp_left (Or.imp_left (Or.imp_left le)))

/-- A call of `p` with the `Array` table on arrays with one reference, the exported `Nat` functions,
the exact quotients and one runtime table is a call of `p` with all tables. -/
theorem Primitives.withTables_of_withTable {p : Primitives} {kind : RuntimeTable} {function : Name}
    {values : List Value} {state later : State} {result : Value}
    (call :
      ((p.withArrayCalls.withNatCalls.withTable ExactOp.table).withTable kind.table).call function
        values state later result) :
    p.withTables.call function values state later result :=
  call.imp (Or.imp_left (Or.imp_left (Or.imp_right fun ⟨op, same, step⟩ =>
    ⟨op, same, ArrayOp.CountedStep.of_step step⟩))) fun call => ⟨.fixed kind, call⟩

/-- A call of `p` is a call of `p` with all tables. -/
theorem Primitives.withTables_of_call {p : Primitives} {function : Name} {values : List Value}
    {state later : State} {result : Value} (call : p.call function values state later result) :
    p.withTables.call function values state later result :=
  .inl (.inl (.inl (.inl call)))

/-- A call of `p` is a call of `p` with all tables, when they are there. -/
theorem Primitives.withTablesIf_of_call {p : Primitives} (on : Bool) {function : Name}
    {values : List Value} {state later : State} {result : Value}
    (call : p.call function values state later result) :
    (p.withTablesIf on).call function values state later result := by
  cases on
  · exact call
  · exact withTables_of_call call

/-- **At a name of no operation of a table there are only the calls of `p`.** -/
theorem Primitives.call_of_withTables {p : Primitives} {function : Name}
    (notArray : ∀ op : ArrayOp, op.name ≠ function) (notNat : ∀ op : NatCallOp, op.name ≠ function)
    (notExact : ∀ op : ExactOp, op.name ≠ function)
    (notRuntime : ∀ (kind : CallFamily) (op : kind.Op), kind.table.name op ≠ function)
    {values : List Value} {state later : State} {result : Value}
    (call : p.withTables.call function values state later result) :
    p.call function values state later result := by
  rcases call with (((base | ⟨op, same, -⟩) | ⟨op, same, -⟩) | ⟨op, same, -⟩) | ⟨kind, op, same, -⟩
  · exact base
  · exact absurd same (notArray op)
  · exact absurd same (notNat op)
  · exact absurd same (notExact op)
  · exact absurd same (notRuntime kind op)

/-- The names of the operations of all tables. -/
def Primitives.tableNames : List Name :=
  ArrayOp.all.map ArrayOp.name ++ NatCallOp.all.map NatCallOp.name ++
    [ExactOp.nat.name, ExactOp.int.name] ++
      CallFamily.kinds.flatMap fun kind => kind.all.map kind.table.name

/-- The names in `tableNames` are the names of the operations of the tables. -/
theorem Primitives.mem_tableNames {name : Name} (listed : name ∈ tableNames) :
    (∃ op : ArrayOp, op.name = name) ∨ (∃ op : NatCallOp, op.name = name) ∨
      (∃ op : ExactOp, op.name = name) ∨
        ∃ (kind : CallFamily) (op : kind.Op), kind.table.name op = name := by
  simp only [tableNames, List.mem_append, List.mem_map, List.mem_flatMap] at listed
  rcases listed with ((⟨op, -, same⟩ | ⟨op, -, same⟩) | quotient) | ⟨kind, -, op, -, same⟩
  · exact .inl ⟨op, same⟩
  · exact .inr (.inl ⟨op, same⟩)
  · rcases List.mem_cons.mp quotient with same | rest
    · exact .inr (.inr (.inl ⟨.nat, same.symm⟩))
    · exact .inr (.inr (.inl ⟨.int, (List.mem_singleton.mp rest).symm⟩))
  · exact .inr (.inr (.inr ⟨kind, op, same⟩))

/-- No operation of a table is a modeled extern. -/
theorem Primitives.notMem_primNames_of_mem_tableNames {name : Name} (listed : name ∈ tableNames) :
    name ∉ CertiLean.Source.primNames := by
  rcases mem_tableNames listed with ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨op, rfl⟩ | ⟨kind, op, rfl⟩
  · exact op.name_not_mem
  · exact op.name_not_mem
  · exact op.name_outside.1
  · exact (kind.name_outside op).1

/-- **At a name outside `tableNames` there are only the calls of `p`.** -/
theorem Primitives.call_of_notMem_tableNames {p : Primitives} {function : Name}
    (other : function ∉ tableNames) {values : List Value} {state later : State} {result : Value}
    (call : p.withTables.call function values state later result) :
    p.call function values state later result := by
  simp only [tableNames, List.mem_append, not_or] at other
  obtain ⟨⟨⟨arrays, nats⟩, exacts⟩, runtime⟩ := other
  refine call_of_withTables (function := function) (fun op same => arrays ?_)
    (fun op same => nats ?_) (fun op same => exacts ?_) (fun kind op same => runtime ?_) call
  · exact same ▸ List.mem_map_of_mem (ArrayOp.mem_all op)
  · exact same ▸ List.mem_map_of_mem (NatCallOp.mem_all op)
  · subst same
    cases op <;> simp
  · exact List.mem_flatMap.mpr
      ⟨kind, kind.mem_kinds, same ▸ List.mem_map_of_mem (kind.mem_all op)⟩

end CertiLean.Runtime

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

variable {p : Primitives} {function : Name} {values : List Value} {state later : State}
  {result : Value}

/-- **At the name of an operation of the `Array` table the calls over all tables are those over this
table.** -/
theorem ArrayOp.alone_of_withTables {op : ArrayOp}
    (call : p.withTables.call op.name values state later result) :
    (p.withTable ArrayOp.countedTable).call op.name values state later result := by
  rcases call with ((array | ⟨op', same, -⟩) | ⟨op', same, -⟩) | ⟨kind, op', same, -⟩
  · exact array
  · exact absurd same (op'.name_ne_arrayOp op)
  · exact absurd same (op'.name_ne_arrayOp op)
  · exact absurd (same ▸ List.mem_map_of_mem (ArrayOp.mem_all op)) (kind.name_outside op').2.1

/-- **At the name of an exported `Nat` function the calls over all tables are those over this
table.** -/
theorem NatCallOp.alone_of_withTables {op : NatCallOp}
    (call : p.withTables.call op.name values state later result) :
    p.withNatCalls.call op.name values state later result := by
  rcases call with (((base | ⟨op', same, -⟩) | nat) | ⟨op', same, -⟩) | ⟨kind, op', same, -⟩
  · exact .inl base
  · exact absurd same.symm (op.name_ne_arrayOp op')
  · exact .inr nat
  · exact absurd same (op'.name_ne_natCallOp op)
  · exact absurd (same ▸ List.mem_map_of_mem (NatCallOp.mem_all op)) (kind.name_outside op').2.2.1

/-- **At the name of an exact quotient the calls over all tables are those over this table.** -/
theorem ExactOp.alone_of_withTables {op : ExactOp}
    (call : p.withTables.call op.name values state later result) :
    (p.withTable ExactOp.table).call op.name values state later result := by
  rcases call with (((base | ⟨op', same, -⟩) | ⟨op', same, -⟩) | exact) | ⟨kind, op', same, -⟩
  · exact .inl base
  · exact absurd same.symm (op.name_ne_arrayOp op')
  · exact absurd same.symm (op.name_ne_natCallOp op')
  · exact .inr exact
  · exact absurd (same ▸ by cases op <;> simp) (kind.name_outside op').2.2.2.1

/-- **At the name of an operation of a runtime table the calls over all tables are those over this
table.** An operation of two runtime tables has the same step in both. -/
theorem FamilyOp.alone_of_withTables (row : FamilyOp)
    (call : p.withTables.call (row.kind.table.name row.op) values state later result) :
    (p.withTable row.kind.table).call (row.kind.table.name row.op) values state later result := by
  have outside := row.kind.name_outside row.op
  rcases call with
    (((base | ⟨op', same, -⟩) | ⟨op', same, -⟩) | ⟨op', same, -⟩) | ⟨kind, op', same, step⟩
  · exact .inl base
  · exact absurd (same ▸ List.mem_map_of_mem (ArrayOp.mem_all op')) outside.2.1
  · exact absurd (same ▸ List.mem_map_of_mem (NatCallOp.mem_all op')) outside.2.2.1
  · exact absurd (same ▸ by cases op' <;> simp [ExactOp.table]) outside.2.2.2.1
  · exact .inr ⟨row.op, rfl, (CallFamily.same_step_of_name same).2.2 ▸ step⟩

/-- **A call of an operation of the `Array` table is its step** over all tables, on arrays with any
number of references, where `p` has no call of its name. -/
theorem ArrayOp.step_of_withTables {op : ArrayOp} (named : function = op.name)
    (stuck : ∀ values state later result, ¬ p.call function values state later result)
    (call : p.withTables.call function values state later result) :
    op.CountedStep values state later result := by
  subst named
  exact (ArrayOp.countedTable.call_withTable_of_stuck op stuck).mp
    (ArrayOp.alone_of_withTables call)

/-- **A call of an exported `Nat` function is its step** over all tables, where `p` has no call of
its name. -/
theorem NatCallOp.step_of_withTables {op : NatCallOp} (named : function = op.name)
    (stuck : ∀ values state later result, ¬ p.call function values state later result)
    (call : p.withTables.call function values state later result) :
    op.Step values state later result := by
  subst named
  exact (NatCallOp.table.call_withTable_of_stuck op stuck).mp (NatCallOp.alone_of_withTables call)

/-- **A call of an exact quotient is its step** over all tables, where `p` has no call of its
name. -/
theorem ExactOp.step_of_withTables {op : ExactOp} (named : function = op.name)
    (stuck : ∀ values state later result, ¬ p.call function values state later result)
    (call : p.withTables.call function values state later result) :
    op.Step values state later result := by
  subst named
  exact (ExactOp.table.call_withTable_of_stuck op stuck).mp (ExactOp.alone_of_withTables call)

/-- **A call of an operation of a runtime table is its step** over all tables, where `p` has no
call of its name. -/
theorem FamilyOp.step_of_withTables (row : FamilyOp)
    (named : function = row.kind.table.name row.op)
    (stuck : ∀ values state later result, ¬ p.call function values state later result)
    (call : p.withTables.call function values state later result) :
    row.kind.table.Step row.op values state later result := by
  subst named
  exact (row.kind.table.call_withTable_of_stuck row.op stuck).mp (row.alone_of_withTables call)

/-- The operation of a deterministic table retains its own call relation. -/
theorem RuntimeOp.alone_of_withTables (row : RuntimeOp)
    (call : p.withTables.call (row.kind.table.name row.op) values state later result) :
    (p.withTable row.kind.table).call (row.kind.table.name row.op) values state later result :=
  FamilyOp.alone_of_withTables ⟨.fixed row.kind, row.op⟩ call

/-- The step at a deterministic operation follows by specializing the general lookup. -/
theorem RuntimeOp.step_of_withTables (row : RuntimeOp)
    (named : function = row.kind.table.name row.op)
    (stuck : ∀ values state later result, ¬ p.call function values state later result)
    (call : p.withTables.call function values state later result) :
    row.kind.table.Step row.op values state later result :=
  FamilyOp.step_of_withTables ⟨.fixed row.kind, row.op⟩ named stuck call

end CertiLean.Source.Model
