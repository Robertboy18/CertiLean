/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ArrayLinear
public import CertiLean.Source.Claim.ByteArrayRead
public import CertiLean.Source.Claim.ByteWrite
public import CertiLean.Source.Claim.FloatRead
public import CertiLean.Source.Claim.FreshBytes
public import CertiLean.Source.Claim.FreshCall
public import CertiLean.Source.Claim.IPCall
public import CertiLean.Source.Claim.NameCall
public import CertiLean.Source.Claim.NumberCall
public import CertiLean.Source.Claim.OwnedCall
public import CertiLean.Source.Claim.PanicCall
public import CertiLean.Source.Claim.PromiseCall
public import CertiLean.Source.Claim.RefCall
public import CertiLean.Source.Claim.ScalarExport
public import CertiLean.Source.Claim.StringTests
public import CertiLean.Source.Claim.StringWrite
public import CertiLean.Source.Claim.WaitCall

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Runtime call tables

A body certificate stores the precise operation at each call. The proof for the whole
body selects one table. If a declaration occurs in two tables, both must agree on
its C symbol, erased arguments and source step.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- The source tables handled by the common runtime-call rule. -/
inductive RuntimeTable where
  | bytes
  | floats
  | writes
  | numbers
  | ip
  | scalars
  | names
  | panics
  | refs
  | stringWrites
  | freshBytes
  | stringTests
  | arrayMarks
  | allocations
  | owners
  | promises
  | waits
  deriving DecidableEq

namespace RuntimeTable

/-- The runtime tables, in the order of the constructors. Everything that ranges over all tables reads
this list. -/
def kinds : List RuntimeTable :=
  [.bytes, .floats, .writes, .numbers, .ip, .scalars, .names, .panics, .refs, .stringWrites,
    .freshBytes, .stringTests, .arrayMarks, .allocations, .owners, .promises, .waits]

/-- Every runtime table is in `kinds`. -/
theorem mem_kinds (kind : RuntimeTable) : kind ∈ kinds := by
  cases kind <;> simp [kinds]

/-- The operations in one table. -/
def Op : RuntimeTable → Type
  | .bytes => ByteArrayOp
  | .floats => FloatOp
  | .writes => ByteWriteOp
  | .numbers => NumberOp
  | .ip => IPOp
  | .scalars => ScalarOp
  | .names => NameOp
  | .panics => PanicOp
  | .refs => RefOp
  | .stringWrites => StringWriteOp
  | .freshBytes => FreshBytesOp
  | .stringTests => StringTestOp
  | .arrayMarks => ArrayHeaderOp
  | .allocations => FreshCall
  | .owners => OwnedOp
  | .promises => PromiseOp
  | .waits => WaitOp

/-- The source steps and their C presentations. -/
def table : (kind : RuntimeTable) → CallTable kind.Op
  | .bytes => ByteArrayOp.table
  | .floats => FloatOp.table
  | .writes => ByteWriteOp.table
  | .numbers => NumberOp.table
  | .ip => IPOp.table
  | .scalars => ScalarOp.table
  | .names => NameOp.table
  | .panics => PanicOp.table
  | .refs => RefOp.table
  | .stringWrites => StringWriteOp.table
  | .freshBytes => FreshBytesOp.table
  | .stringTests => StringTestOp.table
  | .arrayMarks => ArrayHeaderOp.table
  | .allocations => FreshCall.table
  | .owners => OwnedOp.table
  | .promises => PromiseOp.table
  | .waits => WaitOp.table

/-- The finite list used to resolve a declaration. -/
def all : (kind : RuntimeTable) → List kind.Op
  | .bytes => ByteArrayOp.all
  | .floats => FloatOp.all
  | .writes => ByteWriteOp.all
  | .numbers => NumberOp.all
  | .ip => IPOp.all
  | .scalars => ScalarOp.all
  | .names => NameOp.all
  | .panics => PanicOp.all
  | .refs => RefOp.all
  | .stringWrites => StringWriteOp.all
  | .freshBytes => FreshBytesOp.all
  | .stringTests => StringTestOp.all
  | .arrayMarks => ArrayHeaderOp.all
  | .allocations => FreshCall.all
  | .owners => OwnedOp.all
  | .promises => PromiseOp.all
  | .waits => WaitOp.all

/-- Searching each list covers every operation of the corresponding table. -/
theorem mem_all (kind : RuntimeTable) (op : kind.Op) : op ∈ kind.all := by
  cases kind with
  | bytes => exact ByteArrayOp.mem_all op
  | floats => exact FloatOp.mem_all op
  | writes => exact ByteWriteOp.mem_all op
  | numbers => exact NumberOp.mem_all op
  | ip => exact IPOp.mem_all op
  | scalars => exact ScalarOp.mem_all op
  | names => exact NameOp.mem_all op
  | panics => exact PanicOp.mem_all op
  | refs => exact RefOp.mem_all op
  | stringWrites => exact StringWriteOp.mem_all op
  | freshBytes => exact FreshBytesOp.mem_all op
  | stringTests => exact StringTestOp.mem_all op
  | arrayMarks => exact ArrayHeaderOp.mem_all op
  | allocations => exact FreshCall.mem_all op
  | owners => exact OwnedOp.mem_all op
  | promises => exact PromiseOp.mem_all op
  | waits => exact WaitOp.mem_all op

section Lookup

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq

/-- These names introduce no new step at a primitive, ordinary array call,
natural number operation or exact quotient. -/
theorem name_outside (kind : RuntimeTable) (op : kind.Op) :
    kind.table.name op ∉ primNames ∧ kind.table.name op ∉ ArrayOp.all.map ArrayOp.name ∧
    kind.table.name op ∉ NatCallOp.all.map NatCallOp.name ∧
    kind.table.name op ∉ [ExactOp.nat.name, ExactOp.int.name] ∧
    kind.table.name op ≠ ``ByteArray.mk := by
  cases kind with
  | bytes => exact ByteArrayOp.name_outside op
  | floats => change FloatOp at op; cases op <;> decide +kernel
  | writes =>
    change ByteWriteOp at op
    cases op with
    | read op => exact ByteArrayOp.name_outside op
    | getBang | empty | push | copySlice => decide +kernel
  | numbers =>
    change NumberOp at op
    cases op with
    | toInt kind => cases kind <;> decide +kernel
    | ofNatLT w => rcases w with (_ | _ | _ | _ | _) | _ | _ <;> decide +kernel
    | mixHash w => cases w <;> decide +kernel
    | platformFlag q => cases q <;> decide +kernel
    | constant q => cases q <;> decide +kernel
    | _ => decide +kernel
  | ip =>
    change IPOp at op
    cases op with
    | parse p | render p => cases p <;> decide +kernel
  | scalars => change ScalarOp at op; cases op <;> decide +kernel
  | names => change NameOp at op; cases op <;> decide +kernel
  | panics => change PanicOp at op; cases op; decide +kernel
  | refs =>
    change RefOp at op
    cases op with
    | make k => cases k <;> decide +kernel
    | get | swap | take | put | token => decide +kernel
  | stringWrites => change StringWriteOp at op; cases op <;> decide +kernel
  | freshBytes => change FreshBytesOp at op; cases op <;> decide +kernel
  | stringTests => change StringTestOp at op; cases op <;> decide +kernel
  | arrayMarks => change ArrayHeaderOp at op; cases op <;> decide +kernel
  | allocations =>
    change FreshCall at op
    cases op with
    | floatArray => decide +kernel
    | build q => cases q <;> decide +kernel
  | owners => change OwnedOp at op; cases op <;> decide +kernel
  | promises => change PromiseOp at op; cases op <;> decide +kernel
  | waits => change WaitOp at op; cases op <;> decide +kernel

/-- Two tables that contain a declaration are the same one, or the two byte array tables, which have the immutable
reads in common. -/
theorem same_table_of_name {a b : RuntimeTable} {x : a.Op} {y : b.Op}
    (same : a.table.name x = b.table.name y) :
    a = b ∨ a = .bytes ∧ b = .writes ∨ a = .writes ∧ b = .bytes := by
  have agree : ∀ f ∈ a.all.map a.table.name, f ∈ b.all.map b.table.name →
      a = b ∨ a = .bytes ∧ b = .writes ∨ a = .writes ∧ b = .bytes := by
    cases a <;> cases b <;> decide +kernel
  exact agree _ (List.mem_map_of_mem (a.mem_all x)) (same ▸ List.mem_map_of_mem (b.mem_all y))

/-- Two tables that contain a declaration agree on its symbol, erasure mask
and semantic step. -/
theorem same_step_of_name {a b : RuntimeTable} {x : a.Op} {y : b.Op}
    (same : a.table.name x = b.table.name y) :
    a.table.symbol x = b.table.symbol y ∧ a.table.dropped x = b.table.dropped y ∧
      a.table.Step x = b.table.Step y := by
  rcases same_table_of_name same with eq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases eq
    cases a.table.name_inj same
    exact ⟨rfl, rfl, rfl⟩
  · have eq : ByteWriteOp.read x = y := ByteWriteOp.name_inj same
    cases eq
    exact ⟨rfl, rfl, rfl⟩
  · have eq : ByteWriteOp.read y = x := ByteWriteOp.name_inj same.symm
    cases eq
    exact ⟨rfl, rfl, rfl⟩

/-- A name absent from each of the three earlier layers has only primitive calls. -/
theorem call_of_outside {p : Primitives} {f : Name} {vs : List Value} {s s' : State} {r : Value}
    (arrays : f ∉ ArrayOp.all.map ArrayOp.name) (nats : f ∉ NatCallOp.all.map NatCallOp.name)
    (exacts : f ∉ [ExactOp.nat.name, ExactOp.int.name])
    (call : (p.withArrayCalls.withNatCalls.withTable ExactOp.table).call f vs s s' r) :
    p.call f vs s s' r := by
  rcases call with ((base | ⟨x, eq, -⟩) | ⟨y, eq, -⟩) | ⟨z, eq, -⟩
  · exact base
  · exact absurd (eq ▸ List.mem_map_of_mem (ArrayOp.mem_all x)) arrays
  · exact absurd (eq ▸ List.mem_map_of_mem (NatCallOp.mem_all y)) nats
  · apply False.elim
    apply exacts
    rw [← eq]
    cases z <;> simp [ExactOp.table]

/-- A call at this name in the earlier layers must already come from the primitive calls. -/
theorem call_of_withExacts (kind : RuntimeTable) {p : Primitives} {op : kind.Op} {f : Name}
    (named : f = kind.table.name op) {vs : List Value} {s s' : State} {r : Value}
    (call : (p.withArrayCalls.withNatCalls.withTable ExactOp.table).call f vs s s' r) :
    p.call f vs s s' r := by
  subst f
  have out := kind.name_outside op
  exact call_of_outside out.2.1 out.2.2.1 out.2.2.2.1 call

/-- Lookup by the UTF-8 bytes of the declaration name. -/
def lookup? {α : Type} (t : CallTable α) (ops : List α) (name : Name) : Option α :=
  ops.find? fun op => t.name op == name

end Lookup

theorem lookup_name {α : Type} {t : CallTable α} {ops : List α} {name : Name} {op : α}
    (found : lookup? t ops name = some op) : t.name op = name := by
  have named := List.find?_some found
  rw [CertiLean.EmitC.Utf8.Name.bytesBEq_eq] at named
  exact beq_iff_eq.mp named

/-- The operation found by the check is the operation it names. -/
def ofName? (kind : RuntimeTable) (name : Name) : Option kind.Op :=
  lookup? kind.table kind.all name

/-- The lookup compares Lean identifiers by their UTF-8 bytes. -/
theorem name_of_ofName? {kind : RuntimeTable} {name : Name} {op : kind.Op}
    (found : kind.ofName? name = some op) : kind.table.name op = name :=
  lookup_name (t := kind.table) found

end RuntimeTable

/-- A call selected by the validator records both its family and its operation. -/
structure RuntimeOp where
  kind : RuntimeTable
  op : kind.Op

end CertiLean.Source.Model
