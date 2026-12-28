/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.IOBytes
public import CertiLean.Tactic.Certify.Publication.IOStarted

/-! # A counted initializer of a two-field reference

The supplier uses its own ordered startup, recorded calls and contract
requirements. The reader can use a different file and a different block
map. Only the registered name and symbol have to agree.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model

/-- The data recovered from a supplier's ordered initializer proof,
its built-memory refinement and the two positive moduli in its code. -/
structure Supplier where
  input : Closing.Input
  asked : List Contract.Entry
  need : RouteNeeds
  more : RouteConfig
  plan : StaticPlan
  names : List (Name × String)
  units : ForeignAnswers → List CellUnit
  order : ForeignAnswers → InitializerOrder
  inits : List (Name × Clight.Ident)
  members : List Closing.Input
  pointers : List (Name × Clight.Ident)
  cells : List (Name × Expr × Clight.Ident × Clight.Ident)
  smallTags : Bool
  op : ForeignOp
  first : Nat
  second : Nat
  fuel : Nat
  start : SourceAddress

namespace Supplier

variable (f : Supplier)

/-- The two immediate generator fields computed from the word. -/
def fields (n : Nat) : List Nat := [n % f.first + 1, (n / f.first) % f.second + 1]

/-- Replay the prerequisites in their certified order to read back the
first address available to the supplier. Zero denotes replay failure. -/
noncomputable def frontier (fuel : Nat) (plan : StaticPlan) (items : List Surface.ExternalItem)
    (names : List (Name × String)) (units : List CellUnit) : Nat :=
  match CellReplay.run fuel (names.map Prod.fst) (plan.value items names)
      (CellReplay.Cached.ofState plan.replayState) units with
  | none => 0
  | some (_, v) => v.next

/-- The warm pointers and once cells, in the supplying file. -/
def warm (value : Name → SourceValue) :=
  Closing.TablesWarm f.members f.input.program.input f.pointers f.cells value

/-- One erased world argument is omitted by the C emitter. -/
def initial (s : CertiLean.Runtime.State) :=
  match f.input.declaration.params.toList with
  | [p] => (Source.Model.enter s).write p.fvarId .erased
  | _ => s

/-- Reuse the source body evaluator. Only the calls, body and primitive
switches are read by the evaluator, which never marks a once cell here. -/
def unit (gives : ForeignAnswers) : CellUnit :=
  let d := f.input.declaration
  let i := LP64ClightContext.sourceIdentifier f.input.definition.name
  ⟨(d.name, d.type, i, i), f.input.code, f.members.map Closing.Input.declaration,
    f.pointers, f.cells, .tables gives, f.smallTags⟩

/-- The actual primitives of the linked supplier, including the
warm-cell precedence and the table of admitted answers. -/
def primitives (gives : ForeignAnswers) (value : Name → SourceValue) :=
  ((routePrims (.tables gives) f.smallTags).withWarmCells
    (Closing.tablesStored f.pointers f.cells value)).closeCalls
      (f.members.map Closing.Input.declaration)

/-- Replay the checked function body with one explicit answer. -/
def run (gives : ForeignAnswers) (value : Name → SourceValue)
    (s : CertiLean.Runtime.State) (x : Answer) :=
  replay (f.unit gives) (Closing.tablesStored f.pointers f.cells value) f.op 8 x (f.initial s)

/-- Only the wrapper and its two children are inspected on success. -/
def observe (p : CertiLean.Runtime.State × SourceValue) :=
  (p.2, p.1.next, p.1.heap (f.start + 1), p.1.heap (f.start + 3), p.1.heap (f.start + 2))

/-- The guards are explicit because the UInt64 conversion and the
natural arithmetic in the source model operate on small numbers. -/
def SuccessCheck : Prop :=
  ∀ (gives : ForeignAnswers) (value : Name → SourceValue) (s : CertiLean.Runtime.State)
      (a b c d e g h i : UInt8) (capacity : Nat),
    let n := (decoded a b c d e g h i).toNat
    n < bound → n / f.first < bound → n % f.first < bound →
      n / f.first % f.second < bound → n % f.first + 1 < bound →
      n / f.first % f.second + 1 < bound →
    (f.run gives value {s with next := f.start} (bytes capacity [a,b,c,d,e,g,h,i])).map
      f.observe = some (CertiLean.Runtime.Value.heap (f.start + 1), f.start + 4,
        some (success (f.start + 3)), some (CellKind.ref.object (.heap (f.start + 2))),
        some (record 0 (f.fields n)))

/-- Check an IO error wrapper at the returned address, wherever its
payload allocations have left the wrapper. -/
def failure (p : CertiLean.Runtime.State × SourceValue) : Bool :=
  match p.2 with
  | .heap a =>
    match p.1.heap a with
    | some o =>
      match o.payload with
      | .constructor [_] [] [] => o.header.tag == 1
      | _ => false
    | _ => false
  | _ => false

/-- The checked result really is a one-field error constructor. -/
theorem failure_sound {s t : CertiLean.Runtime.State} {v : SourceValue}
    (ok : failure (t, v) = true) :
    ∃ r, v = .heap r ∧ Failed (Source.Model.leave s t) r := by
  cases v <;> try contradiction
  rename_i a
  refine ⟨a, rfl, ?_⟩
  unfold failure at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨_, _, by assumption, beq_iff_eq.mp ok, by assumption⟩

/-- The same final error test for each allocation shape. -/
def ErrorCheck : Prop :=
  ∀ (gives : ForeignAnswers) (value : Name → SourceValue) (s : CertiLean.Runtime.State)
      (e : Answer), ErrorData e →
    (f.run gives value {s with next := f.start} (.node 1 [e] [])).map failure = some true

/-- The five cases exhaust all error constructors. The strings, scalar
bytes and record tags are symbolic throughout the replay. -/
theorem errorCheck
    (immediate : ∀ gives value (s : CertiLean.Runtime.State),
      (f.run gives value {s with next := f.start}
        (.node 1 [.tagged IO.Error.unexpectedEof.ctorIdx] [])).map failure = some true)
    (detail : ∀ gives value (s : CertiLean.Runtime.State) tag area text,
      (f.run gives value {s with next := f.start}
        (.node 1 [.node tag [.text text] area] [])).map failure = some true)
    (path : ∀ gives value (s : CertiLean.Runtime.State) tag area path text,
      (f.run gives value {s with next := f.start}
        (.node 1 [.node tag [.text path, .text text] area] [])).map failure = some true)
    (absent : ∀ gives value (s : CertiLean.Runtime.State) tag area text,
      (f.run gives value {s with next := f.start}
        (.node 1 [.node tag [.tagged 0, .text text] area] [])).map failure = some true)
    (present : ∀ gives value (s : CertiLean.Runtime.State) tag area path text,
      (f.run gives value {s with next := f.start}
        (.node 1 [.node tag [.node 1 [.text path] [], .text text] area] [])).map failure =
          some true) :
    f.ErrorCheck := by
  intro gives value s e shape
  cases shape
  · apply immediate
  · apply detail
  · apply path
  · apply absent
  · apply present

/-- All evidence required from the generated file. Neither an initial
heap, a successful reply, nor the existence of a source run is assumed. -/
structure Checked (key : Name × String) : Prop where
  known : Registered f.input key.1 key.2
  row : ByteRow f.op
  request : Requests f.input.code f.op.1.name 8
  outside : (f.members.map (·.declaration.name)).contains f.op.1.name = false
  uncached : ∀ value, Closing.tablesStored f.pointers f.cells value f.op.1.name = none
  small : 0 < f.first ∧ f.first < bound ∧ 0 < f.second ∧ f.second < bound
  drops : f.need.drops = true
  le : f.more.toRouteNeeds.Extends f.need
  empty : f.input.function.parameters = []
  typed : ParametersTyped f.input.declaration.params.toList [.erased]
  boundAt : ∀ gives value s, bindParams (CertiLean.Runtime.model (f.primitives gives value))
    f.input.declaration.params.toList [.erased] (Source.Model.enter s) = some (f.initial s)
  omitted : nonvoidEntries f.input.declaration.params.toList [CertiLean.Runtime.Value.erased] = []
  positive : 0 < f.start
  reached : ∀ gives, frontier f.fuel f.plan f.input.programCertificate.surfaceUnit.items
    f.names (f.units gives) = f.start
  success : f.SuccessCheck
  error : f.ErrorCheck
  ready : ∀ gives base, RouteRuntime f.input.program base (.tables gives) f.asked →
    Startup f.input key f.more base f.plan f.names (f.units gives) (f.order gives)
      f.inits f.members f.pointers f.cells
  built : ∀ gives base, RouteRuntime f.input.program base (.tables gives) f.asked →
    ∀ value, (∀ c ∈ f.cells, GeneratedValueType (value c.1) c.2.1) →
    ∀ codes, BuiltRuns f.need codes (f.warm value) f.input.program
      (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      (f.primitives gives value) f.input.function f.input.declaration f.input.code

end Supplier

end CertiLean.EndToEnd.IOPublication
