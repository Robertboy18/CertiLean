/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Publication.SuppliedReader
public import CertiLean.Tactic.Certify.LiveRoot.Ordered

/-! # A supplied reference after the reader's ordered initializers

The supplier and reader have their own source stores and target memories.
Run the reader's original startup first, then construct the supplied
record and reference in that same reader world.
-/

@[expose] public section

namespace CertiLean.EndToEnd.IOPublication.Supplier

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The same module, registered function and two symbols in both recordings. -/
structure Matches (file : Supplier) (reader : Closing.Input) (key : Name × String) : Prop where
  unit : reader.recording.moduleName = file.input.recording.moduleName
  registered : reader.resolved.environment.initFnName? key.1 = some file.input.declaration.name
  function : Resolve.cName reader.resolved.environment file.input.declaration.name =
    .ok file.input.definition.name
  global : Resolve.cName reader.resolved.environment key.1 = .ok key.2

/-- For a definition, the original memory already owns the symbol.
Only an import introduces a distinct linked memory. -/
def withSlot (origin : LiveRoot.Origin) (orig : Memory.State)
    (next : Memory.State → Prop) : Prop :=
  match origin with
  | .defined => next orig
  | .imported => ∃ linked, next linked

/-- The reader and the registered supplier agree on the exact fields.
Run the ordered initializers from the original memory in both cases.
A local slot remains writable in their final memory. An imported slot
comes from the linked memory, keeping all other blocks unchanged. -/
def prepared (origin : LiveRoot.Origin) (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (units : List CellUnit)
    (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (arities : CellUnit → GlobalInfo) (base : MpzGhost → Runtime.Interface)
    (need : RouteNeeds) (after : AfterCells) (tag : Nat) (xs : List Nat) : Prop :=
  let p := input.program.input
  let items := input.programCertificate.surfaceUnit.items
  let statics := plan.statics items names
  ∀ digits : DigitTable, ∃ orig slot, withSlot origin orig fun linked =>
    ∃ first value final world last fuel,
    let ghost := (MpzGhost.withMalloc first plan.state.heap).headed
    let state := CellReplay.Stored.view (σ := CellReplay.Cached) final
    let reserve := LiveRoot.kept p statics order slot
    first.digits = digits ∧ world.digits = digits ∧
    plan.Start p items codes (constantReserved p statics.pointers statics.address
      order.assignments order.cells) first plan.state orig ∧
    (match origin with
     | .defined => (Global.ofProgram p).findSymbol (LiveRoot.entry key).2 = some slot
     | .imported => LiveRoot.Backed p (LiveRoot.entry key).2 slot orig linked) ∧
    CellReplay.Replayed (CellBuilder.replay first.sourceNext fuel arities) value units
      (CellReplay.Cached.ofState plan.state) final ∧
    order.Called input.program (base ghost) inits value orig last ∧
    orig.AgreesAt last slot ∧
    let holds := fun m => LiveRoot.InstalledAt need codes input.program key slot after value
      reserve world m (rebuilt state tag xs) (state.next + 1)
    match origin with
    | .defined => last.validAccess .int64 slot 0 .writable = true ∧ holds last
    | .imported => holds (LiveRoot.supply last linked slot)

/-- Place the exact fields into the linked reader. -/
def PreparedAt := prepared .imported

/-- Place the exact fields into the reader's own slot. -/
def PlacedAfter := prepared .defined

section

variable (file : Supplier) (codes : Name → Value) (input : Closing.Input) (plan : StaticPlan)
    (names : List (Name × String)) (key : Name × String) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (arities : CellUnit → GlobalInfo) (own : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (ids : ProjectionHeaderClight.Identifiers) (base : MpzGhost → Runtime.Interface)
    (need : RouteNeeds) (access : Bool) (after : AfterCells)

/-- Keep the universal graph result and specialize it to the exact
registered supplier at the same imported symbol. -/
def Ordered : Prop :=
  LiveRoot.Ordered codes input plan names key members units order inits arities own pointers cells
    ids base need access after ∧
  file.Supplies key (PreparedAt codes input plan names key units order inits arities base need after)

/-- The same-file reader with ordered prerequisite calls. -/
def DefinedAfter : Prop :=
  file.Matches input key ∧
  LiveRoot.Origin.defined.Ordered codes input plan names key members units order inits arities
    own pointers cells ids base need access after ∧
  file.Supplies key (PlacedAfter codes input plan names key units order inits arities base need after)

end

/-- No external block is assumed to be initialized. Reuse the reader's
actual linked memory and the supplier's checked fields. -/
theorem Checked.ordered {file : Supplier} {codes : Name → Value} {input : Closing.Input}
    {plan : StaticPlan} {names : List (Name × String)} {key : Name × String}
    {members : List Closing.Input} {units : List CellUnit} {order : InitializerOrder}
    {inits : List (Name × Clight.Ident)} {arities : CellUnit → GlobalInfo}
    {own : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {ids : ProjectionHeaderClight.Identifiers} {base : MpzGhost → Runtime.Interface}
    {need : RouteNeeds} {access : Bool} {after : AfterCells}
    (ok : file.Checked key)
    (read : LiveRoot.Ordered codes input plan names key members units order inits arities
      own pointers cells ids base need access after) :
    file.Ordered codes input plan names key members units order inits arities own pointers cells
      ids base need access after := by
  refine ⟨read, ok.supplies ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ installed shape digits
  obtain ⟨_, _, _, _, _, _, _, start⟩ := read
  obtain ⟨orig, slot, linked, first, value, final, world, last, fuel, init, table, beginAt,
    link, _, replay, calls, _, _, _, same, _, _, held⟩ := start digits
  obtain ⟨graph, persistent⟩ := installed.graph (codes := codes) final.view shape
  exact ⟨orig, slot, linked, first, value, final, world, last, fuel, init, table, beginAt,
    link, replay, calls, same, (held _ graph).1 _ persistent⟩

end CertiLean.EndToEnd.IOPublication.Supplier
