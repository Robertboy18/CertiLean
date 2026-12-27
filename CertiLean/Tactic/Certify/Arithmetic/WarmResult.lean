/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.ImmediateCall
public import CertiLean.EndToEnd.Contract.TablesCellInitial
public import CertiLean.Source.Claim.FixedCall
public import CertiLean.Tactic.Certify.Arithmetic.Scale

/-!
# Warm runs of the `Int` scaling wrappers

The Clight claim of a root that computes `op x c` (`Scale.Op`: `Int.mul`, `Int.tdiv` or `Int.ediv`)
with a constant `c`, `0 < c` and `IntSmall c`, read from an initialized once cell.
`Scale.FromInitialized` packs the facts shared by the two claims of the route: the bounds on `c`,
the source equation `f x = op.apply x c`, the initializers of the cells (`Closing.CellsInitialized`)
and one memory, chosen before any input, with the next block of the initial memory, agreeing with
it outside the once cells and holding the cells warm (`OnceStatics.Warm`). `Scale.WarmReturns`
states that in that memory, at the contract runtime over `base`, each input `x` in
`op.inputs c` has a Clight run of `fn` at the stop continuation that returns the tagged word of
`f x` (`ReturnsCorrectly`: other outcomes and divergence are not excluded). `Scale.run` proves it
from `ContractOnceClosedCellRuns`, the bounds on `c`, the equation `f x = op.apply x c`, a source
run of the body with warm reads (`Scale.SourceRun`) and the typing and cast premises of the
parameters; `Scale.readTag` reads a tagged value from a warm
cell and `Scale.argument` relates an input to its word.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.Scale
open Lean Lean.Compiler.LCNF
open CertiLean.Source.Claim
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.Source CertiLean.Source.Model

/-- Lift a tagged integer stored in an initialized once cell with no heap reference. -/
theorem readTag {cells : Name → Option CertiLean.Runtime.Value} {name : Name} {n : Nat}
    (stored : cells name = some (.tagged n)) {s : CertiLean.Runtime.State} :
    (prims.withWarmCells cells).call name [] s s (.tagged n) := by
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored stored]
  exact .read stored fun _ heap => nomatch heap

/-- Relate an integer input to the exact machine word passed to the code. -/
theorem argument (a : BlockAllocation) (x : Int) :
    a.ArgumentsRelation [.tagged (intPayload x)] [.long (taggedWord (intPayload x))] :=
  .cons ⟨.tagged _ (by change intPayload x < 2 ^ 63
                       exact Nat.lt_trans (intPayload_lt x) (by decide)), trivial⟩ .nil

/-- Source execution obligation for an LCNF function whose reads are warm. -/
def SourceRun (d : Decl .impure) (k : Code .impure) (P : List (Decl .impure))
    (stored : Name → Option CertiLean.Runtime.Value) (op : Op) (c : Int) (f : Int → Int) : Prop :=
  ∀ (x : Subtype (op.inputs c)) (s : CertiLean.Runtime.State), ∃ entry final,
    bindParams (CertiLean.Runtime.model ((prims.withWarmCells stored).closeCalls P))
      d.params.toList [.tagged (intPayload x.val)] (enter s) = some entry ∧
    Exec (CertiLean.Runtime.model ((prims.withWarmCells stored).closeCalls P))
      .empty entry k (.returned (.tagged (intPayload (f x.val))) final)

/-- The initialization, storage and arithmetic facts shared by the contract
execution and the total-correctness theorem at the dispatcher. The memory
witness is chosen before any input is given. -/
def FromInitialized (p : CheckedProgram)
    (ds : List (Decl .impure)) (inits : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (values : Name → SourceValue) (op : Op) (c : Int) (f : Int → Int)
    (post : Memory.State → BlockAllocation → (SourceAddress → CertiLean.Runtime.HeapObject) →
      (∀ x : Subtype (op.inputs c), IntSmall x.val ∧ IntSmall (f x.val)) → Prop) : Prop :=
  0 < c ∧ IntSmall c ∧ (∀ x, f x = op.apply x c) ∧
  Closing.CellsInitialized p cells inits values ∧
  ∃ initial, Global.initialMemory p.input = some initial ∧
  ∃ (memory : Memory.State) (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject)
    (address : Name → SourceAddress),
    GroundValueInitialWorld p ds [] [] initial address allocation objects ∧
    memory.nextBlock = initial.nextBlock ∧
    (∀ block, ¬ OnceStatics.CellBlock p.input (cells.map fun e => (e.1, e.2.2)) block →
      initial.AgreesAt memory block) ∧
    (OnceStatics.mk (cells.map fun e => (e.1, e.2.2)) values).Warm p.input
       (Closing.groundCellReserved p.input [] address cells)
       allocation memory ∧
    ∃ bounds : ∀ x : Subtype (op.inputs c), IntSmall x.val ∧ IntSmall (f x.val),
      post memory allocation objects bounds

/-- From the same initialized program memory for all arguments, a call can
return the represented result at a stop continuation. No determinism claim. -/
def WarmReturns (base : MpzGhost → Runtime.Interface) (p : CheckedProgram)
    (ds : List (Decl .impure)) (inits : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (values : Name → SourceValue) (fn : Clight.Function) (op : Op) (c : Int) (f : Int → Int) : Prop :=
  FromInitialized p ds inits cells values op c f fun memory allocation objects bounds =>
      let ghost := MpzGhost.withWord allocation (GroundStatics.initialSourceOf allocation.sourceNext objects).heap
      let runtime := ContractLayer.extend (base ghost) ghost
      ReturnsCorrectly (clightSystem p runtime fn).Run
        (fixedCallInputs p runtime memory (fun x : Subtype (op.inputs c) =>
          [.long (taggedWord (intPayload x.val))]))
        (clightOutputs p runtime (fun y : Subtype IntSmall => .long (taggedWord (intPayload y.val)))
          LeanScalar.smallIntTag_injective)
        (fun x => ⟨f x.val, (bounds x).2⟩)

/-- Compose a checked initializer, source execution and result equation with
the contract module's original run in the warm memory. -/
theorem run {base : MpzGhost → Runtime.Interface} {p : CheckedProgram}
    {ds cells inits values P fn d k}
    (closed : ContractOnceClosedCellRuns base p ds cells inits values P fn d k)
    (op : Op) (c : Int) (f : Int → Int) (positive : 0 < c) (small : IntSmall c)
    (same : ∀ x, f x = op.apply x c)
    (typed : ∀ n, ParametersTyped d.params.toList [.tagged n])
    (casted : ∀ r m n, ArgumentsCasted p r m (fn.parameters.map Prod.snd) [.long n])
    (body : SourceRun d k P (Closing.tablesStored [] cells values) op c f) :
    WarmReturns base p ds inits cells values fn op c f := by
  obtain ⟨⟨initial, init, address, a, objects, world, m, frontier, agrees, warm, runs⟩, cellsInit⟩ := closed
  let state := GroundStatics.initialSourceOf a.sourceNext objects
  refine ⟨positive, small, same, cellsInit, initial, init, m, a, objects, address, world, frontier, agrees, ?_, ?_⟩
  · exact warm
  have bounds (x : Subtype (op.inputs c)) : IntSmall x.val ∧ IntSmall (f x.val) := by
    rw [same]
    exact op.bounds positive x.property
  refine ⟨bounds, returnsCorrectly_of_fixedCalls ?_⟩
  intro x
  obtain ⟨entry, final, bind, exec⟩ := body x state
  obtain ⟨v, m', a', traces, steps, _, _, _, _, related, _⟩ :=
    runs _ _ _ _ (typed _) bind exec _ fn (ClightSemantics.emptyLocalEnvironment _) (fun _ => none)
      .stop .one (argument a x.val) (casted _ _ _)
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  refine ⟨v, before, m', returned, ?_⟩
  cases related.representation with
  | tagged _ _ => rfl

end CertiLean.Tactic.Certify.Scale
