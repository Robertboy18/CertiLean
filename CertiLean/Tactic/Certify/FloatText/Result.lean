/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.FloatText.Call
public import CertiLean.Tactic.Certify.Fresh.Foreign

/-!
# Returning a formatted floating-point value

The C++ conversions are external calls of the caller. Their contract
requires the exact text of the selected formatter and the fresh runtime
object described by `Contract.Returned`. No block number is prescribed.
The contract admits an explicit allocation from every memory. Every
allowed result extends the same counted source heap.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.FloatText

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.Inline

variable {a : Answers} {f : Floats.Format}

/-- The LP64 prototype and external allocation contract, with a common
formatter for all calls in an execution. -/
def entry (a : Answers) (f : Floats.Format) : Contract.Entry where
  spec := ⟨symbol f, [f.type], RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule ghost args m v out := ∃ bits : f.Bits, args = [f.value bits] ∧
    Contract.Returned ghost args (.text (render a f bits).text) m v out

/-- Each unit requires the contracts for the formats it uses. -/
def entries (a : Answers) (used : Floats.Format → Bool) : List Contract.Entry :=
  (Floats.Format.all.filter used).map (entry a)

/-- The caller may select either precision. -/
theorem member (a : Answers) {f : Floats.Format} {used : Floats.Format → Bool}
    (on : used f = true) : entry a f ∈ entries a used := by
  apply List.mem_map_of_mem
  refine List.mem_filter.mpr ⟨?_, on⟩
  cases f <;> simp [Floats.Format.all]

/-- A concrete string allocation witnesses the contract for every bit
pattern, including all NaNs and infinities. -/
theorem model (a : Answers) (f : Floats.Format) (bits : f.Bits) (ghost : MpzGhost)
    (m : Memory.State) :
    ∃ v out, Contract.PrintBuffer.run m (render a f bits).text = some (v, out) ∧
      (entry a f).rule ghost [f.value bits] m v out := by
  obtain ⟨_, out, copied, returned⟩ := Contract.Returned.printed (ghost := ghost)
    (args := [f.value bits]) m (render a f bits).text (render a f bits).fits
  exact ⟨_, out, copied, bits, rfl, returned⟩

/-- A Clight scalar of fixed precision determines every bit. -/
theorem bits_inj {x y : f.Bits} (same : f.value x = f.value y) : x = y := by
  cases f <;> cases same <;> rfl

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {args : List CertiLean.Runtime.Value}
  {s t : CertiLean.Runtime.State} {r : CertiLean.Runtime.Value} {base : BlockAllocation}

/-- No input blocks change. The returned object joins the counted heap
with one reference, regardless of the allocator's choice of address. -/
theorem refines (framed : ghost.Framed) (step : Step a f args s t r) :
    EntryRefines (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids
      (entry a f) ghost.headed (presentBy [false] args) s t r := by
  obtain ⟨bits, rfl, rfl, rfl⟩ := step
  refine .of_part rfl fun reserved allocation memory words relation held valid related => ?_
  change allocation.ArgumentsRelation [f.scalar bits] words at related
  cases related with
  | cons head rest =>
    cases rest
    obtain rfl := Floats.Format.value_of_scalar head
    have law := ForeignCalls.laws (need := need) (code := code) (strings := strings) (base := base) framed
    obtain ⟨_, _, _, witness⟩ := Contract.Returned.printed (ghost := ghost.headed)
      (args := [f.value bits]) memory (render a f bits).text (render a f bits).fits
    obtain ⟨⟨v, out, returned⟩, each⟩ := ForeignCalls.eachOf (x := .text (render a f bits).text)
      (args := []) (words := [f.value bits]) law.insert law.table.jump relation held valid rfl
      (render a f bits).fits law.text ⟨_, _, witness⟩
    refine ⟨⟨v, out, ⟨bits, rfl, returned⟩, trivial⟩, ?_⟩
    rintro value later ⟨⟨other, same, made⟩, _⟩
    have eq := bits_inj (List.cons.inj same).1
    subst other
    exact each value later made

/-- Every typed call executes at the true emitted signature. -/
theorem run {p : CheckedProgram} {rt : Runtime.Interface} (framed : ghost.Framed)
    {used : Floats.Format → Bool} (on : used f = true)
    (contracts : ContractLayer.IncludesOf (entries a used) rt ghost.headed)
    {typed : CertiLean.Runtime.Value → Prop} (step : Step a f args s t r) (type : typed r) :
    FundefCallRunAt (WithCounts 0 (RouteTie need code strings ghost.headed base)) p rt ids
      (entry a f).fundef [f.type] typed (presentBy [false] args) s t r :=
  (EntryRefines.externalCallRunAt contracts (member a on) (refines framed step) type).fundefCallRunAt _ _

end CertiLean.CompCert.V318.Concrete.Runtime.FloatText
