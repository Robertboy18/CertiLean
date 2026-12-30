/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.StringPush.Cold
public import CertiLean.Contract.Rows.Inline.Frame
public import CertiLean.Tactic.Certify.Route.StringWrites
public import CertiLean.Tactic.Certify.String.PushCall

/-!
# Refinement at each call of the string writer
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline ObjectBody

local notation "cName" => LP64ClightContext.sourceIdentifier
open CertiLean.Source.Claim (stringRep)
open Contract


open CertiLean.EmitC.Simulation
open CertiLean.Source.Model (StringWriteOp)

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {mapping : Lean.Name → Value}
  {entry w : BlockAllocation} {ghost : MpzGhost}
  {s later : CertiLean.Runtime.State} {v : CertiLean.Runtime.Value}
  {args : List CertiLean.Runtime.Value}
  {m : Memory.State} {b : Block} {c : UInt32}

/-- The string write uses the ordinary release and read invariants plus
the actual writable extent and allocation header of each string. -/
def need : RouteConfig where
  drops := true
  closures := false
  tags := false
  scalars := false
  arrays := true
  stringWrites := true

/-- Any code map representing the caller's closures is allowed. The writer
never invokes a closure and preserves the very same representation. -/
def Storage : Tie :=
  fun g e world state mem => ∃ map, RouteTie need map True g e world state mem

/-- The entry relation for push tracks both reference counts and storage. -/
def tied : Tie := fun g e => WithCounts 0 (Storage g e)

private abbrev atMap (map : Lean.Name → Value) : Tie :=
  fun g e => WithCounts 0 (RouteTie need map True g e)

/-- A push calls the out-of-line implementation after its Clight frame and
the count and cast calls. Apply the write rule at that actual frontier. -/
private theorem allocate (within : code.In p)
    (contracts : ContractLayer.IncludesOf code.contracts rt ghost)
    (framed : ghost.Framed) (live : m.validBlock b)
    (test : Cold [.pointer b Offset.zero, .int c] m)
    (refines : RuleRefines (atMap mapping ghost entry) ids Contract.StringPush.counted args s later v)
    (rel : AllocationStateRelation ids reserved w s m)
    (held : atMap mapping ghost entry w s m) (valid : ∀ block, reserved block → m.validBlock block)
    (related : w.ArgumentsRelation args [.pointer b Offset.zero, .int c]) :
    ∃ word final, Frame.Result (atMap mapping ghost entry) ids reserved w m later v final word ∧
      CallReturnsBack p rt push [.pointer b Offset.zero, .int c] m final word := by
  have jumps : KeepsJumpUp (atMap mapping ghost entry) :=
    KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) (RouteTie.keepsJump framed)
  obtain ⟨word, final, -, post, returns⟩ := returns_of_bodyRuns
    (program := p) (runtime := rt) (function := push) (memory := m)
    (arguments := [.pointer b Offset.zero, .int c])
    m.validBlock (fun _ h => h) (G := Frame.Result (atMap mapping ghost entry) ids reserved w m later v)
    (by decide +kernel) (fun prm mem => byValueType_of_byValue (List.all_eq_true.mp
      (show push.parameters.all (fun x => byValue x.2) = true by decide +kernel) prm mem))
    rfl ⟨fun _ => rfl, fun _ => rfl, trivial⟩
    fun entered _ => reach_cold within (entered.validBlock live) (test.kept live entered)
      fun kept => by
        obtain ⟨word, out, rule, change, exit⟩ :=
          Frame.invoke jumps refines rel held valid related entered kept
        obtain ⟨dest, rfl⟩ := pointer_result rule
        exact return_cold within contracts change ⟨test.kept live (entered.trans kept), rule⟩ exit
  exact ⟨_, _, post, returns.back⟩

/-- Refine either memory footprint. Use an in-place execution whenever the
guards permit it. Otherwise call the allocating implementation in the frame. -/
private theorem returns (within : code.In p)
    (contracts : ContractLayer.IncludesOf code.contracts rt ghost)
    (framed : ghost.Framed) (live : m.validBlock b)
    {count : UInt32} (load : m.load .int32 b 0 = some (.int count))
    (refines : RuleRefines (atMap mapping ghost entry) ids Contract.StringPush.counted args s later v)
    (rel : AllocationStateRelation ids reserved w s m)
    (held : atMap mapping ghost entry w s m) (valid : ∀ block, reserved block → m.validBlock block)
    (related : w.ArgumentsRelation args [.pointer b Offset.zero, .int c]) :
    ∃ word final, Frame.Result (atMap mapping ghost entry) ids reserved w m later v final word ∧
      CallReturnsBack p rt push [.pointer b Offset.zero, .int c] m final word := by
  obtain ⟨word, _, _, rule, change, result⟩ := refines rel held valid related
  rcases classify (rt := rt) within live load rule with writes | cold
  · exact ⟨word, Frame.written
      (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) (RouteTie.keepsJump framed)) valid
      change result writes⟩
  · exact allocate within contracts framed live cold refines rel held valid related

/-- Every successful source push has a Clight execution of the inline header,
with the returned reference, memory and ownership invariants required by the caller. -/
theorem run (within : code.In p)
    (contracts : ContractLayer.IncludesOf code.contracts rt ghost)
    (framed : ghost.Framed) (step : StringWriteOp.Step .push args s later v) :
    ClightCallRunAt (tied ghost entry) p rt ids code.function (fun _ => True)
      (presentBy code.dropped args) s later v := by
  intro reserved w m vs caller locals temps cont tmp rel held valid related _
  obtain ⟨counts, map, stored⟩ := held
  have refines : RuleRefines (atMap map ghost entry) ids Contract.StringPush.counted args s later v :=
    (RouteTie.stringWriteLaws (need := need) framed rfl rfl rfl trivial).push step
  obtain ⟨a, o, _, _, _, rfl, found, -, -, -, ch, rfl, -⟩ := step
  cases related with
  | cons head tail =>
  cases tail with
  | cons scalar last =>
  cases last
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  cases scalar.representation
  obtain ⟨rc, count, -⟩ := (counts a o found).1
  obtain ⟨word, final, ⟨world, change, result⟩, call⟩ := returns within contracts framed
    (rel.heapBlockValid found) (count := rc.toUInt32) count refines rel ⟨counts, stored⟩ valid
    (.cons head (.cons scalar .nil))
  obtain ⟨trace, steps⟩ := call caller tmp locals temps cont
  exact ⟨word, final, world, trace, steps, change.extension, change.frame, change.relation,
    ⟨change.tied.1, map, change.tied.2⟩, result, trivial⟩

end CertiLean.Tactic.Header.Inline.StringPush
