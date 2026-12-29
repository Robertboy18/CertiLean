/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareBranch
public import CertiLean.EndToEnd.Evaluation.Arithmetic
public import CertiLean.EndToEnd.Evaluation.NumericField
import CertiLean.CompCert.V318.Semantics.Rebase

/-!
# Returning one of two compared numbers

Both branches retain their selected operand and return its original word.
The comparison preserves the borrowed numbers. Updating a selected count
can affect their shared block but preserves its numerical value, including
when the arguments are the same MPZ pointer.
-/

@[expose] public section

namespace CertiLean.EmitC.SelectNumber

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement
open Contract (NatComparison)
open NumericField (Kind)
open CompareBranch

local notation "byte" => ScalarClight.uint8Type
local notation "retain" => LP64ClightContext.sourceIdentifier "lean_inc"

/-- Retain the object or tagged immediate, then return the same local. -/
def arm (n : Clight.Ident) : Clight.Statement :=
  let value := Clight.Expr.variable n object
  let target := Clight.Expr.variable retain
    (.function [object] .void Clight.defaultCallingConvention)
  .sequence (.sequence .skip (.call none target [value]))
    (.sequence .skip (.return (some value)))

/-- One comparison and two complementary choices. -/
structure Layout where
  base : BinaryTest.Layout
  first : Bool

/-- Select the left or right operand using the actual branch polarity. -/
def Layout.pick (l : Layout) {A : Type} (result : Bool) (a b : A) : A :=
  if result == l.first then a else b

/-- The numerical comparison and its one-byte local. -/
def Layout.test (l : Layout) : Test := ⟨l.base.dec, l.base.tmp, l.base.dst⟩

/-- The complete statement after entering the caller. -/
def Layout.body (l : Layout) : Clight.Statement :=
  l.test.branch l.base.left l.base.right
    (arm (l.pick true l.base.left l.base.right))
    (arm (l.pick false l.base.left l.base.right))

/-- The generated function, including unused leading parameters. -/
def Layout.function (l : Layout) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := l.base.call.parameters
  variables := [(l.test.dst, byte)]
  temporaries := [(l.test.tmp, byte)]
  body := .label l.base.start l.body

/-- Recover the branch polarity from the retain in the positive arm.
Both arms must agree with the reconstructed function. -/
def inspect (fn : Clight.Function) : Option Layout := do
  let base ← BinaryTest.inspect fn
  let .label _ (.sequence _ (.sequence _ (.ifThenElse _ _
      (.sequence (.sequence _ (.call _ _ [.variable x _])) _)))) := fn.body | none
  return ⟨base, x == base.left⟩

/-- The comparison and retain must resolve to the specified callees. -/
structure Checked (i : Closing.Input) (l : Layout) (c : NatComparison)
    (ids : NatCompareClight.Identifiers) (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function
  distinct : ((l.function.parameters ++ l.function.variables).map Prod.fst).Nodup
  byval : (l.function.parameters.map Prod.snd).all byValue = true
  valid : Valid i.program l.function l.test c ids
  absent : retain ∉ (l.function.parameters ++ l.function.variables).map Prod.fst
  included : lookupKey inc.1.toNat i.program.input.definitions = some inc.2
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

/-- Only counts of earlier objects may be updated. The result remains
readable after a forwarding caller releases its own local frame. -/
def Post (before base : Memory.State) (k : Kind) (v : Value) (a : k.type)
    (final : Memory.State) : Prop :=
  base.PreservesBlocksOutside before.validBlock final ∧
  ∀ later, (∀ b, before.validBlock b → final.AgreesAt later b) →
    k.codec.read MpzGhost.ofExtent later v = some a

/-- Execute a retain and return while preserving the selected number. -/
theorem keep {p : CheckedProgram} {rt : Interface} {fn : Clight.Function}
    {locals : LocalEnvironment (clightModel p rt)} {temps : TempEnvironment (clightModel p rt)}
    {xs : List Value} {n : Clight.Ident} {k : Kind} {v : Value} {a : k.type}
    {before base initial current : Memory.State}
    (target : ExternalTarget p fn retain
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [object] .void Clight.defaultCallingConvention)
    (layer : RefCountRuntimeLayer.Includes rt)
    (earlier : before.PreservesExistingBlocks base)
    (entry : Laws.Clight1FunctionEntry p rt fn xs base locals temps initial)
    (frame : Memory.ActiveLocals p rt locals base current)
    (ret : fn.returnType = object)
    (localRead : Reads p rt locals current n v)
    (holds : Numbers.Reads k.codec MpzGhost.ofExtent before v a)
    (latest : TempEnvironment (clightModel p rt)) :
    Completes p rt fn locals (arm n) latest current v (Post before base k v a) := by
  have cast : CastedValue (clightModel p rt) object v :=
    (NumericField.canonical (k := k) holds).cast_eq
  obtain ⟨exit, _, kept, step, read⟩ :=
    NumericField.increment (k := k) layer holds (earlier.trans frame.preserved)
  have fresh : ∀ {x b ty}, locals.lookup x = some (b, ty) → ¬ before.validBlock b :=
    fun found valid => Laws.functionEntryPreexistingBlockDistinctFromLocals p rt entry
      (earlier.validBlock valid) found rfl
  obtain ⟨block, found, loaded⟩ := localRead
  have same := kept.agrees block (frame.allocated.blockValid found) (fresh found)
  have after : (clightModel p rt).dereference object exit block
      (clightModel p rt).zeroOffset (clightModel p rt).fullBitfield v :=
    (same.load .int64 0).symm.trans loaded
  have next := frame.allocated.ofPreservesBlocksOutside kept (fun found => fresh found)
  obtain ⟨final, free⟩ := next.freeLocalsExists
    (Memory.functionEntry_localBlocksInjective p rt entry)
  have localsFresh := Memory.functionEntry_blocksOfLocalsFresh p rt entry
  refine ⟨final, ⟨((frame.preserved.outside _).trans kept).freeList localsFresh free, ?_⟩,
    _, .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
      (target.callSteps (entry.localAbsent target.absent)
        (.cons (.lvalue (.local found) loaded) (cast _) .nil) step).trans <|
      .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
      .single (.returnSome (.lvalue (.local found) after) (ret ▸ cast _) free)⟩
  intro later agree
  refine read later fun b valid =>
    (Memory.State.freeList_agreesAt_of_blocks_ne ?_ free).trans (agree b valid)
  intro range member
  exact fun eq => localsFresh range member (eq ▸ earlier.validBlock valid)

open NatCompareClight (Identifiers)

variable {i : Closing.Input} {l : Layout} {c : NatComparison} {ids : Identifiers}
  {fs : List Clight.Ident} {k : Kind} {B : Type}

/-- A checked comparison with a consistent encoding of both operands. -/
structure TestOn (i : Closing.Input) (l : Layout) (c : NatComparison)
    (ids : Identifiers) (fs : List Clight.Ident) (k : Kind) (lift : k.type → Int) : Prop where
  checked : Checked i l c ids fs
  read : ∀ m x, c.domain.read MpzGhost.ofExtent m x =
    (k.codec.read MpzGhost.ofExtent m x).map lift

/-- Execute both the comparison and the selected arm. Any unused leading
parameters are included in the frame, with arbitrary values. -/
theorem run {u v : Value} {a b : k.type} {before base : Memory.State}
    {lift : k.type → Int} (ok : TestOn i l c ids fs k lift)
    (earlier : before.PreservesExistingBlocks base)
    (x : Numbers.Reads k.codec MpzGhost.ofExtent before u a)
    (y : Numbers.Reads k.codec MpzGhost.ofExtent before v b)
    (front : List Value) (len : l.base.ignored.length = front.length) :
    let p := i.program
    let rt := chosenBase p MpzGhost.ofExtent
    let cmp := c.test (lift a) (lift b)
    let result := l.pick cmp u v
    ∃ final, Post before base k result (l.pick cmp a b) final ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal i.function) (front ++ [u, v]) .stop base) tr
        (.returning result .stop final) := by
  rw [ok.checked.shape]
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  let args := front ++ [u, v]
  let cmp := c.test (lift a) (lift b)
  let word := l.pick cmp u v
  have left : BinaryTest.Stable c base u (lift a) := by
    intro t h
    rw [ok.read, (x.preserved Numbers.extent.framed (earlier.trans h)).value]
    rfl
  have right : BinaryTest.Stable c base v (lift b) := by
    intro t h
    rw [ok.read, (y.preserved Numbers.extent.framed (earlier.trans h)).value]
    rfl
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt l.function args base
    ok.checked.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.checked.byval param.2 (List.mem_map_of_mem member)))
    (by simp [Layout.function, BinaryTest.Layout.call, args, len])
  have last : ParameterValueMember (model := clightModel p rt) l.base.right object v
      l.function.parameters args := by
    have sameLen : (l.base.ignored ++ [(l.base.left, object)]).length = (front ++ [u]).length := by
      simp [len]
    have h := Keep.middle (model := clightModel p rt) sameLen l.base.right v [] []
    change ParameterValueMember (model := clightModel p rt) l.base.right object v
      ((l.base.ignored ++ [(l.base.left, object)]) ++ [(l.base.right, object)])
      ((front ++ [u]) ++ [v]) at h
    rw [List.append_assoc, List.append_assoc] at h
    exact h
  have lu := initialRead entry (Keep.middle (model := clightModel p rt) len l.base.left u
    [(l.base.right, object)] [v]) (NumericField.canonical (k := k) x).cast_eq
  have lv := initialRead entry last (NumericField.canonical (k := k) y).cast_eq
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have counts : RefCountRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).refCount
  have target : ExternalTarget p l.function retain
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [object] .void Clight.defaultCallingConvention :=
    ⟨i.programCertificate.definitionNamesNodup, mem_of_lookup (lookup_of_lookupKey ok.checked.included),
      ok.checked.absent⟩
  suffices Completes p rt l.function locals l.body ts body word
      (Post before base k word (l.pick cmp a b)) by
    obtain ⟨final, kept, _, steps⟩ := this
    exact ⟨final, kept, _, .cons (.internalFunction entry) (.cons .label steps)⟩
  unfold Layout.body word cmp
  apply branchThen ok.checked.valid scalar (Code.registry _ _) left right entry
    (.ofEntry entry) lu lv
  intro t latest frame move _
  have first := keep (k := k) target counts earlier entry frame rfl (move lu) x latest
  have second := keep (k := k) target counts earlier entry frame rfl (move lv) y latest
  cases c.test (lift a) (lift b) <;> cases polarity : l.first <;>
    simp only [Layout.pick, polarity, Bool.false_eq_true, ↓reduceIte] <;>
    first | exact first | exact second

/-- A direct comparison and retain returns the exact source type through
an injective numerical projection. -/
def Computes (i : Closing.Input) (l : Layout) (k : Kind) (a b : k.type)
    (view : B → k.type) (inj : Function.Injective view) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((BinaryTest.inputs i.program rt l.base k.codec a b).atCalls fun _ _ h => h)
    ((DirectCall.projected (Numbers.output k.codec MpzGhost.ofExtent) view inj).outputs
      i.program rt) (fun _ => result)

/-- The direct call covers arbitrary inputs, tagged or MPZ, including
coincident heap operands. -/
theorem total {lift : k.type → Int} (ok : TestOn i l c ids fs k lift)
    (a b : k.type) (view : B → k.type) (inj : Function.Injective view) (result : B)
    (eqn : l.pick (c.test (lift a) (lift b)) a b = view result) :
    Computes i l k a b view inj result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  refine DirectCall.total ok.checked.member ok.checked.closed
    (BinaryTest.inputs p rt l.base k.codec a b) (fun _ _ h => h)
    (DirectCall.projected (Numbers.output k.codec MpzGhost.ofExtent) view inj) result ?_
  rintro call ⟨front, args, he, len, rep⟩
  obtain ⟨u, v, rfl, left, right⟩ := rep.pair
  obtain ⟨final, post, _, steps⟩ := run ok (.refl _) left right front len
  rw [← he] at steps
  refine ⟨_, final, _, ?_, steps⟩
  change k.codec.read MpzGhost.ofExtent final _ = some (view result)
  rw [← eqn]
  exact post.2 final fun _ _ => .refl _ _

/-- The worker returns a borrowed input with the reference increment
performed by the selected branch. The wrapper can still read the number
after saving the result and freeing its frame. -/
theorem forward {lift : k.type → Int} {root : Closing.Input} {outer : DirectCall.Layout}
    {s : DirectCall.Slots 2} (ok : TestOn i l c ids fs k lift)
    (arity : l.base.ignored = []) (linked : root.program = i.program)
    (wrapper : DirectCall.Checked root outer s (.internal i.function) (i.identifier :: fs))
    (a b : k.type) (view : B → k.type) (inj : Function.Injective view) (result : B)
    (eqn : l.pick (c.test (lift a) (lift b)) a b = view result) :
    Arithmetic.Computes root k.codec [a, b] s k.codec view inj result := by
  refine Arithmetic.total wrapper view inj result ?_ ?_
  · intro m v n h
    have reads : c.domain.read MpzGhost.ofExtent m v = some (lift n) := by
      rw [ok.read, h]
      rfl
    exact NatComparison.cast_of_read (c := c) reads
  intro before vs base inputs earlier
  obtain ⟨u, v, rfl, left, right⟩ := inputs.pair
  obtain ⟨final, post, _, steps⟩ := run ok earlier left right [] (by rw [arity]; rfl)
  rw [linked]
  rw [eqn] at post
  refine ⟨final, _, post.1, ?_, fun t h => post.2 t fun b valid =>
    h.agrees b (.inl valid), ?_⟩
  · unfold Layout.pick
    split
    · exact (NumericField.canonical (k := k) left).cast_eq
    · exact (NumericField.canonical (k := k) right).cast_eq
  · intro caller tmp locals latest cont
    exact ⟨_, steps.callReturn tmp caller locals latest cont⟩

/-- Choosing by a Boolean comparison of a decidable relation has the
same value as choosing by the relation itself. -/
theorem pick_decide {A : Type} (l : Layout) (p : Prop) [Decidable p] (x y : A) :
    l.pick (decide p) x y = if p then l.pick true x y else l.pick false x y := by
  by_cases h : p <;> simp [h]

end CertiLean.EmitC.SelectNumber
