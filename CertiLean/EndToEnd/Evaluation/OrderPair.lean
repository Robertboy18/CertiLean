/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CompareBranch

/-!
# Three-way numerical comparison

Check a pair of short-circuiting comparisons in one generated program.
Each predicate may call its wide-number helper. The first comparison
preserves the operands for the second, even when they alias.
-/

@[expose] public section

namespace CertiLean.EmitC.OrderPair

open CompareBranch
open Lean CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement Contract
open Tactic.Header.Inline.Numbers (Args Codec)
open NatCompareClight (Identifiers)

local notation "byte" => ScalarClight.uint8Type

/-- Enumeration bytes returned by the generated C function. -/
def tag : Ordering → UInt8
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- All local names, including unused parameters before the two operands. -/
structure Layout where
  ignored : List (Clight.Ident × Clight.CType)
  left : Clight.Ident
  right : Clight.Ident
  start : Clight.Ident
  first : Test
  second : Test
  gt : Clight.Ident
  eq : Clight.Ident
  lt : Clight.Ident

/-- The first call supplies the argument convention for both tests. -/
def Layout.base (l : Layout) : BinaryTest.Layout :=
  ⟨l.ignored, l.left, l.right, l.first.dec, l.start, l.first.dst, l.first.tmp⟩

/-- Reconstruct all statements and both call signatures from the candidate layout. -/
def Layout.function (l : Layout) : Clight.Function :=
  { returnType := byte
    callingConvention := Clight.defaultCallingConvention
    parameters := l.base.call.parameters
    variables := [(l.first.dst, byte), (l.second.dst, byte), (l.gt, byte), (l.eq, byte), (l.lt, byte)]
    temporaries := [(l.second.tmp, byte), (l.first.tmp, byte)]
    body := .label l.start <| l.first.branch l.left l.right (arm l.lt (tag .lt))
      (l.second.branch l.left l.right (arm l.eq (tag .eq)) (arm l.gt (tag .gt))) }

/-- Recover names from the function. Only an equality with the reconstructed
function authorizes the execution proof. -/
def inspect (fn : Clight.Function) : Option Layout := do
  let (y, _) :: (x, _) :: rest := fn.parameters.reverse | none
  let [(a, _), (b, _), (gt, _), (eq, _), (lt, _)] := fn.variables | none
  let [(u, _), (v, _)] := fn.temporaries | none
  let .label start (.sequence (.sequence (.sequence _
      (.call _ (.variable first _) _)) _) (.sequence _ (.ifThenElse _
      (.sequence (.sequence (.sequence _ (.call _ (.variable second _) _)) _) _) _))) := fn.body
    | none
  return ⟨rest.reverse, x, y, start, ⟨first, v, a⟩, ⟨second, u, b⟩, gt, eq, lt⟩

variable {rt : Interface} {m : Memory.State}

/-- The complete caller and two independently checked comparison wrappers. -/
structure Checked (i : Closing.Input) (l : Layout) (c d : NatComparison)
    (ids more : Identifiers) (fs : List Clight.Ident) : Prop where
  shape : i.function = l.function
  distinct : ((l.function.parameters ++ l.function.variables).map Prod.fst).Nodup
  byval : (l.function.parameters.map Prod.snd).all byValue = true
  first : Valid i.program l.function l.first c ids
  second : Valid i.program l.function l.second d more
  member : EntryCheck.memberCheck i = true
  closed : callsClosedCheckKey i.program (i.identifier :: fs) = true

/-- Evaluate the second test only if the first one failed. -/
def select (first second : Bool) : Ordering :=
  if first then .lt else if second then .eq else .gt

/-- The two comparisons and the three returns form one terminating Clight call. -/
theorem executes {i : Closing.Input} {l : Layout} {c d : NatComparison} {ids more fs}
    (ok : Checked i l c d ids more fs)
    (scalar : IsScalarRuntimeLayer.Includes rt)
    (contracts : ContractLayer.Includes rt MpzGhost.ofExtent)
    {u v : Value} {a b : Int} (left : BinaryTest.Stable c m u a)
    (right : BinaryTest.Stable c m v b) (same : d.domain = c.domain)
    (front : List Value) (len : l.ignored.length = front.length) :
    ∃ final tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
      (.calling (.internal i.function) (front ++ [u,v]) .stop m) tr
      (.returning (.int (tag (select (c.test a b) (d.test a b))).toUInt32) .stop final) := by
  rw [ok.shape]
  let p := i.program
  let args := front ++ [u,v]
  obtain ⟨locals, ts, body, entry⟩ := Laws.functionEntry_nonempty p rt l.function args m ok.distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp ok.byval param.2 (List.mem_map_of_mem member)))
    (by simp [Layout.function, Layout.base, BinaryTest.Layout.call, args, len])
  have last : ParameterValueMember (model := clightModel p rt) l.right object v
      l.function.parameters args := by
    have sameLen : (l.ignored ++ [(l.left, object)]).length = (front ++ [u]).length := by
      simp [len]
    have h := Keep.middle (model := clightModel p rt) sameLen l.right v [] []
    change ParameterValueMember (model := clightModel p rt) l.right object v
      ((l.ignored ++ [(l.left, object)]) ++ [(l.right, object)]) ((front ++ [u]) ++ [v]) at h
    rw [List.append_assoc, List.append_assoc] at h
    exact h
  have lu := initialRead entry (Keep.middle (model := clightModel p rt) len l.left u
    [(l.right, object)] [v]) (NatComparison.cast_of_read (c := c) (left m (.refl m)))
  have lv := initialRead entry last (NatComparison.cast_of_read (c := c) (right m (.refl m)))
  suffices Returns p rt l.function locals m
      (l.first.branch l.left l.right (arm l.lt (tag .lt))
        (l.second.branch l.left l.right (arm l.eq (tag .eq)) (arm l.gt (tag .gt))))
      ts body (tag (select (c.test a b) (d.test a b))) by
    obtain ⟨final, _, tr, run⟩ := this
    exact ⟨final, _, .cons (.internalFunction entry) (.cons .label run)⟩
  apply branch ok.first scalar contracts left right entry (.ofEntry entry) lu lv
  intro mem latest frame lx ly
  unfold select
  cases c.test a b
  · have first : BinaryTest.Stable d m u a := by
      unfold BinaryTest.Stable
      rw [same]
      exact left
    have second : BinaryTest.Stable d m v b := by
      unfold BinaryTest.Stable
      rw [same]
      exact right
    apply branch ok.second scalar contracts first second entry frame lx ly
    intro mem latest frame _ _
    cases d.test a b
    · exact returnsArm entry frame rfl (by simp [Layout.function]) latest (tag .gt)
    · exact returnsArm entry frame rfl (by simp [Layout.function]) latest (tag .eq)
  · exact returnsArm entry frame rfl (by simp [Layout.function]) latest (tag .lt)

open Tactic.Header.Inline

/-- Each of the three source results has its own byte. -/
def answer : MemRep Ordering :=
  .scalar (fun o => .uint8 (tag o)) (by
    intro a b h
    cases a <;> cases b <;> first | rfl | (injection h with h; cases h))

/-- A total source theorem for all calls representing two numerical
operands, with the actual generated runtime and any continuation. -/
def Computes {A : Type} (i : Closing.Input) (l : Layout) (e : Codec A) (a b : A)
    (result : Ordering) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((BinaryTest.inputs i.program rt l.base e a b).atCalls fun _ _ h => h)
    (answer.outputs i.program rt) (fun _ => result)

/-- Connect the checked chain of comparisons to the represented operands.
The second comparison is needed only when the first one returns false. -/
theorem total {i : Closing.Input} {l : Layout} {c d : NatComparison} {ids more fs}
    (ok : Checked i l c d ids more fs) (same : d.domain = c.domain)
    {A : Type} (e : Codec A) (lift : A → Int)
    (read : ∀ m x, c.domain.read MpzGhost.ofExtent m x =
      (e.read MpzGhost.ofExtent m x).map lift)
    (a b : A) (result : Ordering)
    (eqn : select (c.test (lift a) (lift b)) (d.test (lift a) (lift b)) = result) :
    Computes i l e a b result := by
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  have layer : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  refine DirectCall.total ok.member ok.closed (BinaryTest.inputs p rt l.base e a b)
    (fun _ _ h => h) answer result ?_
  rintro x ⟨front, args, he, len, rep⟩
  obtain ⟨u, v, rfl, left, right⟩ := rep.pair
  obtain ⟨final, tr, run⟩ := executes ok layer (Tactic.Header.Inline.Code.registry _ _)
    (u := u) (v := v) (a := lift a) (b := lift b) (m := x.memory)
    (fun t h => by rw [read, (left.preserved Numbers.extent.framed h).value]; rfl)
    (fun t h => by rw [read, (right.preserved Numbers.extent.framed h).value]; rfl)
    same front len
  rw [← he, eqn] at run
  exact ⟨_, final, tr, rfl, run⟩

/-- Signed comparison, including negative heap operands. -/
theorem signed {i : Closing.Input} {l : Layout} {ids more fs}
    (ok : Checked i l .intLt .intEq ids more fs)
    (a b : Int) (result : Ordering) (eqn : compare a b = result) :
    Computes i l Numbers.int a b result := by
  refine total ok rfl Numbers.int id (fun _ _ => by rw [Option.map_id]; rfl) a b result ?_
  change select (decide (a < b)) (decide (a = b)) = result
  change compareOfLessAndEq a b = result at eqn
  simpa [select, compareOfLessAndEq] using eqn

/-- Natural comparison uses the same checked caller and two nonnegative inputs. -/
theorem natural {i : Closing.Input} {l : Layout} {ids more fs}
    (ok : Checked i l .lt .eq ids more fs)
    (a b : Nat) (result : Ordering) (eqn : compare a b = result) :
    Computes i l Numbers.nat a b result := by
  refine total ok rfl Numbers.nat (fun n => n) (fun _ _ => rfl) a b result ?_
  rw [← Tactic.Header.NatCompare.natTest_eq_test, ← Tactic.Header.NatCompare.natTest_eq_test]
  change select (decide (a < b)) (decide (a = b)) = result
  change compareOfLessAndEq a b = result at eqn
  simpa [select, compareOfLessAndEq] using eqn

end CertiLean.EmitC.OrderPair
