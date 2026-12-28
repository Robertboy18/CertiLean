/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Imported
import CertiLean.Tactic.Certify.CheckedTable.Dispatch
import CertiLean.Tactic.Axioms
import Init.Util

/-!
# Running ptrEq on the input graph

The compiler recording supplies both the LCNF body and the Clight program.
Prove the run from actual source objects, including aliases, across the
unchanged integer comparison. Construct the ABI arguments and the common
placement in the final test.
-/

open Lean Lean.Elab Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.Tactic.Certify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

-- Quote the body from the same recording used for the checked file.
run_cmd Command.liftTermElabM do
  let .ok proof ← (Imported.certifyRefinement ``ptrEq).run | throwError "missing ptrEq"
  let record ← evalRecording (proof.refines.getPrefix ++ `record)
  let .ok e := evaluate Config.lp64InlineClosure record | throwError "missing input"
  let some d := e.definitions.find? (·.declaration.name == ``ptrEq) | throwError "missing declaration"
  let .code body := d.declaration.value | throwError "expected code"
  let .ok expr := CertiLean.Tactic.Quote.quoteCode body | throwError "cannot quote"
  addDefinition `CertiLeanTest.Certify.AddressRun.recorded (← Meta.inferType expr)
    expr "The compiler's actual impure code."

namespace CertiLeanTest.Certify.AddressRun

open CertiLean.Runtime (State Primitives)
open Address
open ptrEq.certified

variable {s : State} {p : Placement} {w : BlockAllocation} {a b : SourceValue} {x y : UInt64}

abbrev uid (n : Nat) : FVarId := ⟨.num `_uniq n⟩

/-- Each result comes from a tagged immediate or a heap pointer. -/
theorem isObject (h : Read p w a x) : a.IsObject := by
  cases h <;> trivial

/-- The observed USize values are tested by the ordinary header row. -/
theorem wordTest (bits : System.Platform.numBits = 64) (x y : UInt64) :
    Source.Model.rowCall? ``USize.decEq
    [.scalar (.usize x), .scalar (.usize y)] = some (Source.Model.boolVal (decide (x = y))) := by
  unfold Source.Model.rowCall?
  have lookup : Source.rowOf? ``USize.decEq = some Source.Rows.usizeDecEq := by kernel_rfl
  rw [lookup]
  have same : decide (x.toUSize = y.toUSize) = decide (x = y) := by
    apply decide_eq_decide.mpr
    rw [← USize.toNat_inj, UInt64.toNat_toUSize, UInt64.toNat_toUSize, bits,
      Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt, UInt64.toNat_inj]
  change (if System.Platform.numBits = 64 then
    some (decide (x.toUSize = y.toUSize)).toUInt8 else none).map
    (fun n => Runtime.Value.scalar (.uint8 n)) = _
  rw [ite_eq_left bits, same]
  cases h : decide (x = y) <;> rfl

abbrev Live (s : State) (a : SourceValue) :=
  ∀ b, a = .heap b → (s.heap b).isSome

noncomputable abbrev view (p : Placement) (w : BlockAllocation) (gives : Source.Model.ForeignAnswers) :=
  Address.source checkedFile p w (fun _ => .tagged 0) gives

noncomputable abbrev reads (p : Placement) (w : BlockAllocation) (gives : Source.Model.ForeignAnswers) :=
  (view p w gives).closeCallsAt checkedFile.globals checkedFile.declarations

variable {gives : Source.Model.ForeignAnswers}

/-- Lift one actual address read to the caller's recursive call relation. -/
theorem readStep (h : Read p w a x) (live : Live s a) :
    (reads p w gives).call ``ptrAddrUnsafe [.tagged 0, a] s s (.scalar (.usize x)) :=
  Source.closedCall_prim
    (rt := Runtime.model ((view p w gives).withPartialApply checkedFile.globals))
    (prim := (view p w gives).call)
    (enter := Source.Model.enter) (leave := Source.Model.leave)
    (Or.inr ⟨(), rfl, a, x, ⟨_, rfl, isObject h, rfl⟩, live, h, rfl⟩)

/-- The USize row runs with arbitrary foreign answers. -/
theorem sameAddress (bits : System.Platform.numBits = 64) (gives : Source.Model.ForeignAnswers)
    (s : State) (x y : UInt64) :
    (reads p w gives).call ``USize.decEq [.scalar (.usize x), .scalar (.usize y)] s s
      (Source.Model.boolVal (decide (x = y))) := by
  apply Source.closedCall_prim
    (rt := Runtime.model ((view p w gives).withPartialApply checkedFile.globals))
    (prim := (view p w gives).call)
    (enter := Source.Model.enter) (leave := Source.Model.leave)
  left
  exact Primitives.withTablesIf_of_call (.tables gives)
    (p := Source.Model.primsAt checkedFile.smallTags) (.row (wordTest bits x y))

/-- This is the root body from the actual compiler recording. -/
theorem body : input.code = recorded := by kernel_rfl

abbrev bound (s : State) (a b : SourceValue) :=
  (((Source.Model.enter s).write (uid 3) (.tagged 0)).write (uid 4) a).write (uid 5) b

/-- The original LCNF takes two reads and returns the bit for exact aliasing. -/
theorem eqRun (bits : System.Platform.numBits = 64)
    (left : Read p w a x) (right : Read p w b y) (alive : Live s a) (also : Live s b)
    (gives : Source.Model.ForeignAnswers) : ∃ out,
    Exec (Runtime.model (reads p w gives)) .empty (bound s a b) input.code
      (.returned (Source.Model.boolVal (decide (a = b))) out) ∧
    Source.Model.leave s out = s := by
  rw [body, ← decide_eq_decide.mpr (left.equal_iff right)]
  exact ⟨_, .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) .nil))
    (readStep (s := bound s a b) (gives := gives) left alive)) <|
    .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) .nil))
      (readStep (s := (bound s a b).write (uid 6) (.scalar (.usize x))) (gives := gives) right also)) <|
    .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (sameAddress (p := p) (w := w) bits gives _ x y)) (.return rfl), rfl⟩

/-- Each representation supplied to the ordinary call has the emitted object type. -/
theorem obj (h : Read p w a x) (e : Expr)
    (ty : EmitC.Direct.ofImpureType e = .ok .leanObjectPointer) : GeneratedValueType a e := by
  cases h with
  | tagged => exact .tagged _ _ ty
  | heap => exact .heap _ _ ty

/-- The recorded function takes two object arguments and its erased parameter. -/
theorem arguments (left : Read p w a x) (right : Read p w b y) :
    ParametersTyped input.declaration.params.toList [.tagged 0, a, b] :=
  .cons (.tagged _ _ (by kernel_rfl))
    (.cons (obj left _ (by kernel_rfl)) (.cons (obj right _ (by kernel_rfl)) .nil))

/-- Actual parameter binding reaches the entry state in the execution proof. -/
theorem binding (q : Primitives) (a b : SourceValue) (s : State) :
    bindParams (Runtime.model q) input.declaration.params.toList [.tagged 0, a, b]
      (Source.Model.enter s) = some (bound s a b) := by
  have ids : input.declaration.params.toList.map (·.fvarId) = [uid 3, uid 4, uid 5] := by kernel_rfl
  generalize input.declaration.params.toList = params at ids ⊢
  match params with
  | [u, v, z] =>
    simp only [List.map_cons, List.cons.injEq] at ids
    simp only [bindParams, ids.1, ids.2.1, ids.2.2.1]
    rfl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at ids

/-- No cells must be set up for this file. -/
theorem noCells : checkedFile.TypedCells (fun _ => .tagged 0) := by
  intro e mem
  have empty : checkedFile.module.cells = [] := by kernel_rfl
  rw [empty] at mem
  cases mem

/-- An arbitrary memory is warm for this particular file. -/
theorem warm (w : BlockAllocation) (m : Memory.State) :
    checkedFile.warm (fun _ => .tagged 0) (fun _ => False) w m := by
  unfold CheckedTable.File.warm
  have cells : checkedFile.module.cells = [] := by kernel_rfl
  have statics : checkedFile.module.statics = [] := by kernel_rfl
  rw [cells, statics]
  exact Closing.emptyTables _ _ _ _ _

open CertiLean.Tactic.Header.Inline.ObjectBody (object)

/-- Every admissible argument has a concrete target value that is
unchanged by the actual Clight parameter cast. -/
theorem argument (h : Read p w a x) (program : CheckedProgram) (rt : Runtime.Interface)
    (m : Memory.State) : ∃ v, w.ValueRelation a v ∧
    (clightModel program rt).cast v object object m = some v := by
  cases h with
  | tagged n fit => exact ⟨_, ⟨.tagged n fit, trivial⟩, rfl⟩
  | heap below _ => exact ⟨_, ⟨.heap _, below⟩, rfl⟩

/-- All three object arguments, including the erased type argument,
appear as objects in the generated Clight function. -/
theorem targetArgs (left : Read p w a x) (right : Read p w b y)
    (rt : Runtime.Interface) (m : Memory.State) :
    ∃ targets, w.ArgumentsRelation
        (nonvoidEntries input.declaration.params.toList [.tagged 0, a, b]) targets ∧
      ArgumentsCasted input.program rt m (input.function.parameters.map Prod.snd) targets := by
  have params : input.function.parameters.map Prod.snd = [object, object, object] := by kernel_rfl
  rw [params]
  obtain ⟨_, ra, ca⟩ := argument left input.program rt m
  obtain ⟨_, rb, cb⟩ := argument right input.program rt m
  exact ⟨_, .cons ⟨.tagged 0 (by decide), trivial⟩ (.cons ra (.cons rb .nil)),
    .cons rfl (.cons ca (.cons cb .nil))⟩

/-- The same slots place the observed header bytes of every input
object in a bounded graph. Arguments can alias. -/
theorem placedGraph {need : RouteNeeds} {codes : Name → Value} {strings : Prop}
    {reserved : Block → Prop} {m : Memory.State} {size : Nat}
    (header : 8 ≤ size) (aligned : size % 4 = 0)
    (fits : w.targetNext.toNat * size ≤ 2 ^ 64)
    (held : HeapHeld need codes strings reserved w s m) (value : GraphValue s a) :
    Live s a ∧ ∃ x, Read (Placement.slots size header aligned) w a x := by
  cases value with
  | small fits => exact ⟨(fun _ h => nomatch h), _, .tagged _ fits⟩
  | @pointer loc o stored =>
    have below : loc < w.sourceNext := by
      rw [← held.sourceNext_eq]
      exact held.wellFormed.heapBelowNext _ _ stored
    have room : (w.embedding loc).toNat * size + size ≤ 2 ^ 64 := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right size (w.embedding.maps_below below)) fits
    refine ⟨?_, _, .heap below (Placement.slots_read header aligned room ?_)⟩
    · intro addr same
      cases same
      rw [stored]
      rfl
    · change 0 < size
      omega

/-- The canonical runtime supplies the placement contract. -/
noncomputable abbrev placed (p : Placement) (gives : Source.Model.ForeignAnswers) :=
  CheckedTable.canonical input.program gives (Address.entries p)

/-- Run the original generated C code at any held memory. Construct the
source run and instantiate the runtime's placement contract. -/
theorem compare (bits : System.Platform.numBits = 64)
    (left : Read p w a x) (right : Read p w b y) (alive : Live s a) (also : Live s b)
    (codes : Name → Value) (m : Memory.State)
    (held : HeapHeld checkedFile.need.toRouteNeeds codes (RouteStrings input.program)
      (fun _ => False) w s m) (gives : Source.Model.ForeignAnswers)
    (targets : List Value)
    (rep : w.ArgumentsRelation
      (nonvoidEntries input.declaration.params.toList [.tagged 0, a, b]) targets)
    (cast : ArgumentsCasted input.program (placed p gives (MpzGhost.withMalloc w s.heap).headed)
      m (input.function.parameters.map Prod.snd) targets) :
    ∀ caller locals temps continuation temporary,
      ClightCallReturns input.program (placed p gives (MpzGhost.withMalloc w s.heap).headed)
        dispatcherIds (fun _ => False) (fun _ => False) input.function targets
        caller locals temps continuation temporary m w
        (GeneratedValueType · input.declaration.type) s
        (Source.Model.boolVal (decide (a = b))) := by
  have none : checkedFile.need.byteWrites = false := by kernel_rfl
  have closed : checkedFile.need.closures = false := by kernel_rfl
  have calls := verified.calls noCells held
    (fun on => False.elim (Bool.false_ne_true (none.symm.trans on))) (warm w m)
    gives p (placed p gives) (CheckedTable.canonical_ready _ _ _)
  rw [ite_eq_right (show ¬ checkedFile.need.closures = true from
    fun on => Bool.false_ne_true (closed.symm.trans on))] at calls
  obtain ⟨out, run, back⟩ := eqRun bits left right alive also gives
  have returns := calls _ _ _ _ (arguments left right) (binding _ _ _ _) run targets rep cast
  rw [back] at returns
  exact returns

/-- At every bounded input graph the compiler's actual target runs on the
images of any two live objects and returns the equality bit. Both LP64
immediates and heap objects are allowed, with or without sharing. -/
theorem allInputs (bits : System.Platform.numBits = 64)
    (codes : Name → Value) (m : Memory.State)
    (held : HeapHeld checkedFile.need.toRouteNeeds codes (RouteStrings input.program)
      (fun _ => False) w s m)
    (gives : Source.Model.ForeignAnswers) (size : Nat)
    (header : 8 ≤ size) (aligned : size % 4 = 0) (fits : w.targetNext.toNat * size ≤ 2 ^ 64)
    (left : GraphValue s a) (right : GraphValue s b) :
    let rt := placed (Placement.slots size header aligned) gives (MpzGhost.withMalloc w s.heap).headed
    ∃ targets, w.ArgumentsRelation
        (nonvoidEntries input.declaration.params.toList [.tagged 0, a, b]) targets ∧
      ∀ caller locals temps continuation temporary,
        ClightCallReturns input.program rt dispatcherIds (fun _ => False) (fun _ => False)
          input.function targets caller locals temps continuation temporary m w
          (GeneratedValueType · input.declaration.type) s
          (Source.Model.boolVal (decide (a = b))) := by
  intro rt
  obtain ⟨alive, _, l⟩ := placedGraph header aligned fits held left
  obtain ⟨also, _, r⟩ := placedGraph header aligned fits held right
  obtain ⟨args, rep, cast⟩ := targetArgs l r rt m
  exact ⟨args, rep, compare bits l r alive also codes m held gives args rep cast⟩

#assert_axioms compare
#assert_axioms ptrEq.certified.refines
#assert_axioms ptrEq.certified.refines_graph
#assert_axioms allInputs

end CertiLeanTest.Certify.AddressRun
