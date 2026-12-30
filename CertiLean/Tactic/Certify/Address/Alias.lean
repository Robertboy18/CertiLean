/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Graphs
public import CertiLean.Source.Claim.NameCall
public import Lean.Data.Name
import all Lean.Data.Name

/-! # Termination and readback of address comparisons

The allocation, placement and direct callees are those of the checked
file. A shared address establishes equality for a functional readback.
Distinct addresses can still hold equal values, so only the shared case
lets the caller skip a structural comparison.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Runtime (State Primitives)

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {p : Placement} {w : BlockAllocation} {value : Name → SourceValue}
  {a b : SourceValue} {x y : UInt64} {s : State} {gives : Source.Model.ForeignAnswers}

/-- A pointer must name a live object. An immediate has no heap obligation. -/
def Live (s : State) (a : SourceValue) := ∀ loc, a = .heap loc → (s.heap loc).isSome

/-- Either form of an observable address is an object at the ABI. -/
theorem Read.isObject (h : Read p w a x) : a.IsObject := by
  cases h <;> trivial

/-- The unsigned comparison gives exactly the LP64 equality bit. -/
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

/-- Address reads in the same file and caller graph as the Clight call. -/
noncomputable abbrev reads (file : CheckedTable.File input) (p : Placement)
    (w : BlockAllocation) (value : Name → SourceValue) (gives : Source.Model.ForeignAnswers) :=
  (source file p w value gives).closeCallsAt file.globals file.declarations

/-- A live represented object supplies the actual address read. -/
theorem Read.step (h : Read p w a x) (live : Live s a) :
    (reads file p w value gives).call ``ptrAddrUnsafe [.tagged 0, a] s s (.scalar (.usize x)) :=
  Source.closedCall_prim
    (rt := Runtime.model ((source file p w value gives).withPartialApply file.globals))
    (prim := (source file p w value gives).call)
    (enter := Source.Model.enter) (leave := Source.Model.leave)
    (Or.inr ⟨(), rfl, a, x, ⟨_, rfl, h.isObject, rfl⟩, live, h, rfl⟩)

/-- The comparison is a header call for every choice of foreign answers. -/
theorem sameAddress (row : file.stored value ``USize.decEq = none)
    (bits : System.Platform.numBits = 64) (s : State) (x y : UInt64) :
    (reads file p w value gives).call ``USize.decEq [.scalar (.usize x), .scalar (.usize y)] s s
      (Source.Model.boolVal (decide (x = y))) := by
  apply Source.closedCall_prim
    (rt := Runtime.model ((source file p w value gives).withPartialApply file.globals))
    (prim := (source file p w value gives).call)
    (enter := Source.Model.enter) (leave := Source.Model.leave)
  left
  change ((Source.Model.routePrims (.tables gives) file.smallTags).withWarmCells
    (file.stored value)).call _ _ _ _ _
  rw [Primitives.withWarmCells_call_other row]
  exact Primitives.withTablesIf_of_call (.tables gives)
    (p := Source.Model.primsAt file.smallTags) (.row (wordTest bits x y))

/-- The test may return its Boolean or select an arm returning a byte.
Only the selected arm needs to be constant. -/
inductive Exit : Code .impure → FVarId → Bool → SourceValue → Prop
  | bit {i test} : Exit (.return i) i test (Source.Model.boolVal test)
  | branch {cases : Cases .impure} {d : LetDecl .impure} {test : Bool} {byte : UInt8}
      (select : selectAlt? (if test then 1 else 0) cases.alts.toList =
        some (.let d (.return d.fvarId))) (literal : d.value = .lit (.uint8 byte)) :
      Exit (.cases cases) cases.discr test (.scalar (.uint8 byte))

/-- Read the flag just bound by the comparison. The selected arm only
writes a local, so restoring the caller recovers the original heap. -/
theorem Exit.run {tail : Code .impure} {id : FVarId} {flag : Bool} {answer : SourceValue}
    (finish : Exit tail id flag answer) (joins : JoinEnv) (caller : State) :
    ∃ out, Exec (Runtime.model (reads file p w value gives)) joins
      (s.write id (Source.Model.boolVal flag)) tail (.returned answer out) ∧
      Source.Model.leave caller out = Source.Model.leave caller s := by
  cases finish with
  | bit =>
    exact ⟨_, .return ((State.read_write s id id _).trans (ite_eq_left rfl)), rfl⟩
  | @branch cases d _ byte select literal =>
    let rt := Runtime.model (reads file p w value gives)
    let bound := s.write cases.discr (Source.Model.boolVal flag)
    have tag : rt.tag (Source.Model.boolVal flag) bound = some (if flag then 1 else 0) := by
      cases flag <;> exact Runtime.Value.readTag?_uint8 _ _ _
    have step : EvalLet rt bound d.type d.value bound (.scalar (.uint8 byte)) := by
      rw [literal]
      exact .literal Runtime.LiteralEvaluation.uint8
    exact ⟨_, .cases ((State.read_write s cases.discr cases.discr _).trans (ite_eq_left rfl))
      tag select (.letStep step (.return
        ((State.read_write bound d.fvarId d.fvarId _).trans (ite_eq_left rfl)))), rfl⟩

/-- A pair of borrowed address reads followed by the ordinary equality row.
The first write must preserve the second argument, the second the first result. -/
inductive Compare : Code .impure → FVarId → FVarId → Bool → SourceValue → Prop
  | jp {d : FunDecl .impure} {body i j flag out} (shape : Compare body i j flag out) :
      Compare (.jp d body) i j flag out
  | mk {l r test : LetDecl .impure} {i j : FVarId}
      (first : l.value = .fap ``ptrAddrUnsafe #[.erased, .fvar i])
      (second : r.value = .fap ``ptrAddrUnsafe #[.erased, .fvar j])
      (eq : test.value = .fap ``USize.decEq #[.fvar l.fvarId, .fvar r.fvarId])
      (right : j.name ≠ l.fvarId.name) (left : l.fvarId.name ≠ r.fvarId.name)
      {tail flag answer} (finish : Exit tail test.fvarId flag answer) :
      Compare (.let l (.let r (.let test tail))) i j flag answer

/-- Construct the run, including its returned value and unchanged caller state. -/
theorem Compare.run {code : Code .impure} {i j : FVarId} {flag : Bool} {answer : SourceValue}
    (shape : Compare code i j flag answer) (bit : flag = decide (a = b))
    (row : file.stored value ``USize.decEq = none)
    (bits : System.Platform.numBits = 64) (left : Read p w a x) (right : Read p w b y)
    (alive : Live s a) (also : Live s b)
    (arg₁ : s.read i = some a) (arg₂ : s.read j = some b) (caller : State)
    (joins : JoinEnv := .empty) :
    ∃ out, Exec (Runtime.model (reads file p w value gives)) joins s code
      (.returned answer out) ∧
      Source.Model.leave caller out = Source.Model.leave caller s := by
  induction shape generalizing joins with
  | @jp d body i j flag answer _ ih =>
    obtain ⟨out, run, back⟩ := ih bit arg₁ arg₂ (joins.insert d)
    exact ⟨out, .joinPoint run, back⟩
  | @mk l r test i j first second eq keep next tail flag answer finish =>
    have result : flag = decide (x = y) :=
      bit.trans (decide_eq_decide.mpr (left.equal_iff right)).symm
    rw [result] at finish
    let rt := Runtime.model (reads file p w value gives)
    let s₁ := s.write l.fvarId (.scalar (.usize x))
    let s₂ := s₁.write r.fvarId (.scalar (.usize y))
    have h₁ : EvalLet rt s l.type l.value s (.scalar (.usize x)) := by
      rw [first]
      exact .fullApply (.cons .erased (.cons (.fvar arg₁) .nil)) (left.step alive)
    have h₂ : EvalLet rt s₁ r.type r.value s₁ (.scalar (.usize y)) := by
      rw [second]
      have arg : s₁.read j = some b := by simp [s₁, keep, arg₂]
      exact .fullApply (.cons .erased (.cons (.fvar arg) .nil)) (right.step also)
    have h₃ : EvalLet rt s₂ test.type test.value s₂ (Source.Model.boolVal (decide (x = y))) := by
      rw [eq]
      have a₁ : s₂.read l.fvarId = some (.scalar (.usize x)) := by
        simp [s₂, s₁, State.read_write, next]
      have a₂ : s₂.read r.fvarId = some (.scalar (.usize y)) := by
        simp [s₂, State.read_write]
      exact .fullApply (.cons (.fvar a₁) (.cons (.fvar a₂) .nil)) (sameAddress row bits _ x y)
    obtain ⟨out, run, back⟩ := finish.run (file := file) (p := p) (w := w)
      (value := value) (gives := gives) (s := s₂) joins caller
    exact ⟨out, .letStep h₁ (.letStep h₂ (.letStep h₃ run)), back⟩

/-- Construct a terminating Clight execution for a checked address comparison. The
shape selects the result and proves a return for every caller frame. Supply
the real parameter bindings, object placement, memory and argument casts.
No termination hypothesis or equality of separately allocated objects is used. -/
theorem Verified.alias {ordinary : List Contract.Entry} {codes : Name → Value}
    {reserved : Block → Prop} {m : Memory.State} {i j : FVarId} {bound : State}
    {rt : MpzGhost → Runtime.Interface}
    {answer : SourceValue} {stores : Bool} (v : Verified file member ordinary stores)
    (shape : Compare member.code i j (decide (a = b)) answer)
    (row : file.stored value ``USize.decEq = none)
    (typed : file.TypedCells value) (closed : file.need.closures = false)
    (held : HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved w s m)
    (bytes : file.need.byteWrites = true → ByteStorage w s m)
    (warm : file.warm value reserved w m)
    (runtime : RouteRuntime input.program rt (.tables gives) (ordinary ++ entries p))
    (bits : System.Platform.numBits = 64)
    (left : Read p w a x) (right : Read p w b y) (alive : Live bound a) (also : Live bound b)
    (args : List SourceValue)
    (params : ParametersTyped member.declaration.params.toList args)
    (bind : bindParams (Runtime.model (reads file p w value gives))
      member.declaration.params.toList args (Source.Model.enter s) = some bound)
    (arg₁ : bound.read i = some a) (arg₂ : bound.read j = some b)
    (targets : List Value)
    (rep : w.ArgumentsRelation (nonvoidEntries member.declaration.params.toList args) targets)
    (cast : ArgumentsCasted input.program (rt (MpzGhost.withMalloc w s.heap).headed)
      m (member.function.parameters.map Prod.snd) targets) :
    ∀ caller locals temps continuation temporary,
      ClightCallReturns input.program (rt (MpzGhost.withMalloc w s.heap).headed)
        dispatcherIds reserved reserved member.function targets caller locals temps continuation
        temporary m w (GeneratedValueType · member.declaration.type)
        (Source.Model.leave s bound) answer := by
  have calls := v.calls typed held bytes warm gives p rt runtime
  rw [ite_eq_right (show ¬ file.need.closures = true from
    fun on => Bool.false_ne_true (closed.symm.trans on))] at calls
  obtain ⟨out, run, back⟩ := shape.run (gives := gives) rfl row bits left right alive also arg₁ arg₂ s
  have returns := calls _ _ _ _ params bind run targets rep cast
  rw [back] at returns
  exact returns

/-- A reflexive operation can answer immediately on a shared object. A
different representation of the same value still invokes the real operation. -/
theorem aliasShortcut {α β : Type} (rep : α → SourceValue → Prop)
    (unique : ∀ {a b v}, rep a v → rep b v → a = b)
    (op : α → α → β) (same : β) (refl : ∀ a, op a a = same)
    {u v : α} (lhs : rep u a) (rhs : rep v b) :
    (if a = b then same else op u v) = op u v := by
  split
  · rename_i eq
    subst b
    rw [unique lhs rhs, refl]
  · rfl

/-- The equal-address branch of Lean's `Name.quickCmp` implementation
agrees with the logical comparison for every represented pair of names.
No characterization of the opaque name hash is needed. -/
theorem quickCmpShortcut {hash : Name → UInt64} {u v : Name}
    (lhs : Source.Model.NameAt hash s u a) (rhs : Source.Model.NameAt hash s v b) :
    (if a = b then Ordering.eq else u.quickCmp v) = u.quickCmp v := by
  apply aliasShortcut (Source.Model.NameAt hash s) Source.Model.NameAt.unique
    Name.quickCmp Ordering.eq _ lhs rhs
  intro n
  unfold Name.quickCmp
  rw [Std.ReflOrd.compare_self]
  suffices h : n.quickCmpAux n = .eq from h
  induction n with
  | anonymous => rfl
  | str p t ih => simp [Name.quickCmpAux, ih]
  | num p k ih => simp [Name.quickCmpAux, ih]

/-- Read back the equal-address exit of any name comparator returning
the standard Ordering tag. This supplies the shape premise of `Verified.alias`
with the result of Lean's logical comparison for all shared inputs. Two
distinct inputs still require verification of the other arm. -/
theorem Compare.quickCmp {code : Code .impure} {i j : FVarId}
    (shape : Compare code i j true (.scalar (.uint8 1)))
    {hash : Name → UInt64} {u v : Name}
    (lhs : Source.Model.NameAt hash s u a) (rhs : Source.Model.NameAt hash s v a) :
    Compare code i j (decide (a = a)) (.scalar (.uint8 (u.quickCmp v).ctorIdx.toUInt8)) := by
  have same := quickCmpShortcut lhs rhs
  rw [ite_eq_left rfl] at same
  rw [← same, decide_eq_true rfl]
  exact shape

end CertiLean.CompCert.V318.Concrete.Runtime.Address
