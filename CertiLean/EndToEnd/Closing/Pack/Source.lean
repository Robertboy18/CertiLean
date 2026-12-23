/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Ownership.MarkTotal
import CertiLean.EndToEnd.Closing.ForwardedInitializer
import CertiLean.Source.Readback

/-! # Evaluating constructor-building initializers

`Graph` and `WordFrame` describe the source states of such an initializer: the heap lies below the
allocation frontier, which is at least a base, and every counted object lies at an address at
least that base and is a constructor with present fields; the listed roots are persistent and
present, and locals are present, except the scalar locals (`Words`), which hold their recorded
scalars. `Frame` is the case with no scalar local.

`valueWith? scalars` evaluates a body of lets, persistent increments and a returned object, a tagged
word or a heap address, passing calls to a `Handler`. With `scalars` it also binds scalar literals and
writes scalar locals to the scalar fields of the constructor allocated last. `runWith?` is the case of a
heap address. `SoundWith scalars` is the contract of the handler:
it answers for the frames that such a run reaches, which have no scalar local when `scalars` is
false. Under it and the stored values of the listed roots, `evaluateWith_sound` and `valueWith_sound` show
that each successful evaluation is a source execution in `machine P stored` that keeps the graph, and
`buildValueWith` adds a persistence walk of the result after leaving the frame; `runWith_sound` and
`buildWith` are their cases for a heap address. `Sound`, `evaluate`, `run?` and their theorems are the
case `scalars := false`.
-/

namespace CertiLean.EndToEnd.Closing.Pack

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLean.Runtime

/-- Counted objects must lie above the old frontier and have constructor fields. Uncounted children may be
arrays, strings or any other payload, and several fields may point to them. -/
structure Graph (base : Nat) (s : State) : Prop where
  frontier : base ≤ s.next
  below : s.HeapBelowNext
  fields : ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted →
    ∃ vs us bs, o.payload = .constructor vs us bs ∧ base ≤ a ∧ ∀ v ∈ vs, PresentValue s v

variable {base : Nat} {s : State} {names : List Name} {value : Name → Value}

/-- Marking only visits children of counted constructors. -/
theorem Graph.closed (g : Graph base s) : s.MarkClosed := by
  intro a o found nz
  obtain ⟨vs, _, _, payload, _, live⟩ := g.fields a o found nz
  exact ⟨vs, by rw [payload]; rfl, live⟩

/-- Returning to a caller restores its locals and leaves the graph intact. -/
theorem Graph.leave (g : Graph base s) (caller : State) : Graph base (Source.Model.leave caller s) := by
  refine ⟨g.frontier, g.below, ?_⟩
  intro a o found nz
  obtain ⟨vs, us, bs, payload, fresh, live⟩ := g.fields a o found nz
  exact ⟨vs, us, bs, payload, fresh, fun v mem => PresentValue.mono (fun _ h => h) (live v mem)⟩

/-- The locals of a body that hold unboxed scalars, with their values. -/
abbrev Words := List (FVarId × Scalar)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- The scalar recorded for the local `x`. Names are compared by their bytes, as `State.write`
does. -/
def Words.find (w : Words) (x : FVarId) : Option Scalar :=
  match w with
  | [] => none
  | (y, c) :: w => if x.name = y.name then some c else Words.find w x

/-- Two locals with the same name, compared by its bytes. -/
def sameLocal (x y : FVarId) : Bool := decide (x.name = y.name)

/-- The comparison decides equality of locals. -/
theorem of_sameLocal {x y : FVarId} (ok : sameLocal x y = true) : x = y := by
  cases x
  cases y
  exact congrArg FVarId.mk (of_decide_eq_true ok)

end ByteComparisons

/-- A frame may read the supplied persistent roots and any local it bound. The locals of `w` hold
their recorded scalars and every other local is present. -/
structure WordFrame (base : Nat) (names : List Name) (value : Name → Value) (w : Words) (s : State) :
    Prop extends Graph base s where
  roots : ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n)
  locals : ∀ x v, w.find x = none → s.read x = some v → PresentValue s v
  words : ∀ x c, w.find x = some c → s.read x = some (.scalar c)

/-- A frame with no scalar local: it may read the supplied persistent roots and any local it bound. -/
abbrev Frame (base : Nat) (names : List Name) (value : Name → Value) (s : State) : Prop :=
  WordFrame base names value [] s

/-- A graph with persistent roots and present locals is a frame. -/
theorem Frame.mk {base : Nat} {names : List Name} {value : Name → Value} {s : State}
    (graph : Graph base s) (roots : ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n))
    (locals : ∀ x v, s.read x = some v → PresentValue s v) : Frame base names value s :=
  ⟨graph, roots, fun x v _ => locals x v, fun _ _ h => nomatch h⟩

/-- The graph of a frame. -/
theorem Frame.toGraph {base : Nat} {names : List Name} {value : Name → Value} {s : State}
    (self : Frame base names value s) : Graph base s :=
  WordFrame.toGraph self

/-- The roots of a frame are persistent and present. -/
theorem Frame.roots {base : Nat} {names : List Name} {value : Name → Value} {s : State}
    (self : Frame base names value s) :
    ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n) :=
  WordFrame.roots self

/-- Every local of a frame is present. -/
theorem Frame.locals {base : Nat} {names : List Name} {value : Name → Value} {s : State}
    (self : Frame base names value s) : ∀ x v, s.read x = some v → PresentValue s v :=
  fun x v => WordFrame.locals self x v rfl

variable {w : Words}

/-- Writing a live value to a local that holds no scalar keeps every lookup in the frame live. -/
theorem WordFrame.write (f : WordFrame base names value w s) (x : FVarId) {v : Value}
    (live : PresentValue s v) (free : w.find x = none) :
    WordFrame base names value w (s.write x v) := by
  refine ⟨⟨f.frontier, f.below, ?_⟩, ?_, ?_, ?_⟩
  · intro a o found nz
    obtain ⟨vs, us, bs, payload, fresh, all⟩ := f.fields a o found nz
    exact ⟨vs, us, bs, payload, fresh, fun w mem => PresentValue.mono (fun _ h => h) (all w mem)⟩
  · intro n mem
    exact ⟨(f.roots n mem).1, PresentValue.mono (fun _ h => h) (f.roots n mem).2⟩
  · intro y u other read
    rw [State.read_write] at read
    apply PresentValue.mono (state := s) (fun _ h => h)
    split at read
    · cases read; exact live
    · exact f.locals _ _ other read
  · intro y c found
    rw [State.read_write, ite_eq_right (fun eq => by
      obtain rfl : y = x := congrArg FVarId.mk eq
      rw [free] at found
      contradiction)]
    exact f.words y c found

/-- Writing a live value keeps every lookup in the frame live. -/
theorem Frame.write (f : Frame base names value s) (x : FVarId) {v : Value} (live : PresentValue s v) :
    Frame base names value (s.write x v) :=
  WordFrame.write f x live rfl

/-- Binding a scalar to a local records it. No object changes. -/
theorem WordFrame.word (f : WordFrame base names value w s) (x : FVarId) (c : Scalar) :
    WordFrame base names value ((x, c) :: w) (s.write x (.scalar c)) := by
  refine ⟨⟨f.frontier, f.below, ?_⟩, ?_, ?_, ?_⟩
  · intro a o found nz
    obtain ⟨vs, us, bs, payload, fresh, all⟩ := f.fields a o found nz
    exact ⟨vs, us, bs, payload, fresh, fun v mem => PresentValue.mono (fun _ h => h) (all v mem)⟩
  · intro n mem
    exact ⟨(f.roots n mem).1, PresentValue.mono (fun _ h => h) (f.roots n mem).2⟩
  · intro y v other read
    unfold Words.find at other
    split at other
    · contradiction
    · rename_i ne
      rw [State.read_write, ite_eq_right ne] at read
      exact PresentValue.mono (state := s) (fun _ h => h) (f.locals y v other read)
  · intro y d found
    unfold Words.find at found
    split at found
    · rename_i eq
      cases found
      rw [State.read_write, ite_eq_left eq]
    · rename_i ne
      rw [State.read_write, ite_eq_right ne]
      exact f.words y d found

/-- Allocation above the frontier preserves persistent roots and all live
values. The fresh object's fields may repeat any earlier live address. -/
theorem WordFrame.ctor (f : WordFrame base names value w s) (info : CtorInfo) {vs : List Value}
    (live : ∀ v ∈ vs, PresentValue s v) :
    WordFrame base names value w (s.constructorAllocation info vs).1 ∧
      PresentValue (s.constructorAllocation info vs).1 (s.constructorAllocation info vs).2 ∧
      (∀ a o, s.heap a = some o → (s.constructorAllocation info vs).1.heap a = some o) := by
  unfold State.constructorAllocation
  split
  · exact ⟨f, trivial, fun _ _ h => h⟩
  let t := (s.allocateConstructor info vs).1
  have kept : ∀ a o, s.heap a = some o → t.heap a = some o := by
    intro a o found
    exact (s.allocateConstructor_heap_of_lt info vs (f.below a o found)).trans found
  have remains : ∀ {v}, PresentValue s v → PresentValue t v := by
    intro v hp
    refine PresentValue.mono ?_ hp
    intro a h
    obtain ⟨o, lookup⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨o, kept a o lookup⟩
  refine ⟨⟨⟨Nat.le.step f.frontier, s.allocate_heapBelowNext _ f.below, ?_⟩, ?_, ?_, f.words⟩, ?_, kept⟩
  · intro a o found nz
    change (if a = s.next then some (HeapObject.initialConstructor info vs)
      else s.heap a) = some o at found
    split at found
    · subst a; cases found; exact ⟨vs, _, _, rfl, f.frontier, fun v mem => remains (live v mem)⟩
    · obtain ⟨us, ws, bs, payload, fresh, all⟩ := f.fields a o found nz
      exact ⟨us, ws, bs, payload, fresh, fun v mem => remains (all v mem)⟩
  · intro n mem
    refine ⟨?_, remains (f.roots n mem).2⟩
    intro a eq
    obtain ⟨o, lookup, zero⟩ := (f.roots n mem).1 a eq
    exact ⟨o, kept _ _ lookup, zero⟩
  · exact fun x v other found => remains (f.locals x v other found)
  · simp [PresentValue, State.allocateConstructor, State.allocate, Heap.insert]

/-- `WordFrame.ctor` with no scalar local. -/
theorem Frame.ctor (f : Frame base names value s) (info : CtorInfo) {vs : List Value}
    (live : ∀ v ∈ vs, PresentValue s v) :
    Frame base names value (s.constructorAllocation info vs).1 ∧
      PresentValue (s.constructorAllocation info vs).1 (s.constructorAllocation info vs).2 ∧
      (∀ a o, s.heap a = some o → (s.constructorAllocation info vs).1.heap a = some o) :=
  WordFrame.ctor f info live

/-- A warm initializer calls members of its module and reads from its certified table. -/
abbrev machine (P : List (Decl .impure)) (stored : Name → Option Value) :=
  CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCallsAt
    (GlobalInfo.ofDecls P) P)

variable {P : List (Decl .impure)} {stored : Name → Option Value}

/-- No argument is a scalar local. -/
def objects (w : Words) (as : List (Arg .impure)) : Bool :=
  as.all fun
    | .fvar x => (w.find x).isNone
    | _ => true

/-- With no scalar local, every argument passes. -/
theorem objects_nil (as : List (Arg .impure)) : objects [] as = true := by
  rw [objects, List.all_eq_true]
  intro a _
  cases a <;> rfl

/-- All object arguments in a frame are present, including erased fields. -/
theorem WordFrame.args (f : WordFrame base names value w s) {as : List (Arg .impure)} {vs : List (machine P stored).Value}
    (args : EvalArgs (machine P stored) s as vs) (free : objects w as = true) :
    ∀ v ∈ vs, PresentValue s v := by
  induction args with
  | nil => simp
  | cons a _ ih =>
    simp only [objects, List.all_cons, Bool.and_eq_true] at free
    intro v mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst v
      cases a with
      | erased => trivial
      | fvar read => exact f.locals _ _ (Option.isNone_iff_eq_none.mp free.1) read
    · exact ih free.2 v rest

/-- All object arguments in a frame with no scalar local are present, including erased fields. -/
theorem Frame.args (f : Frame base names value s) {as : List (Arg .impure)} {vs : List (machine P stored).Value}
    (args : EvalArgs (machine P stored) s as vs) : ∀ v ∈ vs, PresentValue s v :=
  WordFrame.args f args (objects_nil as)

/-- A call handler: from a callee name, argument values and a state it returns the final state
and the result, or `none`. `Sound` states when its successful results are source calls. -/
abbrev Handler := Name → List Value → State → Option (State × Value)

/-- Each successful helper call must implement the source call relation
and frame every pre-existing object, even one not passed as an argument. The handler answers for
the frames with no scalar local, and with `scalars` for those with scalar locals too. -/
def SoundWith (scalars : Bool) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (call : Handler) : Prop :=
  ∀ {base} {w : Words} {s t : State} {n} {vs : List Value} {v}, (scalars = false → w = []) →
    WordFrame base names value w s → (∀ x ∈ vs, PresentValue s x) → call n vs s = some (t, v) →
    (machine P stored).call n vs s t v ∧ WordFrame base names value w t ∧ PresentValue t v ∧
      (∀ a o, s.heap a = some o → t.heap a = some o)

/-- Each successful helper call must implement the source call relation
and frame every pre-existing object, even one not passed as an argument. -/
def Sound (P : List (Decl .impure)) (stored : Name → Option Value) (names : List Name)
    (value : Name → Value) (call : Handler) : Prop :=
  ∀ {base} {s t : State} {n} {vs : List Value} {v}, Frame base names value s → (∀ x ∈ vs, PresentValue s x) →
    call n vs s = some (t, v) →
    (machine P stored).call n vs s t v ∧ Frame base names value t ∧ PresentValue t v ∧
      (∀ a o, s.heap a = some o → t.heap a = some o)

variable {call : Handler}

/-- `Sound` is all that a run with no scalar local asks. -/
theorem Sound.plain (sound : Sound P stored names value call) :
    SoundWith false P stored names value call := by
  intro _ _ _ _ _ _ _ plain f live eq
  obtain rfl := plain rfl
  exact sound f live eq

/-- Every handler that meets the general contract is `Sound`. -/
theorem SoundWith.sound {scalars : Bool} (sound : SoundWith scalars P stored names value call) :
    Sound P stored names value call :=
  fun f live eq => sound (fun _ => rfl) f live eq

/-- Evaluate one let value that is no scalar literal; no argument may be a scalar local. A constructor reads its arguments before allocating; a `.fap` of a
listed name without arguments returns the value of that persistent root; any other `.fap`
evaluates its arguments and passes them to `call`; a natural literal below `smallNatBound` gives a
tagged value; an erased value stays erased. Any other let value gives `none`. -/
def evaluateWith (call : Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (w : Words) (s : State) :
    LetValue .impure → Option (State × Value)
  | .ctor info args =>
    if objects w args.toList then
      (Source.Readback.evalArgs? (machine P stored) s args.toList).map (s.constructorAllocation info)
    else none
  | .fap n args =>
    if n ∈ names ∧ args.toList = [] then some (s, value n)
    else if objects w args.toList then
      (Source.Readback.evalArgs? (machine P stored) s args.toList).bind fun vs => call n vs s
    else none
  | .lit (.nat n) =>
    if n < smallNatBound RuntimeLimits.lean64 then some (s, .tagged n) else none
  | .erased => some (s, Value.erased)
  | _ => none

/-- Evaluate one let value with no scalar local (`evaluateWith`). -/
def evaluate (call : Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) :
    LetValue .impure → Option (State × Value) :=
  evaluateWith call P stored names value [] s

/-- The executable check provides an actual LCNF step and the live inputs
for the next step, for every assignment of values to the warm roots. -/
theorem evaluateWith_sound {scalars : Bool} (sound : SoundWith scalars P stored names value call)
    (plain : scalars = false → w = []) (f : WordFrame base names value w s)
    (table : ∀ n ∈ names, stored n = some (value n))
    {rhs : LetValue .impure} {t : State} {v : Value}
    (eq : evaluateWith call P stored names value w s rhs = some (t, v)) (ty : Expr) :
    EvalLet (machine P stored) s ty rhs t v ∧ WordFrame base names value w t ∧
      PresentValue t v ∧ (∀ a o, s.heap a = some o → t.heap a = some o) := by
  unfold evaluateWith at eq
  split at eq
  · rename_i info args
    split at eq
    · rename_i free
      obtain ⟨vs, found, same⟩ := Option.map_eq_some_iff.mp eq
      have arguments := Source.Readback.evalArgs?_sound found
      have good := f.ctor info (f.args arguments free)
      rw [same] at good
      exact ⟨.constructor arguments (ConstructorAllocation.iff_constructorAllocation_eq.mpr same), good⟩
    · contradiction
  · rename_i n args
    split at eq
    · rename_i ok
      cases eq
      have cell := table n ok.1
      refine ⟨.fullApply (values := []) ?_ ?_, f, (f.roots n ok.1).2, fun _ _ h => h⟩
      · rw [ok.2]; exact .nil
      · apply Source.closedCall_prim
        rw [Primitives.withWarmCells_call_stored cell]
        exact .read cell (f.roots n ok.1).1
    · split at eq
      · rename_i free
        obtain ⟨vs, args, callEq⟩ := Option.bind_eq_some_iff.mp eq
        have arguments := Source.Readback.evalArgs?_sound args
        obtain ⟨run, rest⟩ := sound plain f (f.args arguments free) callEq
        exact ⟨.fullApply arguments run, rest⟩
      · contradiction
  · split at eq
    · rename_i small
      cases eq
      exact ⟨.literal (.natImmediate small), f, trivial, fun _ _ h => h⟩
    · contradiction
  · cases eq; exact ⟨.erased, f, trivial, fun _ _ h => h⟩
  · contradiction

/-- `evaluateWith_sound` with no scalar local: the handler answers for `Frame` only. -/
theorem evaluate_sound (sound : Sound P stored names value call) (f : Frame base names value s)
    (table : ∀ n ∈ names, stored n = some (value n))
    {rhs : LetValue .impure} {t : State} {v : Value}
    (eq : evaluate call P stored names value s rhs = some (t, v)) (ty : Expr) :
    EvalLet (machine P stored) s ty rhs t v ∧ Frame base names value t ∧
      PresentValue t v ∧ (∀ a o, s.heap a = some o → t.heap a = some o) :=
  evaluateWith_sound sound.plain (fun _ => rfl) f table eq ty

/-- The unboxed scalar of a literal. -/
def word? : LetValue .impure → Option Scalar
  | .lit (.uint8 c) => some (.uint8 c)
  | .lit (.uint16 c) => some (.uint16 c)
  | .lit (.uint32 c) => some (.uint32 c)
  | .lit (.uint64 c) => some (.uint64 c)
  | .lit (.usize c) => some (.usize c)
  | _ => none

/-- A scalar literal leaves the state unchanged. -/
theorem word_sound {rhs : LetValue .impure} {c : Scalar} (eq : word? rhs = some c) (s : State)
    (ty : Expr) : EvalLet (machine P stored) s ty rhs s (.scalar c) := by
  unfold word? at eq
  split at eq <;> cases eq
  · exact .literal .uint8
  · exact .literal .uint16
  · exact .literal .uint32
  · exact .literal .uint64
  · exact .literal .usize

/-- A check by names that the scalar `c` has the IR type `type`. -/
def wordTyped (c : Scalar) (type : Expr) : Bool :=
  match c.impureType, type with
  | .const m [], .const n [] => decide (m = n)
  | _, _ => false

/-- The check decides the type of the scalar. -/
theorem of_wordTyped {c : Scalar} {type : Expr} (ok : wordTyped c type = true) :
    c.MatchesType type := by
  unfold wordTyped at ok
  split at ok
  · rename_i eq
    rw [Scalar.MatchesType, eq, of_decide_eq_true ok]
  · contradiction

/-- The constructor bound by the last `let`, when that `let` allocated one: its local, the number
of its object and `USize` fields and the size of its scalar region. -/
abbrev Fresh? := Option (FVarId × Nat × Nat)

/-- The constructor that the `let` of `d` allocates. -/
def allocated? (d : LetDecl .impure) : Fresh? :=
  match d.value with
  | .ctor info args =>
    if info.isScalar then none else some (d.fvarId, args.toList.length + info.usize, info.ssize)
  | _ => none

/-- The recorded constructor is a counted object that the state `old` does not have. -/
def Owned (old s : State) (own : Fresh?) : Prop :=
  ∀ x i n, own = some (x, i, n) → ∃ a o vs us bs, s.read x = some (.heap a) ∧
    s.heap a = some o ∧ old.heap a = none ∧ o.header.references ≠ .uncounted ∧
    o.payload = .constructor vs us bs ∧ i = vs.length + us.length ∧ n = bs.length

/-- The state after the bytes `bytes` are written at `offset` of the scalar region at `a`. -/
def writeBytes (s : State) (a : Address) (offset : Nat) (bytes : List UInt8) : State :=
  { s with heap := fun b => if b = a then (s.heap a).map (·.withScalarBytes offset bytes)
      else s.heap b }

/-- Compute the result of a sequence of let bindings evaluated by `evaluateWith` and
persistent increments, and with `scalars` also of scalar literals and writes of scalar locals within
the scalar region of the constructor that the last `let` allocated: the last state and the value that
the body returns, a tagged word or a pointer. A body that returns an unboxed scalar gives `none`. -/
def valueWith? (scalars : Bool) (call : Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) :
    Code .impure → (w : Words := []) → (own : Fresh? := none) → Option (State × Value)
  | .let d k, w, _ =>
    if (w.find d.fvarId).isSome then none else
    match if scalars then word? d.value else none with
    | some c =>
      valueWith? scalars call P stored names value (s.write d.fvarId (.scalar c)) k ((d.fvarId, c) :: w)
    | none =>
      match evaluateWith call P stored names value w s d.value with
      | some (t, v) => valueWith? scalars call P stored names value (t.write d.fvarId v) k w (allocated? d)
      | none => none
  | .inc x _ _ true k, w, own =>
    if (s.read x).isSome then valueWith? scalars call P stored names value s k w own else none
  | .sset x i offset y type k, w, own =>
    match own, w.find y with
    | some (z, j, n), some c =>
      match s.read x, c.storedBytes? .little with
      | some (.heap a), some bytes =>
        if (sameLocal z x && decide (i = j) && wordTyped c type && decide (offset + bytes.length ≤ n)) = true then
          valueWith? scalars call P stored names value (writeBytes s a offset bytes) k w own
        else none
      | _, _ => none
    | _, _ => none
  | .return x, _, _ =>
    match s.read x with
    | some (.scalar _) | none => none
    | some v => some (s, v)
  | _, _, _ => none

/-- The pointer of a result, for a body that returns an object: `none` for a tagged word. -/
def pointer? : State × Value → Option (State × Address)
  | (s, .heap a) => some (s, a)
  | _ => none

/-- Only a pointer has a pointer. -/
theorem of_pointer? {out : State × Value} {t : State} {a : Address} (eq : pointer? out = some (t, a)) :
    out = (t, .heap a) := by
  obtain ⟨s, v⟩ := out
  cases v <;> cases eq
  rfl

/-- `valueWith?` for a body that returns a pointer, as the object publisher requires it. -/
def runWith? (scalars : Bool) (call : Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) (code : Code .impure) (w : Words := [])
    (own : Fresh? := none) : Option (State × Address) :=
  (valueWith? scalars call P stored names value s code w own).bind pointer?

/-- Compute the result of a sequence of let bindings evaluated by `evaluate` and
persistent increments. Require a pointer result for the object publisher. -/
def run? (call : Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) (code : Code .impure) :
    Option (State × Address) :=
  runWith? false call P stored names value s code

/-- A write to the scalar region of the recorded constructor is a source step. It keeps the frame,
every object of `old` and the record. -/
theorem WordFrame.scalar (f : WordFrame base names value w s) {old : State}
    (kept : ∀ b o, old.heap b = some o → s.heap b = some o) {x : FVarId} {i n offset : Nat}
    {own : Fresh?} (owned : Owned old s own) (rec : own = some (x, i, n)) {c : Scalar}
    {bytes : List UInt8} {type : Expr} {a : Address} (read : s.read x = some (.heap a))
    (stores : c.storedBytes? .little = some bytes) (typed : c.MatchesType type)
    (fits : offset + bytes.length ≤ n) :
    ScalarSet .little (.heap a) i offset (.scalar c) type s (writeBytes s a offset bytes) ∧
      WordFrame base names value w (writeBytes s a offset bytes) ∧
      (∀ b o, old.heap b = some o → (writeBytes s a offset bytes).heap b = some o) ∧
      Owned old (writeBytes s a offset bytes) own := by
  obtain ⟨a', o, vs, us, bs, read', found, absent, counted, payload, index, size⟩ := owned x i n rec
  obtain rfl : a = a' := by rw [read] at read'; cases read'; rfl
  have same : writeBytes s a offset bytes = s.replaceObject a (o.withScalarBytes offset bytes) := by
    simp only [writeBytes, State.replaceObject, found, Option.map_some]
    congr
  have written : (o.withScalarBytes offset bytes).payload =
      .constructor vs us (replaceRange bs offset bytes) := by
    simp [HeapObject.withScalarBytes, payload]
  have header : (o.withScalarBytes offset bytes).header = o.header := by
    simp [HeapObject.withScalarBytes, payload]
  have self : (writeBytes s a offset bytes).heap a = some (o.withScalarBytes offset bytes) := by
    simp [writeBytes, found]
  have other : ∀ b, b ≠ a → (writeBytes s a offset bytes).heap b = s.heap b := fun b ne => by
    simp [writeBytes, ne]
  have live : ∀ {v}, PresentValue s v → PresentValue (writeBytes s a offset bytes) v := by
    intro v h
    refine PresentValue.mono ?_ h
    intro b present
    by_cases eq : b = a
    · rw [eq, self]; rfl
    · rw [other b eq]; exact present
  refine ⟨same ▸ .constructor found payload index typed stores (size ▸ fits),
    ⟨⟨f.frontier, ?_, ?_⟩, ?_, fun y v free h => live (f.locals y v free h), f.words⟩, ?_, ?_⟩
  · intro b p h
    by_cases eq : b = a
    · exact eq ▸ f.below a o found
    · exact f.below b p (by rwa [other b eq] at h)
  · intro b p h nz
    by_cases eq : b = a
    · subst eq
      rw [self] at h
      cases h
      obtain ⟨us', ws, cs, payload', lower, all⟩ := f.fields b o found counted
      rw [payload] at payload'
      cases payload'
      exact ⟨_, _, _, written, lower, fun v mem => live (all v mem)⟩
    · obtain ⟨us', ws, cs, payload', lower, all⟩ := f.fields b p (by rwa [other b eq] at h) nz
      exact ⟨_, _, _, payload', lower, fun v mem => live (all v mem)⟩
  · intro m mem
    refine ⟨?_, live (f.roots m mem).2⟩
    intro b eq
    obtain ⟨p, lookup, zero⟩ := (f.roots m mem).1 b eq
    have ne : b ≠ a := by
      rintro rfl
      exact counted (by rw [Option.some.inj (found.symm.trans lookup)]; exact zero)
    exact ⟨p, (other b ne).trans lookup, zero⟩
  · intro b p h
    have ne : b ≠ a := by rintro rfl; rw [absent] at h; contradiction
    exact (other b ne).trans (kept b p h)
  · intro y j m eq
    rw [rec] at eq
    cases eq
    refine ⟨a, _, vs, us, _, read, self, absent, by rw [header]; exact counted, written, index, ?_⟩
    rw [List.length_replaceRange _ _ _ (size ▸ fits)]
    exact size

/-- A `let` that allocates a constructor records it: no object of `old` lies at its address. -/
theorem Owned.allocated {old t : State} {d : LetDecl .impure} {v : Value} (f : WordFrame base names value w s)
    (kept : ∀ b o, old.heap b = some o → s.heap b = some o)
    (eq : evaluateWith call P stored names value w s d.value = some (t, v)) :
    Owned old (t.write d.fvarId v) (allocated? d) := by
  intro x i n rec
  unfold allocated? at rec
  split at rec
  · rename_i info args shape
    split at rec
    · contradiction
    · rename_i scalar
      cases rec
      rw [shape, evaluateWith] at eq
      split at eq
      · obtain ⟨vs, found, same⟩ := Option.map_eq_some_iff.mp eq
        have length := (Source.Readback.evalArgs?_sound found).length_eq
        rw [State.constructorAllocation, ite_eq_right scalar] at same
        cases same
        refine ⟨s.next, HeapObject.initialConstructor info vs, vs, List.replicate info.usize 0,
          List.replicate info.ssize 0, by simp [State.read_write], ?_, ?_, by simp [HeapObject.initialConstructor], rfl,
          by rw [← length, List.length_replicate]; rfl, List.length_replicate.symm⟩
        · simp [State.write, Heap.insert]
        · cases h : old.heap s.next with
          | none => rfl
          | some o => exact absurd (f.below _ _ (kept _ _ h)) (Nat.lt_irrefl _)
      · contradiction
  · contradiction

/-- Every successful evaluation is an execution of the original body from any state that still has
the objects of `old`, and the resulting state has them too. -/
theorem value_from {scalars : Bool} (sound : SoundWith scalars P stored names value call) {w : Words}
    (plain : scalars = false → w = []) {old s : State}
    (f : WordFrame base names value w s) (kept : ∀ b o, old.heap b = some o → s.heap b = some o)
    {own : Fresh?} (owned : Owned old s own) (table : ∀ n ∈ names, stored n = some (value n))
    {code : Code .impure} {t : State} {v : Value}
    (eq : valueWith? scalars call P stored names value s code w own = some (t, v)) :
    Exec (machine P stored) .empty s code (.returned v t) ∧
      Graph base t ∧ PresentValue t v ∧
      (∀ b o, old.heap b = some o → t.heap b = some o) := by
  cases code with
  | «let» d k =>
    rw [valueWith?] at eq
    split at eq
    · contradiction
    rename_i bound
    have free : w.find d.fvarId = none := by simpa using bound
    split at eq
    · rename_i c found
      obtain ⟨on, literal⟩ : scalars = true ∧ word? d.value = some c := by
        cases scalars
        · simp at found
        · exact ⟨rfl, by simpa using found⟩
      obtain ⟨more, rest⟩ := value_from sound (fun off => by rw [on] at off; contradiction) (f.word d.fvarId c) (old := old) kept
        (own := none) (fun _ _ _ h => nomatch h) table eq
      exact ⟨(Exec.let_iff _ _ _ _ _ _).mpr ⟨s, _, word_sound literal s d.type, more⟩, rest⟩
    · split at eq
      · rename_i u bound step
        obtain ⟨letRun, safe, live, preserves⟩ := evaluateWith_sound sound plain f table step d.type
        obtain ⟨more, rest⟩ := value_from sound plain (safe.write d.fvarId live free) (old := old)
          (fun b o h => preserves b o (kept b o h)) (Owned.allocated f kept step) table eq
        exact ⟨(Exec.let_iff _ _ _ _ _ _).mpr ⟨u, bound, letRun, more⟩, rest⟩
      · contradiction
  | inc x n check persistent k =>
    cases persistent <;> simp only [valueWith?, reduceCtorEq] at eq
    split at eq
    · rename_i found
      obtain ⟨held, read⟩ := Option.isSome_iff_exists.mp found
      obtain ⟨more, result⟩ := value_from sound plain f kept owned table eq
      exact ⟨.increment read (Increment.persistent held _ _ _) more, result⟩
    · contradiction
  | sset x i offset y type k =>
    unfold valueWith? at eq
    split at eq <;> try contradiction
    rename_i z j n c scalar
    split at eq <;> try contradiction
    rename_i address bytes read stores
    split at eq <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨local_, rfl⟩, typed⟩, fits⟩ := ok
    obtain rfl := of_sameLocal local_
    obtain ⟨step, safe, still, record⟩ := f.scalar kept owned rfl read stores (of_wordTyped typed) fits
    obtain ⟨more, rest⟩ := value_from sound plain safe still record table eq
    exact ⟨.scalarSet read (f.words y c scalar) step more, rest⟩
  | «return» x =>
    rw [valueWith?] at eq
    split at eq
    · contradiction
    · contradiction
    · rename_i unboxed read
      cases eq
      have object : w.find x = none := by
        cases h : w.find x with
        | none => rfl
        | some c =>
            have := f.words x c h
            rw [read] at this
            exact (unboxed c (Option.some.inj this)).elim
      exact ⟨.return read, f.toGraph, f.locals _ _ object read, kept⟩
  | _ => simp [valueWith?] at eq
termination_by structural code

/-- Every successful evaluation is an execution of the original body. The
resulting graph still has all its counted objects and live edges accounted for. -/
theorem valueWith_sound {scalars : Bool} (sound : SoundWith scalars P stored names value call)
    {s : State} (f : Frame base names value s)
    (table : ∀ n ∈ names, stored n = some (value n))
    {code : Code .impure} {t : State} {v : Value}
    (eq : valueWith? scalars call P stored names value s code = some (t, v)) :
    Exec (machine P stored) .empty s code (.returned v t) ∧
      Graph base t ∧ PresentValue t v ∧
      (∀ b o, s.heap b = some o → t.heap b = some o) :=
  value_from sound (fun _ => rfl) f (fun _ _ h => h) (own := none) (fun _ _ _ h => nomatch h) table eq

/-- `valueWith_sound` for a body that returns a pointer. -/
theorem runWith_sound {scalars : Bool} (sound : SoundWith scalars P stored names value call)
    {s : State} (f : Frame base names value s)
    (table : ∀ n ∈ names, stored n = some (value n))
    {code : Code .impure} {t : State} {a : Address}
    (eq : runWith? scalars call P stored names value s code = some (t, a)) :
    Exec (machine P stored) .empty s code (.returned (.heap a) t) ∧
      Graph base t ∧ PresentValue t (.heap a) ∧
      (∀ b o, s.heap b = some o → t.heap b = some o) := by
  obtain ⟨out, ran, pointer⟩ := Option.bind_eq_some_iff.mp eq
  obtain rfl := of_pointer? pointer
  exact valueWith_sound sound f table ran

/-- `runWith_sound` with no scalar local: the handler answers for `Frame` only. -/
theorem run_sound (sound : Sound P stored names value call) {s : State} (f : Frame base names value s)
    (table : ∀ n ∈ names, stored n = some (value n))
    {code : Code .impure} {t : State} {a : Address}
    (eq : run? call P stored names value s code = some (t, a)) :
    Exec (machine P stored) .empty s code (.returned (.heap a) t) ∧
      Graph base t ∧ PresentValue t (.heap a) ∧
      (∀ b o, s.heap b = some o → t.heap b = some o) :=
  runWith_sound sound.plain f table eq

/-- The caller provides only persistent inputs. The check supplies the
execution and the complete finite marking walk of the value that the body returns, including repeated
references. -/
theorem buildValueWith {scalars : Bool} (sound : SoundWith scalars P stored names value call)
    (table : ∀ n ∈ names, stored n = some (value n))
    (roots : ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n))
    (g : Graph base s) {code : Code .impure} {t : State} {v : Value}
    (eq : valueWith? scalars call P stored names value (Source.Model.enter s) code = some (t, v)) :
    ∃ final, Exec (machine P stored) .empty (Source.Model.enter s) code (.returned v t) ∧
      Graph base (Source.Model.leave s t) ∧
      PresentValue t v ∧
      MarkPersistent v (Source.Model.leave s t) final ∧
      (∀ b o, s.heap b = some o → (Source.Model.leave s t).heap b = some o) := by
  have start : Frame base names value (Source.Model.enter s) :=
    .mk (g.leave (Source.Model.enter s)) (fun n mem =>
      ⟨(roots n mem).1, PresentValue.mono (fun _ h => h) (roots n mem).2⟩) fun _ _ h => nomatch h
  obtain ⟨exec, graph, live, kept⟩ := valueWith_sound sound start table eq
  have left := graph.leave s
  obtain ⟨final, mark⟩ := left.closed.exists_mark left.below
    (PresentValue.mono (state := t) (fun _ h => h) live)
  exact ⟨final, exec, left, live, mark, kept⟩

/-- `buildValueWith` for a body that returns a pointer. -/
theorem buildWith {scalars : Bool} (sound : SoundWith scalars P stored names value call)
    (table : ∀ n ∈ names, stored n = some (value n))
    (roots : ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n))
    (g : Graph base s) {code : Code .impure}
    (ok : (runWith? scalars call P stored names value (Source.Model.enter s) code).isSome = true) :
    ∃ t a final, Exec (machine P stored) .empty (Source.Model.enter s) code
        (.returned (.heap a) t) ∧
      Graph base (Source.Model.leave s t) ∧
      MarkPersistent (.heap a) (Source.Model.leave s t) final ∧
      runWith? scalars call P stored names value (Source.Model.enter s) code = some (t, a) ∧
      (∀ b o, s.heap b = some o → (Source.Model.leave s t).heap b = some o) := by
  obtain ⟨⟨t, a⟩, eq⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨out, ran, pointer⟩ := Option.bind_eq_some_iff.mp eq
  obtain rfl := of_pointer? pointer
  obtain ⟨final, exec, left, -, mark, kept⟩ := buildValueWith sound table roots g ran
  exact ⟨t, a, final, exec, left, mark, eq, kept⟩

/-- `buildWith` with no scalar local: the handler answers for `Frame` only. -/
theorem build (sound : Sound P stored names value call) (table : ∀ n ∈ names, stored n = some (value n))
    (roots : ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n))
    (g : Graph base s) {code : Code .impure}
    (ok : (run? call P stored names value (Source.Model.enter s) code).isSome = true) :
    ∃ t a final, Exec (machine P stored) .empty (Source.Model.enter s) code
        (.returned (.heap a) t) ∧
      Graph base (Source.Model.leave s t) ∧
      MarkPersistent (.heap a) (Source.Model.leave s t) final ∧
      run? call P stored names value (Source.Model.enter s) code = some (t, a) ∧
      (∀ b o, s.heap b = some o → (Source.Model.leave s t).heap b = some o) :=
  buildWith sound.plain table roots g ok

/-- Marking clears counts without losing any of the edges that a later
publication might need. Unreachable allocations may stay counted. -/
theorem Graph.mark {base : Nat} {s t : State} {xs ys : List Value}
    (g : Graph base s) (run : MarkPersistentRun xs s ys t) :
    Graph base t := by
  induction run with
  | refl => exact g
  | tail step _ ih =>
    apply ih
    cases step with
    | tagged | persistent => exact g
    | @mark a _ _ _ obj lookup counted children =>
      obtain ⟨_, live, old⟩ := markClosed_clear (a := a) (o := obj) g.closed
      refine ⟨g.frontier, ?_, ?_⟩
      · intro b p h
        by_cases eq : b = a
        · subst b; exact g.below _ _ lookup
        · exact g.below b p (by simpa [State.replaceObject, Heap.insert, eq] using h)
      · intro b p h nz
        obtain ⟨vs, us, bs, payload, lower, kids⟩ := g.fields b p (old b p h nz).2 nz
        exact ⟨vs, us, bs, payload, lower, fun v mem => live v (kids v mem)⟩
end CertiLean.EndToEnd.Closing.Pack
