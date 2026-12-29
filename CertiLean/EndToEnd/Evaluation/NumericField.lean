/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.CallArguments
public import CertiLean.Contract.Header
public import CertiLean.Simulation.Concrete.Data.Proj
public import CertiLean.Simulation.Contract.Increment

/-!
# Reading and retaining a numerical constructor field

A checked field position identifies the word read by the getter. A field can
be a tagged number or a live MPZ block. The count increment changes neither
the represented number nor the caller's local copy of the word.
-/

@[expose] public section

namespace CertiLean.EmitC.NumericField

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline Tactic.Header.Inline.Numbers
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

local notation "ids" => Program.GeneratedMainInlineHeader.identifiers
local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The projections here have concrete numeric encodings. A source view
may add structure and proof fields around the underlying number. -/
inductive Kind
  | natural | integer

/-- The Lean type of the projected number. -/
def Kind.type : Kind → Type
  | .natural => Nat
  | .integer => Int

/-- The tagged or MPZ interpretation of the field. -/
def Kind.codec : (k : Kind) → Codec k.type
  | .natural => nat
  | .integer => int

variable {k : Kind} {a : k.type} {v : Value} {b : Block} {m t : Memory.State}

/-- Either kind of number is an odd tagged word or a pointer at offset zero. -/
theorem shapeWith {g : MpzGhost} (h : Reads k.codec g m v a) :
    (∃ w, v = .long w ∧ w % 2 = 1) ∨ ∃ b, v = .pointer b .zero := by
  cases k with
  | natural =>
    rcases Contract.NatComparison.natOf_shape h.value with ⟨w, rfl, odd, -⟩ | heap
    · exact .inl ⟨w, rfl, odd⟩
    · exact .inr heap
  | integer => exact Contract.NatComparison.read_shape (c := .intEq) h.value

/-- The shape lemma for the extent reader. -/
theorem shape (h : Reads k.codec MpzGhost.ofExtent m v a) :
    (∃ w, v = .long w ∧ w % 2 = 1) ∨ ∃ b, v = .pointer b .zero :=
  shapeWith h

/-- The getter and the caller both use the object pointer type. -/
theorem canonicalWith {g : MpzGhost} (h : Reads k.codec g m v a) :
    Scalar.CanonicalFor object v := by
  rcases shapeWith h with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> trivial

/-- The canonical object word for an extent reading. -/
theorem canonical (h : Reads k.codec MpzGhost.ofExtent m v a) :
    Scalar.CanonicalFor object v :=
  canonicalWith h

/-- A real word at the selected offset of a live constructor. No other
field or header bit is read by this code. -/
structure Holds (k : Kind) (m : Memory.State) (b : Block) (index : Fin 256)
    (v : Value) (a : k.type) : Prop where
  live : m.validBlock b
  load : m.load .int64 b (Int.ofNat (8 + 8 * index.val)) = some v
  number : Reads k.codec MpzGhost.ofExtent m v a

/-- Preserving an earlier heap keeps both a selected constructor word and
the number that it represents. -/
theorem Holds.preserved {k : NumericField.Kind} {m t : Memory.State} {b : Block}
    {i : Fin 256} {v : Value} {a : k.type} (h : NumericField.Holds k m b i v a)
    (ext : m.PreservesExistingBlocks t) : NumericField.Holds k t b i v a :=
  ⟨ext.validBlock h.live, ((ext.agrees b h.live).load _ _).symm.trans h.load,
    h.number.preserved Numbers.extent.framed ext⟩

/-- Place a canonical word in a fresh constructor, keeping all existing
blocks. The initial memory may already hold initialized globals. -/
theorem placeWord (m : Memory.State) (index : Fin 256) (v : Value)
    (shape : Scalar.CanonicalFor object v) :
    ∃ t block, m.PreservesExistingBlocks t ∧ t.validBlock block ∧
      t.load .int64 block (Int.ofNat (8 + 8 * index.val)) = some v := by
  let offset := Int.ofNat (8 + 8 * index.val)
  let pair := m.allocate 0 (offset + 8)
  have writable : pair.1.validAccess .int64 pair.2 offset .writable = true := by
    apply Memory.State.allocate_validAccess
    · exact Int.natCast_nonneg _
    · exact Int.le_refl _
    · change decide (offset % 8 = 0) = true
      exact decide_eq_true (by unfold offset; rw [Int.ofNat_eq_natCast]; omega)
  obtain ⟨t, put⟩ := pair.1.store_exists_of_validAccess _ _ _ v writable
  have kept := ((Memory.State.PreservesExistingBlocks.refl m).allocate 0 (offset + 8)).store
    (by simp [pair, Memory.State.validBlock]) put
  refine ⟨t, pair.2, kept, ?_, ?_⟩
  · simp only [Memory.State.store, writable, ite_true, Option.some.injEq] at put
    subst t
    exact Memory.State.allocate_validBlock_new _ _ _
  · rw [Memory.State.load_store_same put]
    exact congrArg some (Memory.decode_encode_of_canonical rfl shape)

/-- Supply any source number as a live field, allocating the number before
the constructor. The two blocks are separate in this existence proof. -/
theorem place (k : Kind) (index : Fin 256) (a : k.type) :
    ∃ m b v, Holds k m b index v a := by
  obtain ⟨m, v, _, live, value⟩ := k.codec.build (extent.ready Memory.empty) a
  have reads : Reads k.codec MpzGhost.ofExtent m v a := ⟨value, live⟩
  obtain ⟨t, block, kept, live, load⟩ := placeWord m index v (canonical reads)
  exact ⟨t, block, v, live, load, reads.preserved extent.framed kept⟩

/-- The two getter helpers preserve the caller's fresh locals. -/
theorem getWord {p : CheckedProgram} {rt : Interface} {index : Fin 256}
    (cert : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate p)
    (layout : p.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (live : m.validBlock b)
    (load : m.load .int64 b (Int.ofNat (8 + 8 * index.val)) = some v)
    (shape : Scalar.CanonicalFor object v) (enter : m.PreservesExistingBlocks t) :
    ∃ exit, t.PreservesExistingBlocks exit ∧
      DirectCall.Resume p rt (.internal (Clight1Header.objectGetFunction ids))
        [.pointer b .zero, .int (UInt32.ofNat index.val)] t exit v := by
  have read : Memory.dereference object t b (Layout.constructorObjectFieldOffset index.val)
      .full v := by
    change t.loadPointer .int64 b (Layout.constructorObjectFieldOffset index.val) = some v
    rw [Memory.State.loadPointer_eq, constructorObjectFieldOffset_intOfNat _ index.isLt]
    exact ((enter.agrees b live).load _ _).symm.trans load
  obtain ⟨_, _, _, exit, ⟨execution⟩, kept⟩ :=
    Laws.GeneratedMain.Clight1Execution.Represented.Projection.objectGetField p rt cert layout
      (Nat.lt_trans index.isLt (by decide)) (enter.validBlock live) read shape
  refine ⟨exit, kept, ?_⟩
  intro fn tmp locals temps cont
  let callee := execution.callee
    (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "o" 0)
    (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "i" 0)
    tmp locals temps
  exact ⟨_, callee.execute fn cont⟩

/-- Each numerical encoding supplies a canonical object word. -/
theorem get {p : CheckedProgram} {rt : Interface} {index : Fin 256}
    (cert : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate p)
    (layout : p.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (holds : Holds k m b index v a) (enter : m.PreservesExistingBlocks t) :
    ∃ exit, t.PreservesExistingBlocks exit ∧
      DirectCall.Resume p rt (.internal (Clight1Header.objectGetFunction ids))
        [.pointer b .zero, .int (UInt32.ofNat index.val)] t exit v := by
  exact getWord cert layout holds.live holds.load (canonical holds.number) enter

/-- A writable live count can be incremented. A persistent object with
count zero is unchanged and therefore requires no store. -/
private theorem incrementExists (ready : Contract.CountReady m (.pointer b .zero)) :
    ∃ t, RefCountRuntimeLayer.IncrementMemory m b 1 t := by
  obtain ⟨_, rc, same, count, writable⟩ := ready
  cases same
  by_cases h : rc = 0
  · subst rc
    exact ⟨m, _, count, .inr ⟨CertiLean.Runtime.RcModel.incRefN_zero 1, rfl⟩⟩
  exact RefCountRuntimeLayer.exists_incrementMemory count (writable h)

/-- A checked retain preserves the payload, including when the field is
an MPZ pointer and its count is updated. -/
theorem increment {rt : Interface} (layer : RefCountRuntimeLayer.Includes rt)
    (h : Reads k.codec MpzGhost.ofExtent m v a) (enter : m.PreservesExistingBlocks t) :
    ∃ exit tr, t.PreservesBlocksOutside m.validBlock exit ∧
      rt.externalCall (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
        [v] t tr .undefined exit ∧
      ∀ final, (∀ b, m.validBlock b → exit.AgreesAt final b) →
        k.codec.read MpzGhost.ofExtent final v = some a := by
  rcases shape h with ⟨w, rfl, odd⟩ | ⟨b, rfl⟩
  · refine ⟨t, _, .refl _ _, layer.call (.taggedInc odd), ?_⟩
    exact fun _ _ => (k.codec.localRead (by rintro _ _ ⟨⟩)).trans h.value
  have valid := (h.live b .zero rfl).2.1
  have arg := h.preserved extent.framed enter
  obtain ⟨exit, inc⟩ := incrementExists (arg.live b .zero rfl).2.2
  have kept := ((Memory.State.PreservesExistingBlocks.refl t).outside m.validBlock).incrementMemory
    (.inr valid) inc
  refine ⟨exit, _, kept, layer.call (.heapInc (.inl rfl) inc), ?_⟩
  intro final agree
  refine (k.codec.localRead ?_).trans arg.value
  rintro _ _ eq
  cases eq
  exact (extent.framed.agrees (agree b valid)).trans (extent.framed.incrementMemory inc b)

/-- A getter followed by a checked increment takes one object argument.
The rest of the parameters are by value and may include erased indices. -/
structure Layout where
  before : List (Clight.Ident × Clight.CType)
  argument : Clight.Ident
  after : List (Clight.Ident × Clight.CType)
  start : Clight.Ident
  dst : Clight.Ident
  tmp : Clight.Ident
  field : Fin 256

/-- The local receives the field selected by the C literal. -/
def Layout.read (l : Layout) : Clight.Statement :=
  .call (some l.tmp)
    (.variable (ids).projection.objectGet
      (.function [object, ScalarClight.uint32Type] object Clight.defaultCallingConvention))
    [.variable l.argument object,
      .constInt (UInt32.ofNat l.field.val) (ToClight.intType .signed)]

/-- The local, now holding the field, is passed to the checked increment. -/
def Layout.retain (l : Layout) : Clight.Statement :=
  .call none (.variable (cName "lean_inc")
    (.function [object] .void Clight.defaultCallingConvention)) [.variable l.dst object]

/-- The complete caller, including both calls, assignment and return. -/
def Layout.function (l : Layout) : Clight.Function where
  returnType := object
  callingConvention := Clight.defaultCallingConvention
  parameters := l.before ++ (l.argument, object) :: l.after
  variables := [(l.dst, object)]
  temporaries := [(l.tmp, object)]
  body :=
    let dest := Clight.Expr.variable l.dst object
    .label l.start <| .sequence
      (.sequence (.sequence .skip l.read) (.assign dest (.tempVariable l.tmp object)))
      (.sequence (.sequence .skip l.retain) (.sequence .skip (.return (some dest))))

/-- Neither callee can be shadowed by the caller's local names. -/
def Layout.Matches (l : Layout) (fn : Clight.Function) : Prop :=
  fn = l.function ∧ ((fn.parameters ++ fn.variables).map Prod.fst).Nodup ∧
    (ids).projection.objectGet ∉ (fn.parameters ++ fn.variables).map Prod.fst ∧
    cName "lean_inc" ∉ (fn.parameters ++ fn.variables).map Prod.fst ∧
    (fn.parameters.map Prod.snd).all byValue = true

/-- Extract a proposed layout for the parameter and field identified in
the declaration. The whole function must match this proposal. -/
def inspect (fn : Clight.Function) (arg index : Nat) : Option Layout := do
  let some base := Keep.inspect fn arg true | none
  let [(dst, _)] := fn.variables | none
  let [(tmp, _)] := fn.temporaries | none
  if h : index < 256 then
    return ⟨base.before, base.argument, base.after, base.start, dst, tmp, ⟨index, h⟩⟩
  none

/-- The getter returns the contents of the selected word. The checked
increment has that word as its argument. Its count update preserves
the numerical result and the fresh local from which it is returned. -/
theorem executes {p : CheckedProgram} {rt : Interface} {l : Layout} {fn : Clight.Function}
    (matchBody : l.Matches fn)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (cert : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate p)
    (layout : p.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (included : inc ∈ p.input.definitions) (layer : RefCountRuntimeLayer.Includes rt)
    (holds : Holds k m b l.field v a) (front back : List Value)
    (left : l.before.length = front.length) (right : l.after.length = back.length) :
    ∃ final tr, k.codec.read MpzGhost.ofExtent final v = some a ∧
      Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) (front ++ .pointer b .zero :: back) .stop m) tr
        (.returning v .stop final) := by
  obtain ⟨rfl, distinct, getterAbsent, incAbsent, byval⟩ := matchBody
  let fn := l.function
  let args := front ++ Value.pointer b .zero :: back
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty p rt fn args m distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp byval param.2 (List.mem_map_of_mem member)))
    (by simp [fn, Layout.function, args, left, right])
  obtain ⟨_, arg, loaded⟩ := entry.parameterDereference (Laws.assignmentSeparation p rt)
    (Memory.functionEntry_localBlocksInjective p rt entry)
    (Keep.middle (model := clightModel p rt) left l.argument (.pointer b .zero) l.after back)
    ((Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) (fun _ => rfl))
  have passed : EvalExprList (clightModel p rt) locals temps body
      [.variable l.argument object,
        .constInt (UInt32.ofNat l.field.val) (ToClight.intType .signed)]
      [object, ScalarClight.uint32Type] [.pointer b .zero, .int (UInt32.ofNat l.field.val)] := by
    refine .cons (.lvalue (.local arg) loaded) rfl (.cons .constInt ?_ .nil)
    simp [clightModel, Scalar.cast, classifyCast, Clight.Expr.typeOf,
      ScalarClight.uint32Type, ToClight.intType]
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨exit, kept, resume⟩ := get (rt := rt) cert layout holds frame.preserved
  have fresh : ∀ {x d ty}, locals.lookup x = some (d, ty) → ¬ m.validBlock d :=
    fun found old => Laws.functionEntryPreexistingBlockDistinctFromLocals p rt entry old found rfl
  have allocated := frame.allocated.ofPreservesBlocksOutside (kept.outside m.validBlock)
    (fun found => fresh found)
  obtain ⟨d, dst⟩ := entry.localLookup (show (l.dst, object) ∈ fn.parameters ++ fn.variables from
    List.mem_append_right _ List.mem_cons_self)
  obtain ⟨stored, assign⟩ :=
    allocated.toStoresAvailable.scalar (value := v) (.pointer _ _) dst
  have cast : CastedValue (clightModel p rt) object v := (canonical holds.number).cast_eq
  have load := (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assign
  have preserve : m.PreservesExistingBlocks stored :=
    (frame.preserved.trans kept).assignLocation (fresh dst) assign
  obtain ⟨counted, _, others, step, read⟩ := increment layer holds.number preserve
  have saved := allocated.assign (runtime := rt) assign
  have same := others.agrees d (saved.blockValid dst) (fresh dst)
  have later := saved.ofPreservesBlocksOutside others (fun found => fresh found)
  obtain ⟨final, free⟩ := later.freeLocalsExists
    (Memory.functionEntry_localBlocksInjective p rt entry)
  have value : (clightModel p rt).dereference object counted d
      (clightModel p rt).zeroOffset (clightModel p rt).fullBitfield v :=
    (same.load .int64 0).symm.trans load
  have incTarget : ExternalTarget p fn (cName "lean_inc")
      (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
      [object] .void Clight.defaultCallingConvention :=
    ⟨names, included, incAbsent⟩
  have getter := (Laws.globalEnvironment p rt body).resolveFunctionMember names
    cert.objectGetMember locals (entry.localAbsent getterAbsent)
  let dest := Clight.Expr.variable l.dst object
  let cont : Continuation (clightModel p rt) :=
    .sequence (.assign dest (.tempVariable l.tmp object))
      (.sequence (.sequence (.sequence .skip l.retain)
        (.sequence .skip (.return (some dest)))) .stop)
  obtain ⟨_, steps⟩ := resume fn l.tmp locals temps cont
  refine ⟨final, _, read final ?_, .cons (.internalFunction entry) <|
    .cons .label <| .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (argumentTypes := [object, ScalarClight.uint32Type]) (resultType := object)
      (convention := Clight.defaultCallingConvention) rfl (getter.evaluation temps)
      passed getter.findFunction rfl) <| steps.trans <| .cons .skipSequence <|
      .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) assign) <|
      .cons .skipSequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
      (incTarget.callSteps (entry.localAbsent incAbsent)
        (.cons (.lvalue (.local dst) load) (cast _) .nil) step).trans <|
      .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
      .single (.returnSome (.lvalue (.local dst) value) (cast _) free)⟩
  intro block valid
  refine Memory.State.freeList_agreesAt_of_blocks_ne ?_ free
  intro range member
  exact fun eq => Memory.functionEntry_blocksOfLocalsFresh p rt entry range member (eq ▸ valid)

/-- Only the selected field must carry the source number. The parameter
list includes every surrounding word, including any aliases. -/
def inputs (p : CheckedProgram) (rt : Interface) (l : Layout) (k : Kind) (a : k.type) :
    Inputs Unit (ClightCall p rt) where
  Rep _ c := ∃ front b back v, c.arguments = front ++ .pointer b .zero :: back ∧
    l.before.length = front.length ∧ l.after.length = back.length ∧
    Holds k c.memory b l.field v a
  covers _ := by
    obtain ⟨m, b, v, holds⟩ := place k l.field a
    let front := List.replicate l.before.length (Value.long 1)
    let back := List.replicate l.after.length (Value.long 1)
    exact ⟨⟨front ++ .pointer b .zero :: back, m, .stop⟩, front, b, back, v, rfl,
      (List.length_replicate ..).symm, (List.length_replicate ..).symm, holds⟩

/-- The constructor getter calls the field pointer helper and its cast. -/
def helpers : List Clight.Ident :=
  [(ids).projection.objectGet, (ids).projection.objectPointerData, (ids).projection.toCtor]

/-- The result in the final heap determines the entire Lean value. -/
def Computes {B : Type} (i : Closing.Input) (l : Layout) (k : Kind) (a : k.type)
    (view : B → k.type) (inj : Function.Injective view) (result : B) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((inputs i.program rt l k a).atCalls (fun _ _ h => h))
    ((DirectCall.projected (output k.codec MpzGhost.ofExtent) view inj).outputs i.program rt)
    (fun _ => result)

/-- The selected field comes from the original parameter. Its equality
with the source result is checked in the declaration's own telescope. -/
theorem total (i : Closing.Input) (l : Layout) (k : Kind)
    (matchBody : l.Matches i.function) (inline : i.inlineClosure = true)
    (entry : EntryCheck.memberCheck i = true)
    (included : lookupKey inc.1.toNat i.program.input.definitions = some inc.2)
    (closed : callsClosedCheckKey i.program (i.identifier :: helpers) = true)
    (a : k.type) {B : Type} (view : B → k.type) (inj : Function.Injective view)
    (result : B) (eqn : view result = a) : Computes i l k a view inj result := by
  have cert : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate i.program := by
    rw [i.program_eq_headerProgram inline]
    exact .ofProgram i.programCertificate [] (i.inlineHeader_build_eq inline)
  have layout : i.program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites := by
    rw [i.program_eq_headerProgram inline]
    rfl
  let rt := chosenBase i.program MpzGhost.ofExtent
  have layer : RefCountRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).refCount
  refine DirectCall.total entry closed (inputs i.program rt l k a) (fun _ _ h => h)
    (DirectCall.projected (output k.codec MpzGhost.ofExtent) view inj) result ?_
  rintro c ⟨front, b, back, v, args, left, right, holds⟩
  obtain ⟨final, tr, read, run⟩ := executes matchBody i.programCertificate.definitionNamesNodup
    cert layout (mem_of_lookup (lookup_of_lookupKey included)) layer holds front back left right
  rw [← args] at run
  refine ⟨v, final, tr, ?_, run⟩
  change k.codec.read MpzGhost.ofExtent final v = some (view result)
  rw [eqn]
  exact read

end CertiLean.EmitC.NumericField
