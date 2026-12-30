/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Cached.Reader
public import CertiLean.EndToEnd.Evaluation.GroundLoad
public import CertiLean.EndToEnd.Evaluation.CallArguments

/-!
# Preparing call arguments in a live frame

Global loads, reads of initialized cells and fresh function closures prepare
the operands of a call. Each destination receives the word of the correct
global or a fresh closure with the right code pointer and arity. All the
earlier operands remain readable and all old heap blocks are preserved.
-/

@[expose] public section

namespace CertiLean.EmitC.DirectCall

open CompCert.V318 Concrete Concrete.Global Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open EndToEnd Source.Claim RuntimeRefinement

open GeneratedMain Callback ClosureRuntimeLayer
local notation "ctx" => LP64ClightContext.context
local notation "ids" => Cached.objectIds

/-- The kind of value prepared in a fresh local. An allocated function has
no captured values. Its arity counts all arguments, including erased ones. -/
inductive Origin where
  | global (cast : Bool)
  | once (tmp cell init : Clight.Ident) (code : Clight.Fundef)
  | closure (name : Lean.Name) (tmp : Clight.Ident) (code : Clight.Fundef) (arity : Nat)

/-- One source symbol and the local receiving its value. -/
structure Load where
  dst : Clight.Ident
  symbol : Clight.Ident
  origin : Origin

/-- Calls use a return temporary. A pure load needs none. -/
def Load.temp? (l : Load) : Option (Clight.Ident × Clight.CType) :=
  match l.origin with
  | .global _ => none
  | .once tmp .. | .closure _ tmp _ _ => some (tmp, object)

/-- The caller parameters, operands and label do not occur in the
allocation statement. -/
def Load.layout (dst symbol tmp : Clight.Ident) : Layout :=
  ⟨[], [], symbol, symbol, dst, tmp⟩

/-- Exactly one assignment, possibly preceded by a call. -/
def Load.statement (l : Load) : Clight.Statement :=
  match l.origin with
  | .global cast =>
    .sequence .skip (.assign (.variable l.dst object) (GroundLoad.source l.symbol object cast))
  | .once tmp cell init _ =>
    .sequence (.sequence .skip (typedOnceReadCall ids object l.symbol cell init tmp))
      (.assign (.variable l.dst object) (.tempVariable tmp object))
  | .closure _ tmp df arity =>
    Partial.allocation (layout l.dst l.symbol tmp) df arity 0

/-- The once reader must resolve to the checked inline body. The code
of a closure must be present and must have the arity of the
resolved symbol. Its allocator must be callable by its real LP64 name. -/
def Load.Verified (i : Closing.Input) (l : Load) : Prop :=
  match l.origin with
  | .global _ => True
  | .once _ cell init df =>
    lookupKey Cached.objectIds.once.toNat i.program.input.definitions = some (.function
      (.internal (OnceHeaderClight.clight1TypedFunction ids object))) ∧
    lookupKey init.toNat i.program.input.definitions = some (.function df) ∧
    Cached.objectIds.once ∉ (i.function.parameters ++ i.function.variables).map Prod.fst ∧
    cell ∉ (i.function.parameters ++ i.function.variables).map Prod.fst ∧
    init ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  | .closure name _ df arity =>
    (i.resolved.functions.lookup name).map
      (fun f => (LP64ClightContext.sourceIdentifier f.cName, f.signature.params.size)) =
        some (l.symbol, arity) ∧
    lookupKey l.symbol.toNat i.program.input.definitions = some (.function df) ∧
    0 < arity ∧ arity < 2 ^ 16 ∧
    lookupKey Partial.allocId.toNat i.program.input.definitions = some (.function
      (.external (allocationExternal ctx) PartialApplicationHeaderClight.allocationParameters
        object Clight.defaultCallingConvention)) ∧
    Partial.allocId ∉ (i.function.parameters ++ i.function.variables).map Prod.fst

/-- Only a closure needs the allocation semantics of the runtime. -/
def Load.Supports (i : Closing.Input) (rt : Interface) (l : Load) : Prop :=
  match l.origin with
  | .global _ | .once .. => True
  | .closure _ _ _ arity =>
    ∀ code, (ofProgram i.program.input).findSymbol l.symbol = some code →
      Partial.Allocates rt code arity 0

/-- The generated dispatcher supplies each required allocation. -/
theorem Load.supported (i : Closing.Input) (l : Load) :
    l.Supports i (dispatcher i.program) := by
  unfold Supports
  cases l.origin with
  | global | once => trivial
  | closure => exact fun _ _ => Partial.allocates (closureRuntimeIncludes_dispatcher i.program)

/-- Before execution the caller must supply each word accessed through a
global. A once cell must be filled. A fresh closure needs no input. -/
def Load.Ready (i : Closing.Input) (m : Memory.State) (l : Load) : Prop :=
  match l.origin with
  | .global _ => ∃ w, GroundLoad.Stored i l.symbol m w
  | .once _ cell _ _ =>
    (∃ w, GroundLoad.Stored i l.symbol m w) ∧
    ∃ b, (ofProgram i.program.input).findSymbol cell = some b ∧ m.validBlock b ∧
      m.load .int32 b 0 = some (.int 1)
  | .closure .. => True

/-- At the point of call, a closure is at a block above the caller frame
and carries exactly the declared code pointer and arity. -/
def Load.Holds (i : Closing.Input) (m initial t : Memory.State) (l : Load) (w : Value) : Prop :=
  match l.origin with
  | .global _ | .once .. => GroundLoad.Stored i l.symbol m w
  | .closure _ _ df arity => Partial.Captured i.program l.symbol df arity [] t w ∧
      ∀ b, w = .pointer b Offset.zero → ¬initial.validBlock b

/-- Addressable object locals, interpreted only at values of the object ABI. -/
def Available (p : CheckedProgram) (rt : Interface)
    (locals : LocalEnvironment (clightModel p rt)) (t : Memory.State)
    (params : List (Clight.Ident × Clight.CType)) (values : List Value) : Prop :=
  ∀ {x w}, ParameterValueMember (model := clightModel p rt) x object w params values →
    CastedValue (clightModel p rt) object w →
      ∃ b, locals.lookup x = some (b, object) ∧ t.load .int64 b 0 = some w

variable {i : Closing.Input} {p : CheckedProgram} {rt : Interface}
  {params : List (Clight.Ident × Clight.CType)} {values : List Value}

/-- A selected object occurs at the same position in both lists. -/
private theorem mem_zip {model : Model} {x : Clight.Ident} {w : model.Value}
    {values : List model.Value}
    (h : ParameterValueMember (model := model) x object w params values) :
    ((x, object), w) ∈ params.zip values := by
  induction h with
  | head => exact List.mem_cons_self
  | tail _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- All selected operands in the growing local environment are readable. -/
theorem Available.eval {locals t names vs}
    (ready : Available p rt locals t params values)
    (temps : TempEnvironment (clightModel p rt))
    (members : Passes p rt params values names vs)
    (casts : ∀ v ∈ vs, CastedValue (clightModel p rt) object v) :
    EvalExprList (clightModel p rt) locals temps t (arguments names) (signature names) vs := by
  induction members with
  | nil => exact .nil
  | cons member _ ih =>
    have cast := casts _ List.mem_cons_self
    obtain ⟨_, found, load⟩ := ready member cast
    exact .cons (.lvalue (.local found) load) (cast _)
      (ih (fun _ h => casts _ (List.mem_cons_of_mem _ h)))

variable {locals : LocalEnvironment (clightModel i.program rt)}
    {temps : TempEnvironment (clightModel i.program rt)}
    {xs : List Value} {m initial t : Memory.State}

/-- At entry, the Clight call bound the selected parameters. -/
theorem availableEntry
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals temps initial) :
    Available i.program rt locals initial i.function.parameters xs := by
  intro x w member cast
  exact entry.parameterDereference (Laws.assignmentSeparation i.program rt)
    (Memory.functionEntry_localBlocksInjective i.program rt entry) member
    ((Laws.byValueAssignment i.program rt).byValueReadback (.pointer _ _) cast)

/-- Earlier values survive subsequent writes to frame locals and
allocation of other closures. -/
theorem Load.Holds.later {l : Load} {w : Value} {u : Memory.State}
    (read : Holds i m initial t l w)
    (preserved : t.PreservesBlocksOutside initial.validBlock u) :
    Holds i m initial u l w := by
  unfold Holds at read ⊢
  cases e : l.origin <;> rw [e] at read
  · exact read
  · exact read
  · obtain ⟨⟨b, addr, eq, sym, code, obj⟩, fresh⟩ := read
    exact ⟨⟨b, addr, eq, sym, code,
      obj.ofAgreesAt (preserved.agrees b obj.valid (fresh b eq)) (preserved.validBlock obj.valid)⟩,
      fresh⟩

/-- A call preserving existing blocks cannot change a selected local. -/
theorem Available.preserved {u : Memory.State}
    (ready : Available i.program rt locals t params values)
    (frame : Memory.ActiveLocals i.program rt locals m t) (kept : t.PreservesExistingBlocks u) :
    Available i.program rt locals u params values := by
  intro x w mem cast
  obtain ⟨b, found, read⟩ := ready mem cast
  exact ⟨b, found, (kept.load (frame.allocated.blockValid found) .int64 0).symm.trans read⟩

/-- Storing a fresh local adds one available word without altering the
values of any earlier operands. -/
theorem Available.save {id : Clight.Ident} {w : Value} {u : Memory.State} {dst : Block}
    (ready : Available i.program rt locals t params values)
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals temps initial)
    (fresh : id ∉ params.map Prod.fst)
    (found : locals.lookup id = some (dst, object))
    (cast : CastedValue (clightModel i.program rt) object w)
    (assigned : (clightModel i.program rt).assign object t dst Offset.zero .full w u) :
    Available i.program rt locals u ((id, object) :: params) (w :: values) := by
  let p := i.program
  intro x v member cv
  have pair : ((x, object), v) ∈ ((id, object) :: params).zip (w :: values) := mem_zip member
  rcases List.mem_cons.mp pair with same | old
  · have hx := congrArg (fun a => a.1.1) same
    have hv := congrArg Prod.snd same
    change x = id at hx
    change v = w at hv
    subst x v
    exact ⟨dst, found, (Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast assigned⟩
  · obtain ⟨other, lookup, held⟩ := ready (parameterValueMember_of_mem_zip
      (model := clightModel i.program rt) (entry := ((x, object), v)) old) cv
    have mem : x ∈ params.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) (List.of_mem_zip old).1
    have apart : other ≠ dst := fun eq => fresh (by
      rwa [← Memory.functionEntry_localBlocksInjective p rt entry lookup found eq])
    exact ⟨other, lookup,
      ((Memory.assignLocation_agreesAt_of_ne apart assigned).load .int64 0).symm.trans held⟩

/-- Check the local destination and all possible shadows of each instruction. -/
def Load.Safe (i : Closing.Input) (params : List (Clight.Ident × Clight.CType)) :
    List Load → Prop
  | [] => True
  | l :: ls =>
    l.symbol ∉ (i.function.parameters ++ i.function.variables).map Prod.fst ∧
    l.dst ∉ params.map Prod.fst ∧ l.Verified i ∧ Safe i ((l.dst, object) :: params) ls

/-- One instruction terminates with an extended set of available
operands. Stores touch only the caller frame. Allocations use fresh blocks. -/
theorem Load.run {l : Load} (site : (l.dst, object) ∈ i.function.variables)
    (free : l.symbol ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (fresh : l.dst ∉ params.map Prod.fst)
    (ok : l.Verified i) (runtime : l.Supports i rt) (source : l.Ready i m)
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m t)
    (later : initial.PreservesBlocksOutside initial.validBlock t)
    (ready : Available i.program rt locals t params values)
    (before : TempEnvironment (clightModel i.program rt)) (tail : Clight.Statement) :
    ∃ w u after, Memory.ActiveLocals i.program rt locals m u ∧
      t.PreservesBlocksOutside initial.validBlock u ∧ Holds i m initial u l w ∧
      Available i.program rt locals u ((l.dst, object) :: params) (w :: values) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (.sequence l.statement tail) .stop locals before t) tr
        (.executing i.function tail .stop locals after u) := by
  obtain ⟨dst, found⟩ := entry.localLookup (List.mem_append_right _ site)
  have active := Memory.ActiveLocals.ofEntry entry
  have valid := active.allocated.blockValid found
  have absent := entry.localAbsent free
  cases l with
  | mk id symbol origin =>
  cases origin with
  | global cast =>
    obtain ⟨w, read⟩ := source
    have cv := Partial.Word.cast (i := i) read.1 rt
    obtain ⟨eval, type⟩ := GroundLoad.Stored.eval read absent frame.preserved before cast
    obtain ⟨u, assigned, next⟩ := frame.store entry found (.pointer _ _) w
    exact ⟨w, u, before, next,
      (Memory.State.PreservesBlocksOutside.refl _ _).assignLocation (.inr valid) assigned, read,
      ready.save entry fresh found cv assigned, _,
      .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
        .cons (.assign (.local found) eval (by rw [type]; exact cv _) assigned) <|
          .single .skipSequence⟩
  | once tmp cell init df =>
    obtain ⟨reader, code, onceFree, cellFree, initFree⟩ := ok
    have names := i.programCertificate.definitionNamesNodup
    let resolved := (Laws.globalEnvironment i.program rt t).functionDefinitionResolution names
      init df (EndToEnd.mem_of_lookup (lookup_of_lookupKey code))
    obtain ⟨⟨w, stored⟩, b, cellSymbol, cellValid, filled⟩ := source
    have cv := Partial.Word.cast (i := i) stored.1 rt
    obtain ⟨sb, slotSymbol, slotValid, read⟩ := stored.2
    have unshadowed : ∀ x ∈ [Cached.objectIds.once, symbol, cell, init], locals x = none := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact entry.localAbsent onceFree
      · exact absent
      · exact entry.localAbsent cellFree
      · exact entry.localAbsent initFree
    obtain ⟨later, u, kept, assigned, next, _, steps⟩ :=
      Cached.readWord (input := i) (tmp := tmp) entry frame before found
        (EndToEnd.mem_of_lookup (lookup_of_lookupKey reader)) unshadowed
        slotSymbol cellSymbol resolved.symbol slotValid cellValid filled read cv tail
    exact ⟨w, u, _, next, (kept.outside _).assignLocation (.inr valid) assigned, stored,
      Available.save (ready.preserved frame kept) entry fresh found cv assigned, _, steps⟩
  | closure name tmp df arity =>
    obtain ⟨_, code, pos, bound, alloc, unshadowed⟩ := ok
    have names := i.programCertificate.definitionNamesNodup
    let resolved := (Laws.globalEnvironment i.program rt t).functionDefinitionResolution names
      symbol df (EndToEnd.mem_of_lookup (lookup_of_lookupKey code))
    let l := layout id symbol tmp
    obtain ⟨allocated, heap, call⟩ := Partial.request (i := i) (l := l)
      ⟨names, EndToEnd.mem_of_lookup (lookup_of_lookupKey alloc), unshadowed⟩
      (entry.localAbsent unshadowed) resolved absent (runtime _ resolved.symbol) pos bound before t
    have kept := closureAllocationMemory_preservesExistingBlocks heap
    let ptr := Value.pointer t.nextBlock Offset.zero
    obtain ⟨u, assigned, next⟩ :=
      (frame.afterCall kept).store entry found (.pointer _ _) ptr
    have apart : t.nextBlock ≠ dst := by
      intro eq
      exact Nat.lt_irrefl _ (show t.validBlock t.nextBlock from
        eq.symm ▸ frame.allocated.blockValid found)
    have built :=
      (ClosureConstruction.ofInitialization (.allocation heap)).assignOther apart assigned
    have obj := ClosureConstruction.closureObject (values := []) (by simp) built
    have captured : Partial.Captured i.program symbol df arity [] u ptr :=
      ⟨_, _, rfl, resolved.symbol, resolved.functionPointer, obj⟩
    have newBlock : ∀ b, ptr = .pointer b Offset.zero → ¬initial.validBlock b := by
      intro b eq valid
      have same : t.nextBlock = b := (Value.pointer.inj eq).1
      exact Nat.lt_irrefl _ (show t.validBlock t.nextBlock from same.symm ▸ later.validBlock valid)
    obtain ⟨_, run⟩ := call (.sequence (.assign (.variable id object) (.tempVariable tmp object))
      (.sequence tail .stop))
    exact ⟨ptr, u, _, next, (kept.outside _).assignLocation (.inr valid) assigned,
      ⟨captured, newBlock⟩,
      Available.save (ready.preserved frame kept) entry fresh found (fun _ => rfl) assigned, _,
      .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
        run.trans <| .cons .skipSequence <|
        .cons (.assign (.local found) Tactic.ClightSteps.EvalExpr.temp_set_self rfl assigned) <|
        .single .skipSequence⟩


/-- Prepare any mixture of globals and function objects. The output words
refer to the same symbols as the input instructions, even when later
instructions extend the heap or update the caller frame. -/
theorem Load.prepare {ls : List Load}
    (ok : Safe i params ls)
    (sites : ∀ l ∈ ls, (l.dst, object) ∈ i.function.variables)
    (runtime : ∀ l ∈ ls, l.Supports i rt)
    (source : ∀ l ∈ ls, l.Ready i m)
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals temps initial)
    (frame : Memory.ActiveLocals i.program rt locals m t)
    (later : initial.PreservesBlocksOutside initial.validBlock t)
    (ready : Available i.program rt locals t params values)
    (before : TempEnvironment (clightModel i.program rt)) (tail : Clight.Statement) :
    ∃ ws u after, Memory.ActiveLocals i.program rt locals m u ∧
      t.PreservesBlocksOutside initial.validBlock u ∧
      List.Forall₂ (Holds i m initial u) ls ws ∧
      Available i.program rt locals u
        ((ls.map (fun l => (l.dst, object))).reverse ++ params) (ws.reverse ++ values) ∧
      ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function ((ls.map Load.statement).foldr .sequence tail)
          .stop locals before t) tr
        (.executing i.function tail .stop locals after u) := by
  induction ls generalizing params values t before with
  | nil => exact ⟨[], t, before, frame, .refl _ _, .nil, ready, _, .refl _⟩
  | cons l ls ih =>
    rw [Safe] at ok
    obtain ⟨free, fresh, verified, rest⟩ := ok
    obtain ⟨w, u, next, frame', kept, hold, ready', _, step⟩ :=
      run (sites l List.mem_cons_self) free fresh verified
        (runtime _ List.mem_cons_self) (source _ List.mem_cons_self)
        entry frame later ready before ((ls.map Load.statement).foldr .sequence tail)
    obtain ⟨ws, v, after, final, keep, held, all, _, more⟩ := ih rest
      (fun _ mem => sites _ (List.mem_cons_of_mem _ mem))
      (fun _ mem => runtime _ (List.mem_cons_of_mem _ mem))
      (fun _ mem => source _ (List.mem_cons_of_mem _ mem))
      frame' (later.trans kept) ready' next
    refine ⟨w :: ws, v, after, final, kept.trans keep,
      .cons (hold.later keep) held, ?_, _, step.trans more⟩
    rw [List.map_cons, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    exact all

end CertiLean.EmitC.DirectCall
