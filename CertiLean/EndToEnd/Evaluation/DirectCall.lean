/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Retain
public import CertiLean.EndToEnd.Claim.Header

/-!
# A direct call with a checked argument list

The wrapper passes some of its parameters to a single function and returns
the value stored by the call. The callee may allocate a result or retain an
input. Neither the assignment to a local nor its release changes that object.
-/

@[expose] public section

namespace CertiLean.EmitC.DirectCall

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

/-- All the names of a wrapper, including the arguments in call order. -/
structure Layout where
  parameters : List (Clight.Ident × Clight.CType)
  operands : List Clight.Ident
  callee : Clight.Ident
  start : Clight.Ident
  dst : Clight.Ident
  tmp : Clight.Ident

/-- Each actual parameter passed to this callee is an object word. -/
def signature (args : List Clight.Ident) := args.map fun _ => object

/-- The corresponding Clight expression list. -/
def arguments (args : List Clight.Ident) := args.map fun n => Clight.Expr.variable n object

/-- The call after the compiler has prepared its operands. -/
def Layout.call (l : Layout) (ty : Clight.CType) (types : List Clight.CType)
    (args : List Clight.Expr) : Clight.Statement :=
  let target := Clight.Expr.variable l.callee
    (.function types ty Clight.defaultCallingConvention)
  .call (some l.tmp) target args

/-- A preparation step may initialize temporaries for the call, for example by boxing
the zero words inserted at erased arguments. -/
def Layout.prepared (l : Layout) (ty : Clight.CType)
    (types : List Clight.CType) (args : List Clight.Expr) (setup : Clight.Statement)
    (temps : List (Clight.Ident × Clight.CType)) (updates : List Clight.Statement) : Clight.Function :=
  let dest := Clight.Expr.variable l.dst ty
  { returnType := ty
    callingConvention := Clight.defaultCallingConvention
    parameters := l.parameters
    variables := [(l.dst, ty)]
    temporaries := (l.tmp, ty) :: temps
    body := .label l.start <| updates.foldr .sequence <| .sequence
      (.sequence (.sequence setup (l.call ty types args)) (.assign dest (.tempVariable l.tmp ty)))
      (.sequence .skip (.return (some dest))) }

/-- A call with all operands available at entry. -/
def Layout.withArguments (l : Layout) (ty : Clight.CType)
    (types : List Clight.CType) (args : List Clight.Expr) : Clight.Function :=
  l.prepared ty types args .skip [] []

/-- Use precisely the named object parameters, in operand order. -/
def Layout.function (l : Layout) (ty : Clight.CType) : Clight.Function :=
  l.withArguments ty (signature l.operands) (arguments l.operands)

/-- Check the complete body, by-value parameters and absence of shadowing. -/
def Layout.CheckPrepared (l : Layout) (ty : Clight.CType) (types : List Clight.CType)
    (args : List Clight.Expr) (setup : Clight.Statement)
    (temps : List (Clight.Ident × Clight.CType)) (updates : List Clight.Statement)
    (fn : Clight.Function) : Prop :=
  fn = l.prepared ty types args setup temps updates ∧ ((fn.parameters ++ fn.variables).map Prod.fst).Nodup ∧
    l.callee ∉ (fn.parameters ++ fn.variables).map Prod.fst ∧
    (fn.parameters.map Prod.snd).all byValue = true

/-- Check a call without preparation. -/
def Layout.Check (l : Layout) (ty : Clight.CType) (types : List Clight.CType)
    (args : List Clight.Expr) (fn : Clight.Function) : Prop :=
  l.CheckPrepared ty types args .skip [] [] fn

/-- The layout check for an object-parameter call. -/
def Layout.Matches (l : Layout) (ty : Clight.CType) (fn : Clight.Function) : Prop :=
  l.Check ty (signature l.operands) (arguments l.operands) fn

variable {p : CheckedProgram} {rt : Interface} {l : Layout} {fn : Clight.Function}
  {m : Memory.State} {xs vs : List Value} {ty : Clight.CType}

/-- Each operand names a parameter at the corresponding position of the input. -/
def Passes (p : CheckedProgram) (rt : Interface) (params : List (Clight.Ident × Clight.CType))
    (xs : List Value) (names : List Clight.Ident) (vs : List Value) : Prop :=
  List.Forall₂ (fun n v => ParameterValueMember (model := clightModel p rt)
    n object v params xs) names vs

/-- The selected parameters still hold their incoming values after a call
that preserves stack locals. The old heap may have changed. -/
theorem read {locals temps body names} {later : Memory.State}
    (ready : TempEnvironment (clightModel p rt))
    (entry : FunctionEntry1 (clightModel p rt) (allocator p rt) fn xs m locals temps body)
    (kept : body.PreservesBlocksOutside m.validBlock later)
    (members : Passes p rt fn.parameters xs names vs)
    (casts : ∀ v ∈ vs, CastedValue (clightModel p rt) object v) :
    EvalExprList (clightModel p rt) locals ready later
      (arguments names) (signature names) vs := by
  induction members with
  | nil => exact .nil
  | cons member _ ih =>
    have cast := casts _ List.mem_cons_self
    obtain ⟨block, found, load⟩ := entry.parameterDereference (Laws.assignmentSeparation p rt)
      (Memory.functionEntry_localBlocksInjective p rt entry) member
      ((Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast)
    have valid := (Memory.ActiveLocals.ofEntry entry).allocated.blockValid found
    have same := (kept.agrees block valid (fun old =>
      Laws.functionEntryPreexistingBlockDistinctFromLocals p rt entry old found rfl)).load .int64 0
    exact .cons (.lvalue (.local found) (same.symm.trans load)) (cast later)
      (ih (fun _ h => casts _ (List.mem_cons_of_mem _ h)))

/-- The callee returns to the caller's temporary. Both internal functions
and modeled external calls may serve as targets. -/
def Resume (p : CheckedProgram) (rt : Interface) (callee : Clight.Fundef)
    (vs : List Value) (m final : Memory.State) (v : Value) : Prop :=
  ∀ (caller : Clight.Function) (tmp : Clight.Ident)
    (locals : LocalEnvironment (clightModel p rt))
    (temps : TempEnvironment (clightModel p rt))
    (k : Continuation (clightModel p rt)),
    ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
      (.calling callee vs (.call (some tmp) caller locals temps k) m) tr
      (.executing caller .skip k locals (temps.set tmp v) final)

/-- An external value reaches the destination in one call and one return. -/
theorem external {ext args conv value trace final}
    (call : rt.externalCall ext vs m trace value final) :
    Resume p rt (.external ext args ty conv) vs m final value :=
  fun _ _ _ _ _ => ⟨_, .cons (.externalFunction call) (.single .returnState)⟩

/-- After the call, store the result and return that local. -/
def Layout.continueWith (l : Layout) (p : CheckedProgram) (rt : Runtime.Interface) (ty : Clight.CType) :
    Continuation (clightModel p rt) :=
  let dest := Clight.Expr.variable l.dst ty
  .sequence (.assign dest (.tempVariable l.tmp ty))
    (.sequence (.sequence .skip (.return (some dest))) .stop)

/-- Finish a call in an arbitrary live frame, including a frame with saved
temporaries or new reference counts. The frame boundary separates the caller's
locals from any new heap values passed to the callee. Those values may be
consumed by the call. All local blocks must be preserved. -/
theorem finishInFrame {types : List Clight.CType} {args : List Clight.Expr} {callee : Clight.Fundef}
    {owned : Block → Prop} {out : Memory.State → Value → Prop}
    {locals temps initial body ready} {boundary : Memory.State}
    (entry : FunctionEntry1 (clightModel p rt) (allocator p rt) fn xs m locals temps initial)
    (byVal : ByValueType ty) (ret : ty = fn.returnType)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (defined : (l.callee, .function callee) ∈ p.input.definitions)
    (absent : l.callee ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (abi : fundefType callee = .function types ty Clight.defaultCallingConvention)
    (dstMember : (l.dst, ty) ∈ fn.parameters ++ fn.variables)
    (evaluated : EvalExprList (clightModel p rt) locals ready body args types vs)
    (live : ∀ {x b t}, locals.lookup x = some (b, t) → boundary.validBlock b)
    (valid : ∀ b, owned b → m.validBlock b ∨ ¬ boundary.validBlock b)
    (allocatedBefore : Memory.LocalAllocationInvariant p.composites locals body)
    (preserves : m.PreservesBlocksOutside owned body)
    (run : ∃ exit result, body.PreservesBlocksOutside owned exit ∧
      CastedValue (clightModel p rt) ty result ∧
      (∀ final, Leaves m boundary exit final → out final result) ∧
      Resume p rt callee vs body exit result) :
    ∃ final v, m.PreservesBlocksOutside owned final ∧ out final v ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (l.call ty types args) (l.continueWith p rt ty) locals ready body)
        tr (.returning v .stop final) := by
  obtain ⟨exit, result, kept, cast, post, resume⟩ := run
  have fresh : ∀ {x b t}, locals.lookup x = some (b, t) → ¬ m.validBlock b :=
    fun found old => Laws.functionEntryPreexistingBlockDistinctFromLocals p rt entry old found rfl
  have allocated := allocatedBefore.ofPreservesBlocksOutside kept
    (fun found owned => (valid _ owned).elim (fresh found) fun h => h (live found))
  obtain ⟨b, dst⟩ := entry.localLookup dstMember
  obtain ⟨stored, assign⟩ :=
    allocated.toStoresAvailable.scalar (value := result) byVal dst
  have load := (Laws.byValueAssignment p rt).byValueReadback byVal cast assign
  obtain ⟨final, free⟩ := (allocated.assign (runtime := rt) assign).freeLocalsExists
    (Memory.functionEntry_localBlocksInjective p rt entry)
  have leaves : Leaves m boundary exit final := by
    refine ⟨(Memory.State.nextBlock_freeList free).trans
      (Memory.nextBlock_assignLocation assign), ?_⟩
    intro block outside
    have different : ∀ {x b t}, locals.lookup x = some (b, t) → block ≠ b := by
      rintro _ _ _ found rfl
      exact outside.elim (fresh found) (fun h => h (live found))
    refine (Memory.assignLocation_agreesAt_of_ne (different dst) assign).trans
      (Memory.State.freeList_agreesAt_of_blocks_ne ?_ free)
    intro range member
    obtain ⟨_, _, found⟩ := localBlock_of_mem_blocksOfLocals member
    exact different found
  have preserved := preserves.trans kept
  have target := (Laws.globalEnvironment p rt body).resolveFunctionMember names
    defined locals (entry.localAbsent absent)
  obtain ⟨_, steps⟩ := resume fn l.tmp locals ready (l.continueWith p rt ty)
  refine ⟨final, result, ?_, post final leaves, _, .cons (.call (argumentTypes := types) (resultType := ty)
      (convention := Clight.defaultCallingConvention) rfl (abi ▸ target.evaluation ready)
      evaluated target.findFunction abi) <| steps.trans <| .cons .skipSequence <|
      .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) assign) <|
      .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
      .single (.returnSome (.lvalue (.local dst) load) (ret ▸ cast _) free)⟩
  exact (preserved.assignLocation (.inl (fresh dst)) assign).freeList
    (Memory.functionEntry_blocksOfLocalsFresh p rt entry) free

/-- Calls that only transfer pre-existing blocks can use the current memory
as the frame boundary. -/
theorem finish {types : List Clight.CType} {args : List Clight.Expr} {callee : Clight.Fundef}
    {owned : Block → Prop} {out : Memory.State → Value → Prop}
    {locals temps initial body ready}
    (entry : FunctionEntry1 (clightModel p rt) (allocator p rt) fn xs m locals temps initial)
    (byVal : ByValueType ty) (ret : ty = fn.returnType)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (defined : (l.callee, .function callee) ∈ p.input.definitions)
    (absent : l.callee ∉ (fn.parameters ++ fn.variables).map Prod.fst)
    (abi : fundefType callee = .function types ty Clight.defaultCallingConvention)
    (dstMember : (l.dst, ty) ∈ fn.parameters ++ fn.variables)
    (evaluated : EvalExprList (clightModel p rt) locals ready body args types vs)
    (valid : ∀ b, owned b → m.validBlock b)
    (allocatedBefore : Memory.LocalAllocationInvariant p.composites locals body)
    (preserves : m.PreservesBlocksOutside owned body)
    (run : ∃ exit result, body.PreservesBlocksOutside owned exit ∧
      CastedValue (clightModel p rt) ty result ∧
      (∀ final, Leaves m body exit final → out final result) ∧
      Resume p rt callee vs body exit result) :
    ∃ final v, m.PreservesBlocksOutside owned final ∧ out final v ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.executing fn (l.call ty types args) (l.continueWith p rt ty) locals ready body)
        tr (.returning v .stop final) := by
  exact finishInFrame entry byVal ret names defined absent abi dstMember evaluated
    allocatedBefore.blockValid (fun b h => .inl (valid b h)) allocatedBefore preserves run

/-- Run a sequence of heap updates, prepare the temporaries, then call,
assign and return. These instructions may update owned objects. The memory
`after` records their new contents without the wrapper's own locals. -/
theorem executesAfter {setup : Clight.Statement} {extra : List (Clight.Ident × Clight.CType)}
    {types : List Clight.CType} {args : List Clight.Expr}
    {callee : Clight.Fundef} {owned : Block → Prop}
    {out : Memory.State → Value → Prop}
    {updates : List Clight.Statement} {after : Memory.State}
    (shape : l.CheckPrepared ty types args setup extra updates fn) (byVal : ByValueType ty)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (defined : (l.callee, .function callee) ∈ p.input.definitions)
    (abi : fundefType callee =
      .function types ty Clight.defaultCallingConvention)
    (length : l.parameters.length = xs.length)
    (prepare : ∀ {locals temps initial},
      FunctionEntry1 (clightModel p rt) (allocator p rt) fn xs m locals temps initial →
      ∀ k, ∃ middle body ready pre tr, initial.PreservesBlocksOutside owned body ∧
        after.PreservesExistingBlocks body ∧
        (∀ tail, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
          (.executing fn (updates.foldr .sequence tail) .stop locals temps initial) pre
          (.executing fn tail .stop locals temps middle)) ∧
        Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
          (.executing fn setup (.sequence (l.call ty types args) k) locals temps middle) tr
          (.executing fn (l.call ty types args) k locals ready body) ∧
        EvalExprList (clightModel p rt) locals ready body args types vs)
    (valid : ∀ b, owned b → m.validBlock b)
    (run : ∀ body, after.PreservesExistingBlocks body → ∃ exit result,
      body.PreservesBlocksOutside owned exit ∧ CastedValue (clightModel p rt) ty result ∧
      (∀ final, Leaves m body exit final → out final result) ∧
      Resume p rt callee vs body exit result) :
    ∃ final v, m.PreservesBlocksOutside owned final ∧ out final v ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) xs .stop m) tr (.returning v .stop final) := by
  obtain ⟨rfl, distinct, absent, byval⟩ := shape
  let fn := l.prepared ty types args setup extra updates
  obtain ⟨locals, temps, initial, entry⟩ := Laws.functionEntry_nonempty p rt fn xs m distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp byval param.2 (List.mem_map_of_mem member))) length
  let k := l.continueWith p rt ty
  obtain ⟨middle, body, ready, pre, tr, safe, current, beginSteps, prep, evaluated⟩ := prepare entry k
  have frame := Memory.ActiveLocals.ofEntry entry
  have allocated := frame.allocated.ofPreservesBlocksOutside safe (fun found own =>
    Laws.functionEntryPreexistingBlockDistinctFromLocals p rt entry (valid _ own) found rfl)
  obtain ⟨final, result, preserved, post, _, steps⟩ :=
    finish (l := l) (out := out) entry byVal rfl names defined absent abi
      (List.mem_append_right _ List.mem_cons_self) evaluated valid allocated
      ((frame.preserved.outside owned).trans safe) (run body current)
  exact ⟨final, result, preserved, post, _, .cons (.internalFunction entry) <|
    .cons .label <| (beginSteps _).trans <| .cons .sequence <| .cons .sequence <|
    .cons .sequence <| prep.trans steps⟩

/-- Compose any evaluation of the actual C arguments with the callee,
assignment and return. Only pre-existing blocks can be owned by the callee.
A result allocated inside the call survives the release of the locals. -/
theorem executesWith {types : List Clight.CType} {args : List Clight.Expr}
    {callee : Clight.Fundef} {owned : Block → Prop}
    {out : Memory.State → Value → Prop}
    (shape : l.Check ty types args fn) (byVal : ByValueType ty)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (defined : (l.callee, .function callee) ∈ p.input.definitions)
    (abi : fundefType callee =
      .function types ty Clight.defaultCallingConvention)
    (length : l.parameters.length = xs.length)
    (eval : ∀ {locals temps body},
      FunctionEntry1 (clightModel p rt) (allocator p rt) fn xs m locals temps body →
      EvalExprList (clightModel p rt) locals temps body args types vs)
    (valid : ∀ b, owned b → m.validBlock b)
    (run : ∀ body, m.PreservesExistingBlocks body → ∃ exit result,
      body.PreservesBlocksOutside owned exit ∧ CastedValue (clightModel p rt) ty result ∧
      (∀ final, Leaves m body exit final → out final result) ∧
      Resume p rt callee vs body exit result) :
    ∃ final v, m.PreservesBlocksOutside owned final ∧ out final v ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) xs .stop m) tr (.returning v .stop final) := by
  apply executesAfter (setup := .skip) (extra := []) (updates := []) shape byVal names defined abi length _ valid run
  intro locals temps body entry k
  exact ⟨body, body, temps, _, _, .refl _ _, (Memory.ActiveLocals.ofEntry entry).preserved,
    fun _ => .refl _, .single .skipSequence, eval entry⟩

/-- Compose a run of the callee with a checked argument selection and the
wrapper's assignment and return. Only pre-existing objects can be owned
by the callee. A result allocated during the call survives the wrapper. -/
theorem executes {callee : Clight.Fundef} {owned : Block → Prop}
    {out : Memory.State → Value → Prop}
    (shape : l.Matches ty fn) (byVal : ByValueType ty)
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (defined : (l.callee, .function callee) ∈ p.input.definitions)
    (abi : fundefType callee =
      .function (signature l.operands) ty Clight.defaultCallingConvention)
    (length : l.parameters.length = xs.length)
    (members : Passes p rt l.parameters xs l.operands vs)
    (casts : ∀ v ∈ vs, CastedValue (clightModel p rt) object v)
    (valid : ∀ b, owned b → m.validBlock b)
    (run : ∀ body, m.PreservesExistingBlocks body → ∃ exit result,
      body.PreservesBlocksOutside owned exit ∧ CastedValue (clightModel p rt) ty result ∧
      (∀ final, Leaves m body exit final → out final result) ∧
      Resume p rt callee vs body exit result) :
    ∃ final v, m.PreservesBlocksOutside owned final ∧ out final v ∧
      ∃ tr, Steps (clightModel p rt) (Laws.Clight1FunctionEntry p rt)
        (.calling (.internal fn) xs .stop m) tr (.returning v .stop final) := by
  have original := shape.1
  subst fn
  exact executesWith (args := arguments l.operands) (types := signature l.operands)
    shape byVal names defined abi length (fun entry => read _ entry (.refl _ _) members casts) valid run

open Tactic.Header.Inline

/-- The call graph restricts the determinism obligation to the external
functions reachable from the entry. No restriction applies to other calls. -/
theorem totalWith {i : Closing.Input} {fs : List Clight.Ident} {B : Type} {rt : Runtime.Interface}
    (member : EntryCheck.memberCheck i = true)
    (closed : callsClosedCheckKey i.program (i.identifier :: fs) = true)
    (functional : ExternalsFunctional (clightModel i.program rt)
      (CalledExternals i.program (i.identifier :: fs)))
    (input : Inputs Unit (ClightCall i.program rt))
    (stop : ∀ b call, input.Rep b call → input.Rep b { call with continuation := .stop })
    (out : MemRep B) (result : B)
    (run : ∀ call, input.Rep () call → Numbers.Returns i.program
      rt i.function call.arguments call.memory out result) :
    TotalCorrect (clightMemorySystem i.program rt i.function)
      (input.atCalls stop) (out.outputs i.program rt) (fun _ => result) := by
  have names := i.programCertificate.definitionNamesNodup
  have root : DefinedFunctions i.program (i.identifier :: fs) i.function :=
    ⟨i.identifier, List.mem_cons_self, lookup_of_lookupKey
      (EndToEnd.ObjectIndex.lookupKey_of_member names (i.function_mem (of_decide_eq_true member)))⟩
  exact Numbers.totalCalls
    (externalCallsClosed_of_callsClosedCheck names (callsClosedCheck_of_key closed))
    functional root input stop out (fun _ => result) (fun _ => run)

/-- Specialize the direct-call rule to the selected MPZ contracts. -/
theorem total {i : Closing.Input} {fs : List Clight.Ident} {B : Type}
    (member : EntryCheck.memberCheck i = true)
    (closed : callsClosedCheckKey i.program (i.identifier :: fs) = true)
    (input : Inputs Unit (ClightCall i.program (chosenBase i.program MpzGhost.ofExtent)))
    (stop : ∀ b call, input.Rep b call → input.Rep b { call with continuation := .stop })
    (out : MemRep B) (result : B)
    (run : ∀ call, input.Rep () call → Numbers.Returns i.program
      (chosenBase i.program MpzGhost.ofExtent) i.function call.arguments call.memory out result) :
    let rt := chosenBase i.program MpzGhost.ofExtent
    TotalCorrect (clightMemorySystem i.program rt i.function)
      (input.atCalls stop) (out.outputs i.program rt) (fun _ => result) :=
  totalWith member closed ((oneResult_chosenBase _ _).externalsFunctional _ _)
    input stop out result run

end CertiLean.EmitC.DirectCall
