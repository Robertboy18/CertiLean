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

/-- The wrapper makes a typed call, assigns the result to its only local, then returns it. -/
def Layout.withArguments (l : Layout) (ty : Clight.CType)
    (types : List Clight.CType) (args : List Clight.Expr) : Clight.Function :=
  let callee := Clight.Expr.variable l.callee
    (.function types ty Clight.defaultCallingConvention)
  let call := Clight.Statement.call (some l.tmp) callee args
  let dest := Clight.Expr.variable l.dst ty
  { returnType := ty
    callingConvention := Clight.defaultCallingConvention
    parameters := l.parameters
    variables := [(l.dst, ty)]
    temporaries := [(l.tmp, ty)]
    body := .label l.start <| .sequence
      (.sequence (.sequence .skip call) (.assign dest (.tempVariable l.tmp ty)))
      (.sequence .skip (.return (some dest))) }

/-- Use precisely the named object parameters, in operand order. -/
def Layout.function (l : Layout) (ty : Clight.CType) : Clight.Function :=
  l.withArguments ty (signature l.operands) (arguments l.operands)

/-- Check both the complete function and the absence of local shadowing. -/
def Layout.Check (l : Layout) (ty : Clight.CType) (types : List Clight.CType)
    (args : List Clight.Expr) (fn : Clight.Function) : Prop :=
  fn = l.withArguments ty types args ∧ ((fn.parameters ++ fn.variables).map Prod.fst).Nodup ∧
    l.callee ∉ (fn.parameters ++ fn.variables).map Prod.fst ∧
    (fn.parameters.map Prod.snd).all byValue = true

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

/-- Reading the selected parameters in the fresh frame gives exactly the
given words. The other parameters may be arbitrary values. -/
private theorem read {locals temps body names}
    (entry : FunctionEntry1 (clightModel p rt) (allocator p rt) fn xs m locals temps body)
    (members : Passes p rt fn.parameters xs names vs)
    (casts : ∀ v ∈ vs, CastedValue (clightModel p rt) object v) :
    EvalExprList (clightModel p rt) locals temps body
      (arguments names) (signature names) vs := by
  induction members with
  | nil => exact .nil
  | cons member _ ih =>
    have cast := casts _ List.mem_cons_self
    obtain ⟨_, found, load⟩ := entry.parameterDereference (Laws.assignmentSeparation p rt)
      (Memory.functionEntry_localBlocksInjective p rt entry) member
      ((Laws.byValueAssignment p rt).byValueReadback (.pointer _ _) cast)
    exact .cons (.lvalue (.local found) load) (cast body)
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
  obtain ⟨rfl, distinct, absent, byval⟩ := shape
  let fn := l.withArguments ty types args
  obtain ⟨locals, temps, body, entry⟩ := Laws.functionEntry_nonempty p rt fn xs m distinct
    (fun param member => byValueType_of_byValue
      (List.all_eq_true.mp byval param.2 (List.mem_map_of_mem member))) length
  have evaluated := eval entry
  have frame := Memory.ActiveLocals.ofEntry entry
  obtain ⟨exit, result, kept, cast, post, resume⟩ := run body frame.preserved
  have fresh : ∀ {x b t}, locals.lookup x = some (b, t) → ¬ m.validBlock b :=
    fun found old => Laws.functionEntryPreexistingBlockDistinctFromLocals p rt entry old found rfl
  have allocated := frame.allocated.ofPreservesBlocksOutside kept
    (fun found owned => fresh found (valid _ owned))
  obtain ⟨b, dst⟩ := entry.localLookup (show (l.dst, ty) ∈ fn.parameters ++ fn.variables from
    List.mem_append_right _ List.mem_cons_self)
  obtain ⟨stored, assign⟩ :=
    allocated.toStoresAvailable.scalar (value := result) byVal dst
  have load := (Laws.byValueAssignment p rt).byValueReadback byVal cast assign
  obtain ⟨final, free⟩ := (allocated.assign (runtime := rt) assign).freeLocalsExists
    (Memory.functionEntry_localBlocksInjective p rt entry)
  have leaves : Leaves m body exit final := by
    refine ⟨(Memory.State.nextBlock_freeList free).trans
      (Memory.nextBlock_assignLocation assign), ?_⟩
    intro block outside
    have different : ∀ {x b t}, locals.lookup x = some (b, t) → block ≠ b := by
      rintro _ _ _ found rfl
      exact outside.elim (fresh found) (fun h => h (frame.allocated.blockValid found))
    refine (Memory.assignLocation_agreesAt_of_ne (different dst) assign).trans
      (Memory.State.freeList_agreesAt_of_blocks_ne ?_ free)
    intro range member
    obtain ⟨_, _, found⟩ := localBlock_of_mem_blocksOfLocals member
    exact different found
  have preserved := (frame.preserved.outside owned).trans kept
  have target := (Laws.globalEnvironment p rt body).resolveFunctionMember names
    defined locals (entry.localAbsent absent)
  let dest := Clight.Expr.variable l.dst ty
  let k : Continuation (clightModel p rt) :=
    .sequence (.assign dest (.tempVariable l.tmp ty))
      (.sequence (.sequence .skip (.return (some dest))) .stop)
  obtain ⟨_, steps⟩ := resume fn l.tmp locals temps k
  refine ⟨final, result, ?_, post final leaves, _, .cons (.internalFunction entry) <|
    .cons .label <| .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call (argumentTypes := types) (resultType := ty)
      (convention := Clight.defaultCallingConvention) rfl (abi ▸ target.evaluation temps)
      evaluated target.findFunction abi) <| steps.trans <| .cons .skipSequence <|
      .cons (.assign (.local dst) Tactic.ClightSteps.EvalExpr.temp_set_self (cast _) assign) <|
      .cons .skipSequence <| .cons .sequence <| .cons .skipSequence <|
      .single (.returnSome (.lvalue (.local dst) load) (cast _) free)⟩
  exact (preserved.assignLocation (.inl (fresh dst)) assign).freeList
    (Memory.functionEntry_blocksOfLocalsFresh p rt entry) free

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
    shape byVal names defined abi length (fun entry => read entry members casts) valid run

open Tactic.Header.Inline

/-- Validate the actual entry and its complete call graph once. Determinism
at the contract runtime then extends each constructed run to every run. -/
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
      (input.atCalls stop) (out.outputs i.program rt) (fun _ => result) := by
  have names := i.programCertificate.definitionNamesNodup
  have root : DefinedFunctions i.program (i.identifier :: fs) i.function :=
    ⟨i.identifier, List.mem_cons_self, lookup_of_lookupKey
      (EndToEnd.ObjectIndex.lookupKey_of_member names (i.function_mem (of_decide_eq_true member)))⟩
  exact Numbers.totalCalls
    (externalCallsClosed_of_callsClosedCheck names (callsClosedCheck_of_key closed))
    ((oneResult_chosenBase _ _).externalsFunctional _ _) root input stop out
    (fun _ => result) (fun _ => run)

end CertiLean.EmitC.DirectCall
