/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean
import CertiLeanCertify.Report
import CertiLeanExamples

/-!
# The claims hold for every table of digits

The digits of a big number are no part of the memory of the model. A table (`DigitTable`) says which number has its
digits at a block, and a world has one (`BlockAllocation.digits`), so a claim for every entry world is a claim for
every table. The function `next` makes a big number when its argument is large enough.

* `two_tables`: one certificate, two tables. From the same memory the two calls make two objects, and neither object
  is the number by the other table. So the claim says more than the claim at one fixed table.
* `twice`: one execution of two calls, with one table. The second call gets the object that the first one made.
* `check`: no statement of the library hides a table. The default table `DigitTable.witness` is in no statement, and a
  statement that takes a world with `∃` and reads its table names this table. The exceptions are listed, each with its
  reason. The same holds for what certify writes for a function.

The two theorems are about one function. They need no property of it except its claim.
-/

namespace CertiLeanTest.Runtime.DigitTables

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime (State HeapObject)
open CertiLean.Tactic.Certify

/-- The next number. -/
def next (n : Nat) : Nat := n + 1

-- By the counted route, whose claims read the table. `certilean next` finds an older rule for sums first, whose
-- claims read none (`MpzGhost.withWord`).
run_elab
  if let .error rejection ← (RouteWorld.certifyCounted ``next).run then throwError rejection.reason

/-- What the module of `next` reads of the memory: its boxed version releases the argument. -/
abbrev need : RouteConfig :=
  { drops := true, closures := false, tags := false, scalars := false, arrays := false }

/-! ## What a call makes -/

/-- By the table `digits` the object at `block` is the number `i`: its pointer at byte 16 goes to the digits of `i`. -/
def Points (digits : DigitTable) (memory : Memory.State) (block : Block) (i : Int) : Prop :=
  ∃ place, memory.load .int64 block 16 = some (.pointer place Offset.zero) ∧ digits.number place = some i

/-- A new number of a run is an object whose digits are where the table of the entry world has them. -/
theorem points_of_read {digits : DigitTable} {memory : Memory.State} {block : Block} {i : Int}
    (read : digits.ghost.mpzOf memory block = some i) : Points digits memory block i := by
  have header := MpzGhost.headed_mpzHeader read
  simp only [DigitTable.ghost, MpzGhost.headed, header, ↓reduceIte, MpzGhost.ofDigits] at read
  split at read
  · split at read
    · next place offset loaded =>
      split at read
      · next zero => exact ⟨place, zero ▸ loaded, read⟩
      · cases read
    · cases read
  · cases read

/-- The table that has the digits of `i - 1` where `digits` has those of `i`. -/
def shift (digits : DigitTable) : DigitTable where
  number place := (digits.number place).map (· - 1)
  places i := (digits.places (i + 1)).imp fun _ found => by simp [found]

/-- No object is the same number by a table and by its shift. -/
theorem Points.not_shift {digits : DigitTable} {memory : Memory.State} {block : Block} {i : Int}
    (points : Points digits memory block i) : ¬ Points (shift digits) memory block i := by
  rintro ⟨_, again, number⟩
  obtain ⟨place, loaded, found⟩ := points
  cases loaded.symm.trans again
  simp only [shift, found, Option.map_some, Option.some.injEq] at number
  omega

/-! ## One call -/

/-- The source primitives of the claim of `next`, with the calls of its module: `next` and its boxed version. -/
noncomputable abbrev model : CertiLean.Runtime.Primitives :=
  (Source.Model.routePrims .none false).closeCalls (List.map Closing.Input.declaration
    [next.certified.input, next.certified.callee.CertiLeanTest.Runtime.DigitTables.next._boxed.input])

/-- The run of the body at a number `n` with a large successor makes the big number `n + 1`. -/
theorem next_exec {state : State} {n : Nat} {value : SourceValue} (argument : Source.Model.NatRep state n value)
    (large : 2 ^ 63 ≤ n + 1) :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model model) next.certified.declaration.params.toList [value]
          (Source.Model.enter state) = some entryState ∧
      Exec (CertiLean.Runtime.model model) .empty entryState next.certified.code
        (.returned (.heap state.next) bodyState) ∧
      Source.Model.leave state bodyState = (state.allocate (HeapObject.initialMPZ (n + 1))).1 := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨rfl, ?_, ?_⟩
  · refine .letStep (.literal (.natImmediate (by decide))) ?_
    refine .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (Source.closedCall_prim (.natAdd argument (.inl ⟨by decide, rfl⟩) (.natMPZ large)))) ?_
    exact .return rfl
  · rfl

/-- The runtime of the claim of `next` in the world `world` with the heap `heap`. -/
noncomputable abbrev runtime (world : BlockAllocation) (heap : CertiLean.Runtime.Heap) : Concrete.Runtime.Interface :=
  headerRouteBaseAt (Contract.registry ++ Contract.NatArith.family.entries) .none next.certified.program (MpzGhost.withMalloc world heap).headed

/-- **One call of `next` in C, in an execution with the table `digits`.** The C function runs from `memory` on
`argument` back to every caller and returns an object that is the number `i` by `digits`. The memory after the call
and the block of this object meet `after`. -/
def Makes (digits : DigitTable) (argument : Value) (memory : Memory.State) (i : Int)
    (after : Memory.State → Block → Prop) : Prop :=
  ∃ (world : BlockAllocation) (heap : CertiLean.Runtime.Heap), world.digits = digits ∧
    ∀ caller locals temps continuation temporary, ∃ later block traces,
      ClightSemantics.Steps (clightModel next.certified.program (runtime world heap))
        (Clight1FunctionEntry next.certified.program (runtime world heap))
        (.calling (.internal next.certified.function) [argument]
          (.call (some temporary) caller locals temps continuation) memory)
        traces
        (.executing caller .skip continuation locals (temps.set temporary (.pointer block Offset.zero)) later) ∧
      Points digits later block i ∧ after later block

/-- A weaker condition on what the call leaves. -/
theorem Makes.imp {digits : DigitTable} {argument : Value} {memory : Memory.State} {i : Int}
    {after weaker : Memory.State → Block → Prop} (makes : Makes digits argument memory i after)
    (weaken : ∀ {later block}, Points digits later block i → after later block → weaker later block) :
    Makes digits argument memory i weaker := by
  obtain ⟨world, heap, same, runs⟩ := makes
  refine ⟨world, heap, same, fun caller locals temps continuation temporary => ?_⟩
  obtain ⟨later, block, traces, steps, points, holds⟩ := runs caller locals temps continuation temporary
  exact ⟨later, block, traces, steps, points, weaken points holds⟩

/-- `memory` holds a source heap in which `target` is the number `n`, with what the claim of `next` asks. -/
def Holds (digits : DigitTable) (memory : Memory.State) (n : Nat) (target : Value) : Prop :=
  ∃ (entry world : BlockAllocation) (state : State) (value : SourceValue),
    TieReady Program.GeneratedMainInlineHeader.identifiers.projection
        (RouteTie need (fun _ => .undefined) (RouteStrings next.certified.program) digits.ghost entry) world state
        memory ∧
      Source.Model.NatRep state n value ∧ world.ValueRelation value target

/-- The empty heap and a small number, in every memory. -/
theorem holds_small (digits : DigitTable) (memory : Memory.State) {n : Nat} (small : n < 2 ^ 63) :
    Holds digits memory n (.long (taggedWord n)) :=
  ⟨_, _, _, .tagged n, RouteTie.ready_empty memory (digits := digits), .inl ⟨small, rfl⟩,
    .tagged _ small, trivial⟩

/-- **The claim of `next` at one call**, for every table: the number after `n` is a new object, and the memory after
the call holds it. -/
theorem next_makes (digits : DigitTable) {memory : Memory.State} {n : Nat} {target : Value}
    (holds : Holds digits memory n target) (large : 2 ^ 63 ≤ n + 1) :
    Makes digits target memory (n + 1 : Nat) fun later block =>
      Holds digits later (n + 1) (.pointer block Offset.zero) := by
  obtain ⟨entry, world, state, value, ⟨relation, counts, tied⟩, argument, related⟩ := holds
  obtain ⟨entryState, bodyState, bound, execution, left⟩ := next_exec argument large
  obtain ⟨typed, targets, given, casts⟩ := treeArguments
    (program := next.certified.program) (memory := memory)
    (runtime := runtime (world.withDigits digits) state.heap) (allocation := world.withDigits digits)
    (ps := next.certified.declaration.params.toList)
    (types := next.certified.function.parameters.map Prod.snd) (args := [value]) rfl rfl (by
      simp only [List.mem_singleton, forall_eq]
      refine ⟨?_, target, related⟩
      rcases argument with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> trivial)
  obtain rfl : targets = [target] := by
    have given : (world.withDigits digits).ArgumentsRelation [value] targets := given
    cases given with
    | cons head tail =>
      cases tail
      rw [head.target_unique related]
  refine ⟨world.withDigits digits, state.heap, rfl, fun caller locals temps continuation temporary => ?_⟩
  obtain ⟨result, later, final, traces, steps, -, -, after, ⟨counted, held⟩, represented, -⟩ :=
    next.certified.refines _ (.least _ _ _) (fun _ => .undefined) (world.withDigits digits) state.heap _ state _ _ _ typed bound
      execution (fun _ => False) (world.withDigits digits) memory [target] caller locals temps continuation temporary
      (relation.withDigits digits) ⟨counts, (tied.withDigits digits).reenter⟩ (fun _ => False.elim) given casts
  rw [left] at after counted held
  obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp represented
  have made : (state.allocate (HeapObject.initialMPZ (n + 1))).1.heap state.next =
      some (HeapObject.initialMPZ (n + 1)) := by simp [State.allocate]
  refine ⟨later, final.embedding state.next, traces, steps, points_of_read (digits := digits) (held.mpz.2 below made rfl), _,
    final, _, .heap state.next, ⟨after, counted, held⟩, .inr ⟨large, _, _, rfl, made, rfl⟩, ?_⟩
  exact EmbeddedValueRelation.heap_iff.mpr ⟨below, rfl⟩

/-! ## Two tables, and two calls -/

/-- **The same certificate at two tables.** From every memory the call of `next` on `2 ^ 63 - 1` makes the number
`2 ^ 63` in an execution with the table `digits`, and also in one with the table `shift digits`. The object of the
one execution is not this number by the table of the other. -/
theorem two_tables (digits : DigitTable) (memory : Memory.State) :
    Makes digits (.long (taggedWord (2 ^ 63 - 1))) memory (2 ^ 63 : Nat)
        (fun later block => ¬ Points (shift digits) later block (2 ^ 63 : Nat)) ∧
      Makes (shift digits) (.long (taggedWord (2 ^ 63 - 1))) memory (2 ^ 63 : Nat)
        (fun later block => ¬ Points digits later block (2 ^ 63 : Nat)) :=
  have made digits := next_makes digits (holds_small digits memory (n := 2 ^ 63 - 1) (by decide)) (by decide)
  ⟨(made digits).imp fun points _ => points.not_shift,
    (made (shift digits)).imp fun points _ again => again.not_shift points⟩

/-- **One execution of two calls, with one table.** From every memory `next` makes the number `2 ^ 63` from
`2 ^ 63 - 1`. From the memory after this call `next` takes the new object and makes the number `2 ^ 63 + 1`, by the
same table. -/
theorem twice (digits : DigitTable) (memory : Memory.State) :
    Makes digits (.long (taggedWord (2 ^ 63 - 1))) memory (2 ^ 63 : Nat) fun middle first =>
      Makes digits (.pointer first Offset.zero) middle (2 ^ 63 + 1 : Nat) fun _ _ => True :=
  (next_makes digits (holds_small digits memory (n := 2 ^ 63 - 1) (by decide)) (by decide)).imp fun _ holds =>
    (next_makes digits holds (by decide)).imp fun _ _ => trivial

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms two_tables twice

/-! ## Every statement says which table it is about -/

/-- The constants of the library, its examples and the report, and what certify wrote for a function. What a proof or
the compiler of Lean generates is left out (`Name.isInternalDetail`). -/
def constants : CoreM (Array ConstantInfo) := do
  let env ← getEnv
  return env.constants.fold (init := #[]) fun all name info =>
    let library := (env.getModuleIdxFor? name).any fun index =>
      [`CertiLean, `CertiLeanExamples, `CertiLeanCertify].contains env.header.moduleNames[index]!.getRoot
    if (library || name.components.contains `certified) && !(privateToUserName name).isInternalDetail then
      all.push info
    else all

/-- Fails when a constant of `found` is not in `listed`, or one of `listed` is not found. -/
def compare (what : String) (found : Array Name) (listed : List (Name × String)) : CoreM Unit := do
  let listed := listed.map (·.1)
  let new := found.filter (!listed.contains ·)
  unless new.isEmpty do throwError "{what} is in {new.qsort Name.lt}"
  let old := listed.filter (!found.contains ·)
  unless old.isEmpty do throwError "{what} is no longer in {old}"

/-- The constants that name the default table, each with the reason. No claim is among them. -/
def defaults : List (Name × String) :=
  [(``BlockAllocation.entry, "the default argument"),
    (``BlockAllocation.identity, "the default argument"),
    (``BlockAllocation.ofBlocks, "the default argument"),
    (``CertiLean.Tactic.Header.Inline.Sample.allocation,
      "a witness: the world of the memory with one object of each kind")]

/-- Whether the default table is in the type of a constant, or in the value of a definition. -/
def hasDefault (info : ConstantInfo) : Bool :=
  let has (e : Expr) : Bool := (e.find? (·.isConstOf ``DigitTable.witness)).isSome
  has info.type || match info with
    | .defnInfo definition => has definition.value
    | _ => false

/-- What the search for chosen worlds found out so far: whether a constant reads the table of its argument, and
whether a definition takes a world with `∃`. -/
structure Known where
  /-- For a constant and the number of an argument. -/
  reads : Std.HashMap (Name × Nat) Bool := {}
  /-- For a definition of a proposition. -/
  chooses : Std.HashMap Name Bool := {}

/-- The search keeps what it found out. -/
abbrev SearchM := StateRefT Known CoreM

/-- The body of a binder at a new free variable. -/
def openBody (body : Expr) : SearchM (FVarId × Expr) := do
  let x : FVarId := ⟨← mkFreshId⟩
  return (x, body.instantiate1 (.fvar x))

mutual

/-- Whether `e` is the world `world`, or a world that takes over its table: a function made it from `world`, or it is
given by its fields. -/
partial def isWorld (world : FVarId) (e : Expr) : CoreM Bool := do
  if e.isFVarOf world then return true
  let args := e.getAppArgs
  if e.isAppOfArity ``BlockAllocation.mk 4 then return ← isTable world args[3]!
  let .const name _ := e.getAppFn | return false
  let some info := (← getEnv).find? name | return false
  unless info.type.getForallBody.isConstOf ``BlockAllocation do return false
  args.anyM (isWorld world)

/-- Whether `e` is the table of such a world. -/
partial def isTable (world : FVarId) : Expr → CoreM Bool
  | .app (.const ``BlockAllocation.digits _) e | .proj ``BlockAllocation 3 e => isWorld world e
  | _ => return false

end

mutual

/-- Whether the constant `name` reads the table of its argument `index`: it gives this world to `MpzGhost.withMalloc`,
or uses its table for anything but an equation of tables or the table of the next world. -/
partial def reads (name : Name) (index : Nat) : SearchM Bool := do
  if name == ``MpzGhost.withMalloc || name == ``BlockAllocation.digits then return index == 0
  if let some known := (← get).reads[(name, index)]? then return known
  modify fun known => { known with reads := known.reads.insert (name, index) false }
  let answer ← match (← getEnv).find? name with
    | some (.defnInfo info) => readsParameter info.value index
    | some (.inductInfo info) => info.ctors.anyM fun ctor => do
      let type := (← getConstInfo ctor).type
      if index < info.numParams then readsParameter type index else readsFields type
    | _ => pure false
  modify fun known => { known with reads := known.reads.insert (name, index) answer }
  return answer

/-- The same for the parameter `index` of a function or of the type of a constructor. -/
partial def readsParameter (e : Expr) (index : Nat) : SearchM Bool := do
  match e with
  | .lam _ _ body _ | .forallE _ _ body _ =>
    let (x, body) ← openBody body
    if index == 0 then readsWorld x body else readsParameter body (index - 1)
  | _ => return false

/-- The same for each world among the arguments of a constructor of type `e`. The world that an inductive predicate
has as an index is made of these. -/
partial def readsFields (e : Expr) : SearchM Bool := do
  let .forallE _ type body _ := e | return false
  let (x, body) ← openBody body
  if type.isConstOf ``BlockAllocation then if ← readsWorld x body then return true
  readsFields body

/-- Whether `e` reads the table of the world `world`. -/
partial def readsWorld (world : FVarId) (e : Expr) : SearchM Bool := do
  unless e.containsFVar world do return false
  match e with
  | .app .. =>
    if e.isAppOfArity ``Eq 3 && e.appFn!.appFn!.appArg!.isConstOf ``DigitTable then return false
    let args := e.getAppArgs
    if e.isAppOfArity ``BlockAllocation.mk 4 then if ← isTable world args[3]! then
      return ← args.pop.anyM (readsWorld world)
    if let .const name _ := e.getAppFn then
      for index in [0:args.size] do
        if ← isWorld world args[index]! then if ← reads name index then return true
    if ← args.anyM fun a => if a.isFVarOf world then pure false else readsWorld world a then return true
    readsWorld world (if e.getAppFn.isLambda then e.headBeta else e.getAppFn)
  | .lam _ type body _ | .forallE _ type body _ =>
    return (← readsWorld world type) || (← readsWorld world (← openBody body).2)
  | .letE _ _ value body _ => return (← readsWorld world value) || (← readsWorld world (body.instantiate1 value))
  | .mdata _ e => readsWorld world e
  | .proj name index e =>
    let digits := (getStructureFields (← getEnv) name)[index]?.any (name == ``BlockAllocation && · == `digits)
    return (e.isFVarOf world && digits) || (← readsWorld world e)
  | _ => return false

end

/-- Whether the definition `name` of a proposition takes a world with `∃`, itself or through another definition. -/
partial def chooses (name : Name) : SearchM Bool := do
  if let some known := (← get).chooses[name]? then return known
  modify fun known => { known with chooses := known.chooses.insert name false }
  let some (.defnInfo info) := (← getEnv).find? name | return false
  unless info.type.getForallBody.isProp do return false
  let direct := info.value.find? fun e => e.isAppOfArity ``Exists 2 && e.appFn!.appArg!.isConstOf ``BlockAllocation
  let answer ← if direct.isSome then pure true else info.value.getUsedConstants.anyM chooses
  modify fun known => { known with chooses := known.chooses.insert name answer }
  return answer

/-- Whether `e` takes a world with `∃`, reads its table and does not say `world.digits = …`. A definition that takes a
world is unfolded at its arguments, so a predicate that `e` gives to it counts too. -/
partial def hasUnnamed (e : Expr) : SearchM Bool := do
  match e with
  | .app .. | .const .. =>
    let args := e.getAppArgs
    if e.isAppOfArity ``Exists 2 && args[0]!.isConstOf ``BlockAllocation then
      if let .lam _ _ body _ := args[1]! then
        let (world, body) ← openBody body
        -- A predicate that came from a definition stands here as a function applied to the world.
        let body ← Core.betaReduce body
        let named := body.find? fun e => e.isAppOfArity ``Eq 3 &&
          e.appFn!.appArg! == mkApp (mkConst ``BlockAllocation.digits) (.fvar world) &&
          !e.appArg!.containsFVar world
        return (named.isNone && (← readsWorld world body)) || (← hasUnnamed body)
    if let .const name levels := e.getAppFn then
      if ← chooses name then
        return ← hasUnnamed ((← getConstInfo name).instantiateValueLevelParams! levels |>.beta args)
    if ← args.anyM hasUnnamed then return true
    if e.getAppFn.isConst then return false
    hasUnnamed (if e.getAppFn.isLambda then e.headBeta else e.getAppFn)
  | .lam _ type body _ | .forallE _ type body _ =>
    return (← hasUnnamed type) || (← hasUnnamed (← openBody body).2)
  | .letE _ _ value body _ => return (← hasUnnamed value) || (← hasUnnamed (body.instantiate1 value))
  | .mdata _ e | .proj _ _ e => hasUnnamed e
  | _ => return false

/-- Whether the type of a constant, or the value of a definition of a proposition, has a world whose table is read and
not named. -/
def isUnnamed (info : ConstantInfo) : SearchM Bool := do
  if ← hasUnnamed info.type then return true
  let .defnInfo definition := info | return false
  if definition.type.getForallBody.isProp then hasUnnamed definition.value else return false

/-- The statements that take a world with `∃`, read its table and do not name it, each with the reason. -/
def unnamed : List (Name × String) :=
  [(``ForeignCalls.exists_run, "a witness: a call at which all premises of a row hold")]

/-- **No statement hides a table.** The default table is only in the constants of `defaults`, and every statement that
takes a world with `∃` and reads its table names this table, except those of `unnamed`. So a claim holds for every
table, or it says for which one. -/
def check : CoreM Unit := do
  let all ← constants
  compare "the default table of digits" ((all.filter hasDefault).map (·.name)) defaults
  let found ← (all.filterM isUnnamed).run' {}
  compare "a world with a table that is read and not named" (found.map (·.name)) unnamed

/-- A definition that gives its world to a predicate, as `Closing.CellInitialRunsWith` does. -/
def InSomeWorld (runs : BlockAllocation → Prop) : Prop := ∃ world, runs world

/-- A claim at the table of some world. -/
def Hidden (heap : CertiLean.Runtime.Heap) : Prop :=
  InSomeWorld fun world => (MpzGhost.withMalloc world heap).headed.Framed

/-- A reflexive equality does not name a table independently of the chosen world. -/
def Reflexive (heap : CertiLean.Runtime.Heap) : Prop :=
  InSomeWorld fun world => world.digits = world.digits ∧ (MpzGhost.withMalloc world heap).headed.Framed

/-- The same claim for every table. -/
def Open (heap : CertiLean.Runtime.Heap) : Prop :=
  ∀ digits, InSomeWorld fun world => world.digits = digits ∧ (MpzGhost.withMalloc world heap).headed.Framed

run_meta do
  let finds (name : Name) : CoreM Bool := do (isUnnamed (← getConstInfo name)).run' {}
  unless ← finds ``Hidden do throwError "the search does not find the table of `Hidden`"
  unless ← finds ``Reflexive do throwError "a reflexive equation hides the choice of table"
  if ← finds ``Open then throwError "the search rejects `Open`"
  check

end CertiLeanTest.Runtime.DigitTables
