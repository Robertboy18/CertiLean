/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.Source

import all Lean.Compiler.LCNF.Basic

/-!
# The bodies of the functions that build a `Name`

The compiled body of `Lean.Name.str._override` or `Lean.Name.num._override` computes the hash of
the new name with `String.hash` and `mixHash`; the body of `Lean.Name.mkStr1` to
`Lean.Name.mkStr8` calls `Lean.Name.str._override` once per string, from the anonymous name. Two
checks read such bodies.

* `stuckCode stuck jps code`: every path of `code` reaches a `let` of a call of a function `f`
  with `stuck f`, a jump to a join point of `jps` or `unreachable`. `stuckCode_not_returned`: in a
  runtime where no call of such a function has a step, no run of such a code returns, from every
  state, in every join environment whose join points of `jps` have stuck bodies (`JoinsStuck`).
* `nameChainCheck params code`: `code` binds the anonymous name, then `strOverride` of it and the
  first parameter, of that local and the next parameter, and so on, and returns the last local
  (`strChain`). `groundOf?_nameChain`: from the locals `bindLocals [] params grounds`, `groundOf?`
  reads the ground value `nameStrs? (.boxed 0) grounds` of such a code, the ground value of the
  call of the function of `mkStrNames` on `grounds` (`nameCall?_of_mkStr`).
* `bindLocals_holds`: after `bindParams` binds parameters to values that are the ground values
  `grounds` in a heap, the locals hold `bindLocals acc params grounds` in that heap, and the heap
  and the next address are those before.

They hold for every program, body and state.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open Lean
open Lean.Compiler.LCNF
open CertiLean.Runtime (Value Heap)

variable {functions : Name → Option (String × Nat)}

section Stuck

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

/-- Whether a `let` value is a call of a function `f` with `stuck f`. -/
def stuckLet (stuck : Name → Bool) : LetValue .impure → Bool
  | .fap name _ => stuck name
  | _ => false

mutual

/-- `stuckCode stuck jps code`: every path of `code` reaches a `let` of a call of a function `f`
with `stuck f` (`stuckLet`), a jump to a join point of `jps` or `unreachable`, through the stores,
count steps and deletions, every alternative of `cases` and the join points. A join point whose
body passes `stuckCode stuck jps` (`stuckJoin`) is added to `jps`; after any other join point the
code is read with no join point. Join points are compared by the UTF-8 bytes of their names
(`EmitC.Utf8.FVarId.bytesBEq`). -/
def stuckCode (stuck : Name → Bool) : List FVarId → Code .impure → Bool
  | jps, .let declaration next => stuckLet stuck declaration.value || stuckCode stuck jps next
  | _, .fun .. => false
  | jps, .jp declaration next =>
      if stuckJoin stuck jps declaration then stuckCode stuck (declaration.fvarId :: jps) next
      else stuckCode stuck [] next
  | jps, .jmp fvarId _ => jps.contains fvarId
  | jps, .cases cases => stuckCases stuck jps cases
  | _, .return _ => false
  | _, .unreach _ => true
  | jps, .oset _ _ _ next _ => stuckCode stuck jps next
  | jps, .uset _ _ _ next _ => stuckCode stuck jps next
  | jps, .sset _ _ _ _ _ next _ => stuckCode stuck jps next
  | jps, .setTag _ _ next _ => stuckCode stuck jps next
  | jps, .inc _ _ _ _ next _ => stuckCode stuck jps next
  | jps, .dec _ _ _ _ _ next _ => stuckCode stuck jps next
  | jps, .del _ next _ => stuckCode stuck jps next
  termination_by structural _ code => code

/-- `stuckCode stuck jps` of the body of a join point. -/
def stuckJoin (stuck : Name → Bool) (jps : List FVarId) : FunDecl .impure → Bool
  | .mk _ _ _ _ body => stuckCode stuck jps body
  termination_by structural declaration => declaration

/-- `stuckCode stuck jps` of every alternative of a `cases`. -/
def stuckCases (stuck : Name → Bool) (jps : List FVarId) : Cases .impure → Bool
  | .mk _ _ _ alternatives => stuckAlts stuck jps alternatives
  termination_by structural cases => cases

/-- `stuckCode stuck jps` of every alternative of an array. -/
def stuckAlts (stuck : Name → Bool) (jps : List FVarId) : Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => stuckAltList stuck jps alternatives
  termination_by structural alternatives => alternatives

/-- `stuckCode stuck jps` of every alternative of a list. -/
def stuckAltList (stuck : Name → Bool) (jps : List FVarId) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      stuckAlt stuck jps alternative && stuckAltList stuck jps alternatives
  termination_by structural alternatives => alternatives

/-- `stuckCode stuck jps` of the code of an alternative. -/
def stuckAlt (stuck : Name → Bool) (jps : List FVarId) : Alt .impure → Bool
  | .alt _ _ code _ => stuckCode stuck jps code
  | .ctorAlt _ code _ => stuckCode stuck jps code
  | .default code => stuckCode stuck jps code
  termination_by structural alternative => alternative

end

variable {stuck : Name → Bool}

/-- Every alternative of a list that passes `stuckAltList stuck jps` passes `stuckAlt stuck jps`. -/
theorem stuckAltList_mem {jps : List FVarId} :
    ∀ {alternatives : List (Alt .impure)}, stuckAltList stuck jps alternatives = true →
      ∀ alternative ∈ alternatives, stuckAlt stuck jps alternative = true
  | [], _, _, member => nomatch member
  | _ :: alternatives, checked, alternative, member => by
      simp only [stuckAltList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checked.1
      · exact stuckAltList_mem checked.2 alternative member

/-- The alternative that a `cases` with `stuckCode stuck jps` selects has `stuckCode stuck jps`. -/
theorem stuckCode_select {jps : List FVarId} {cases : Cases .impure} {tag : Nat}
    {body : Code .impure} (checked : stuckCode stuck jps (.cases cases) = true)
    (selected : selectAlt? tag cases.alts.toList = some body) : stuckCode stuck jps body = true := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := cases
  simp only [stuckCode, stuckCases, stuckAlts] at checked
  exact selectAlt?_of_forall (Q := fun alternative => stuckAlt stuck jps alternative = true)
    (fun _ _ checked => by simpa only [stuckAlt] using checked)
    (fun _ checked => by simpa only [stuckAlt] using checked)
    (stuckAltList_mem checked) selected

/-- `stuckJoin` is `stuckCode` of the body. -/
theorem stuckJoin_eq {jps : List FVarId} (declaration : FunDecl .impure) :
    stuckJoin stuck jps declaration = stuckCode stuck jps declaration.value := by
  cases declaration
  rfl

/-- `JoinsStuck stuck joins known`: the body of every join point of `known` in `joins` passes
`stuckCode stuck jps` for some `jps` among `known`. -/
def JoinsStuck (stuck : Name → Bool) (joins : JoinEnv) (known : List FVarId) : Prop :=
  ∀ fvarId ∈ known, ∀ declaration, joins fvarId = some declaration →
    ∃ jps, jps ⊆ known ∧ stuckCode stuck jps declaration.value = true

/-- `JoinsStuck` after a join point whose body passes `stuckCode stuck jps` for `jps` among
`known`: the join point joins `known`. -/
theorem JoinsStuck.insert {joins : JoinEnv} {known jps : List FVarId}
    (holds : JoinsStuck stuck joins known) (sub : jps ⊆ known) {declaration : FunDecl .impure}
    (joined : stuckCode stuck jps declaration.value = true) :
    JoinsStuck stuck (joins.insert declaration) (declaration.fvarId :: known) := by
  intro fvarId member other found
  unfold JoinEnv.insert at found
  by_cases same : fvarId = declaration.fvarId
  · subst same
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at found
    subst found
    exact ⟨jps, List.subset_cons_of_subset _ sub, joined⟩
  · simp only [beq_iff_eq, same, ↓reduceIte] at found
    obtain ⟨jps', sub', checked⟩ :=
      holds fvarId ((List.mem_cons.mp member).resolve_left same) other found
    exact ⟨jps', List.subset_cons_of_subset _ sub', checked⟩

/-- No `let` value with `stuckLet stuck` evaluates in a runtime where no call of a function `f`
with `stuck f` has a step. -/
theorem stuckLet_not_eval {rt : RuntimeModel}
    (noCall : ∀ name, stuck name = true → ∀ values state state' result,
      ¬ rt.call name values state state' result)
    {state state' : rt.State} {type : Expr} {value : LetValue .impure} {result : rt.Value}
    (called : stuckLet stuck value = true) (evaluation : EvalLet rt state type value state' result) :
    False := by
  cases evaluation with
  | fullApply _ call =>
      simp only [stuckLet] at called
      exact noCall _ called _ _ _ _ call
  | _ => simp [stuckLet] at called

/-- **No return through a stuck code.** In every runtime `rt` where no call of a function `f`
with `stuck f` has a step, no run of a code with `stuckCode stuck jps`, in a join environment
with `JoinsStuck stuck joins known` for `known` that contains `jps`, returns: each of its paths
reaches such a call, which does not step, a jump to a join point of `jps`, whose body runs in the
same way, or `unreachable`. It holds for every code, state and join environment. -/
theorem stuckCode_not_returned {rt : RuntimeModel}
    (noCall : ∀ name, stuck name = true → ∀ values state state' result,
      ¬ rt.call name values state state' result)
    {joins : JoinEnv} {state : rt.State} {code : Code .impure} {outcome : ExecResult rt}
    (run : Exec rt joins state code outcome) :
    ∀ {known jps : List FVarId}, JoinsStuck stuck joins known → jps ⊆ known →
      stuckCode stuck jps code = true → ∀ value final, outcome ≠ .returned value final := by
  induction run with
  | letStep evaluation _ induction =>
      intro known jps holds sub checked value final
      simp only [stuckCode, Bool.or_eq_true] at checked
      rcases checked with called | rest
      · exact (stuckLet_not_eval noCall called evaluation).elim
      · exact induction holds sub rest value final
  | joinPoint _ induction =>
      intro known jps holds sub checked value final
      simp only [stuckCode] at checked
      split at checked
      · rename_i joined
        rw [stuckJoin_eq] at joined
        exact induction (holds.insert sub joined) (List.cons_subset_cons _ sub) checked value
          final
      · exact induction (known := []) (fun _ member => nomatch member) (List.Subset.refl _)
          checked value final
  | jump found _ _ _ induction =>
      intro known jps holds sub checked value final
      simp only [stuckCode] at checked
      obtain ⟨jps', sub', joined⟩ :=
        holds _ (sub (List.contains_iff_mem.mp checked)) _ found
      exact induction holds sub' joined value final
  | cases _ _ selected _ induction =>
      intro known jps holds sub checked value final
      exact induction holds sub (stuckCode_select checked selected) value final
  | «return» =>
      intro known jps _ _ checked
      simp [stuckCode] at checked
  | unreachable =>
      intro _ _ _ _ _ value final returned
      cases returned
  | objectSet _ _ _ _ induction =>
      intro known jps holds sub checked
      exact induction holds sub (by simpa only [stuckCode] using checked)
  | usizeSet _ _ _ _ induction =>
      intro known jps holds sub checked
      exact induction holds sub (by simpa only [stuckCode] using checked)
  | scalarSet _ _ _ _ induction =>
      intro known jps holds sub checked
      exact induction holds sub (by simpa only [stuckCode] using checked)
  | setTag _ _ _ induction =>
      intro known jps holds sub checked
      exact induction holds sub (by simpa only [stuckCode] using checked)
  | increment _ _ _ induction =>
      intro known jps holds sub checked
      exact induction holds sub (by simpa only [stuckCode] using checked)
  | decrement _ _ _ induction =>
      intro known jps holds sub checked
      exact induction holds sub (by simpa only [stuckCode] using checked)
  | delete _ _ _ induction =>
      intro known jps holds sub checked
      exact induction holds sub (by simpa only [stuckCode] using checked)

end Stuck

section Chain

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- The prefix and the string of a `let` value that calls `strOverride` on two locals. -/
def strArgs? : LetValue .impure → Option (FVarId × FVarId)
  | .fap name ⟨[.fvar prefixId, .fvar textId]⟩ =>
      if name = strOverride then some (prefixId, textId) else none
  | _ => none

/-- Whether a `let` value is the anonymous name: a constructor with no field and the index `0`. -/
def anonymousLet : LetValue .impure → Bool
  | .ctor info _ => info.isScalar && info.cidx == 0
  | _ => false

/-- `strChain names pre params code`: `code` binds `strOverride` of `pre` and the first parameter
of `params`, then of that local and the next parameter, and so on, and returns the last local
(`pre` when `params` is empty); no local that it binds is named after a name of `names`. -/
def strChain (names : List Name) (pre : FVarId) : List (Param .impure) → Code .impure → Bool
  | [], code =>
      match code with
      | .return fvarId => fvarId == pre
      | _ => false
  | param :: params, code =>
      match code with
      | .let declaration next =>
          (match strArgs? declaration.value with
            | some (prefixId, textId) => prefixId == pre && textId == param.fvarId
            | none => false) &&
            decide (declaration.fvarId.name ∉ names) &&
            strChain names declaration.fvarId params next
      | _ => false

/-- `nameChainCheck params code`: the names of `params` are distinct and `code` binds the
anonymous name (`anonymousLet`) to a local named after no parameter, then is `strChain` of the
names of `params`, of that local and of `params`. Names are compared by their UTF-8 bytes. -/
def nameChainCheck (params : List (Param .impure)) : Code .impure → Bool
  | .let declaration next =>
      anonymousLet declaration.value && decide (params.map (·.fvarId.name)).Nodup &&
        decide (declaration.fvarId.name ∉ params.map (·.fvarId.name)) &&
        strChain (params.map (·.fvarId.name)) declaration.fvarId params next
  | _ => false

/-- A call of `strOverride` on a prefix and a string that are ground values in `locals` has the
ground value of `nameStr?` of them. -/
theorem groundLet?_strArgs {refs : Name → Option GroundValue} {value : LetValue .impure}
    {prefixId textId : FVarId} (args_eq : strArgs? value = some (prefixId, textId))
    {locals : List (FVarId × GroundLocal)} {pre : GroundValue} {text : String}
    (preFound : groundLookup locals prefixId = some (.value pre))
    (textFound : groundLookup locals textId = some (.value (.string text))) :
    groundLet? functions refs locals value = (nameStr? pre text).map .value := by
  unfold strArgs? at args_eq
  split at args_eq
  · split at args_eq
    · rename_i same
      cases args_eq
      subst same
      simp [groundLet?, groundArg?, preFound, textFound, groundCall?, nameCall?]
    · cases args_eq
  · cases args_eq

/-- The anonymous name has the ground value `.boxed 0`. -/
theorem groundLet?_anonymous {refs : Name → Option GroundValue} {value : LetValue .impure}
    (anonymous : anonymousLet value = true) (locals : List (FVarId × GroundLocal)) :
    groundLet? functions refs locals value = some (.value (.boxed 0)) := by
  cases value <;> simp only [anonymousLet, Bool.false_eq_true] at anonymous
  simp only [Bool.and_eq_true, beq_iff_eq] at anonymous
  simp [groundLet?, anonymous.1, anonymous.2]

end Chain

/-- The first string of a list for which `nameStrs?` has a ground value, its `nameStr?` and the
`nameStrs?` of the rest. -/
theorem nameStrs?_cons {pre first result : GroundValue} {rest : List GroundValue}
    (built : nameStrs? pre (first :: rest) = some result) :
    ∃ text name, first = .string text ∧ nameStr? pre text = some name ∧
      nameStrs? name rest = some result := by
  cases first with
  | string text =>
      simp only [nameStrs?] at built
      obtain ⟨name, nameBuilt, restBuilt⟩ := Option.bind_eq_some_iff.mp built
      exact ⟨text, name, rfl, nameBuilt, restBuilt⟩
  | _ => simp [nameStrs?] at built

/-- For a function of `mkStrNames`, the ground value of a call is `nameStrs?` from the anonymous
name. -/
theorem nameCall?_of_mkStr {name : Name} (member : name ∈ mkStrNames) {grounds : List GroundValue}
    {ground : GroundValue} (found : nameCall? name grounds = some ground) :
    nameStrs? (.boxed 0) grounds = some ground := by
  have notStr : name ≠ strOverride := fun same => nameOpNames_facts.2.1 (same ▸ member)
  have notNum : name ≠ numOverride := fun same => nameOpNames_facts.2.2.1 (same ▸ member)
  unfold nameCall? at found
  rw [ite_eq_right notStr, ite_eq_right notNum] at found
  split at found
  · exact found
  · cases found

/-- The locals that `bindParams` writes for `params` on top of `acc`: each parameter with the
ground value at its position in `grounds`, the last parameter first. -/
def bindLocals : List (FVarId × GroundLocal) → List (Param .impure) → List GroundValue →
    List (FVarId × GroundLocal)
  | acc, param :: params, ground :: grounds =>
      bindLocals ((param.fvarId, .value ground) :: acc) params grounds
  | acc, _, _ => acc

/-- **The locals of the parameters.** When `bindParams` binds `params` to `values` that are the
ground values `grounds` in `heap` (`SourceFields`), from a state whose locals hold `acc` in `heap`,
the bound state holds `bindLocals acc params grounds` in `heap` and has the heap and the next
address of the state before. It holds for every runtime primitives, parameters and state. -/
theorem bindLocals_holds {primitives : CertiLean.Runtime.Primitives} {heap : Heap}
    {params : List (Param .impure)} :
    ∀ {values : List Value} {grounds : List GroundValue} {acc : List (FVarId × GroundLocal)}
      {state bound : CertiLean.Runtime.State},
      LocalsHold functions heap acc state →
      bindParams (CertiLean.Runtime.model primitives) params values state = some bound →
      SourceFields functions heap values grounds →
        LocalsHold functions heap (bindLocals acc params grounds) bound ∧
          bound.heap = state.heap ∧ bound.next = state.next := by
  induction params with
  | nil =>
      intro values grounds acc state bound holds binding fields
      cases fields with
      | nil =>
          simp only [bindParams] at binding
          cases binding
          exact ⟨holds, rfl, rfl⟩
      | cons => simp [bindParams] at binding
  | cons param params induction =>
      intro values grounds acc state bound holds binding fields
      cases fields with
      | nil => simp [bindParams] at binding
      | cons head tail =>
          simp only [bindParams] at binding
          exact induction (state := state.write param.fvarId _)
            (holds.write param.fvarId (entry := .value _) head) binding tail

/-- A local named after no parameter is looked up in `bindLocals acc params grounds` as in
`acc`. -/
theorem groundLookup_bindLocals_of_not_mem {fvarId : FVarId} :
    ∀ {params : List (Param .impure)} {grounds : List GroundValue}
      {acc : List (FVarId × GroundLocal)},
      fvarId.name ∉ params.map (·.fvarId.name) →
        groundLookup (bindLocals acc params grounds) fvarId = groundLookup acc fvarId
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, _, fresh => by
      rw [List.map_cons, List.mem_cons, not_or] at fresh
      simp only [bindLocals]
      rw [groundLookup_bindLocals_of_not_mem fresh.2]
      simp [groundLookup, fresh.1]

/-- In `bindLocals acc params grounds`, for parameters with distinct names, the parameter at a
position of `params` has the ground value at that position of `grounds`. -/
theorem groundLookup_bindLocals :
    ∀ {params : List (Param .impure)} {grounds : List GroundValue}
      {acc : List (FVarId × GroundLocal)},
      (params.map (·.fvarId.name)).Nodup →
      ∀ {param : Param .impure} {ground : GroundValue}, (param, ground) ∈ params.zip grounds →
        groundLookup (bindLocals acc params grounds) param.fvarId = some (.value ground)
  | [], _, _, _, _, _, member => by simp at member
  | _ :: _, [], _, _, _, _, member => by simp at member
  | _ :: _, _ :: _, _, nodup, _, _, member => by
      rw [List.map_cons, List.nodup_cons] at nodup
      simp only [bindLocals]
      rw [List.zip_cons_cons, List.mem_cons] at member
      rcases member with same | member
      · simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        rw [groundLookup_bindLocals_of_not_mem nodup.1]
        simp [groundLookup]
      · exact groundLookup_bindLocals nodup.2 member

section ChainGround

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- **The ground value of a chain of `Name.str`.** When `strChain names pre params code`, every
parameter of `params` is named after a name of `names` and has, in `locals`, the ground value at
its position in `grounds`, and `pre` has the ground value `preGround`, `groundOf?` reads from
`locals` the ground value `nameStrs? preGround grounds` of `code`. It holds for every body, `refs`
and `functions`. -/
theorem groundOf?_strChain {refs : Name → Option GroundValue} {names : List Name} :
    ∀ {params : List (Param .impure)} {grounds : List GroundValue} {pre : FVarId}
      {code : Code .impure} {locals : List (FVarId × GroundLocal)} {preGround ground : GroundValue},
      strChain names pre params code = true →
      (∀ param ∈ params, param.fvarId.name ∈ names) →
      (∀ param ground, (param, ground) ∈ params.zip grounds →
        groundLookup locals param.fvarId = some (.value ground)) →
      params.length = grounds.length →
      groundLookup locals pre = some (.value preGround) →
      nameStrs? preGround grounds = some ground →
        groundOf? functions refs locals code = some ground
  | [], [], pre, code, locals, preGround, ground, checked, _, _, _, preFound, built => by
      cases code <;> simp only [strChain, Bool.false_eq_true] at checked
      rw [beq_iff_eq] at checked
      subst checked
      simp only [nameStrs?, Option.some.injEq] at built
      subst built
      simp [groundOf?, preFound]
  | param :: params, first :: grounds, pre, code, locals, preGround, ground, checked, named, found,
      length_eq, preFound, built => by
      cases code <;> simp only [strChain, Bool.false_eq_true] at checked
      rename_i declaration next
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨call, fresh⟩, rest⟩ := checked
      obtain ⟨text, name, rfl, nameBuilt, restBuilt⟩ := nameStrs?_cons built
      split at call
      · rename_i prefixId textId args_eq
        simp only [Bool.and_eq_true, beq_iff_eq] at call
        obtain ⟨rfl, rfl⟩ := call
        have letGround := groundLet?_strArgs (functions := functions) (refs := refs) args_eq preFound
          (found param (.string text) (by simp))
        rw [nameBuilt, Option.map_some] at letGround
        have next_eq : groundOf? functions refs ((declaration.fvarId, .value name) :: locals) next =
            some ground := by
          refine groundOf?_strChain rest (fun other member => named other (List.mem_cons_of_mem _ member))
            ?_ (by simpa using length_eq) (by simp [groundLookup]) restBuilt
          intro other otherGround member
          have otherNamed := named other (List.mem_cons_of_mem _ (List.of_mem_zip member).1)
          have different : other.fvarId.name ≠ declaration.fvarId.name :=
            fun same => fresh (same ▸ otherNamed)
          simp only [groundLookup, different, ↓reduceIte]
          exact found other otherGround (by simp [member])
        simp only [groundOf?, letGround, next_eq]
      · cases call
  | [], _ :: _, _, _, _, _, _, _, _, _, length_eq, _, _ => nomatch length_eq
  | _ :: _, [], _, _, _, _, _, _, _, _, length_eq, _, _ => nomatch length_eq

/-- **The ground value of a body of `nameChainCheck`.** For every code with
`nameChainCheck params`, `groundOf?` reads from the locals `bindLocals [] params grounds` of as
many ground values as parameters the ground value `nameStrs? (.boxed 0) grounds`. It holds for
every body, `refs` and `functions`. -/
theorem groundOf?_nameChain {refs : Name → Option GroundValue} {params : List (Param .impure)}
    {code : Code .impure} (checked : nameChainCheck params code = true)
    {grounds : List GroundValue} {ground : GroundValue} (length_eq : params.length = grounds.length)
    (built : nameStrs? (.boxed 0) grounds = some ground) :
    groundOf? functions refs (bindLocals [] params grounds) code = some ground := by
  cases code <;> simp only [nameChainCheck, Bool.false_eq_true] at checked
  rename_i declaration next
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨anonymous, nodup⟩, fresh⟩, chain⟩ := checked
  have next_eq : groundOf? functions refs
      ((declaration.fvarId, .value (.boxed 0)) :: bindLocals [] params grounds) next =
        some ground := by
    refine groundOf?_strChain chain (fun _ member => List.mem_map_of_mem member) ?_ length_eq
      (by simp [groundLookup]) built
    intro param paramGround member
    have paramIn : param.fvarId.name ∈ params.map (·.fvarId.name) :=
      List.mem_map_of_mem (List.of_mem_zip member).1
    have different : param.fvarId.name ≠ declaration.fvarId.name :=
      fun same => fresh (same ▸ paramIn)
    simp only [groundLookup, different, ↓reduceIte]
    exact groundLookup_bindLocals nodup member
  simp only [groundOf?, groundLet?_anonymous (functions := functions) (refs := refs) anonymous,
    next_eq]

end ChainGround

end CertiLean.EmitC.ToClight
