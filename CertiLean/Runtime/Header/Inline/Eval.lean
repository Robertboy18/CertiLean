/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Steps

/-!
# A checker for the bodies of `static inline` header functions

`lean.h` defines most of its scalar operations as `static inline` C functions whose body is one
`return` of an expression, sometimes after a conditional that SimplExpr turns into an
`if`/`else` storing a temporary. In our Clight model such a body is plain Clight, so its result
can be computed rather than assumed. This module gives that computation for every Clight model
`model` (`ClightSemantics.Model`) and proves it sound for the small-step semantics.

* `evalExpr? model var temps memory e`: the value of the expression `e` when it uses only
  constants, variables (read through `var`), temporaries, unary and binary operations, casts,
  `sizeof` and `_Alignof` of a type (the size and alignment of `model`), computed with the
  operations of `model`; `none` on every other form.
* `execStmt? model var returnType memory s temps`: the outcome of the statement `s` when it uses
  only `skip`, `setTemp`, `sequence`, `ifThenElse` and `return` of an expression: the
  temporaries after `s`, or the value it returns, already cast to `returnType`.
* `evalExpr?_sound`: a `some` value of `evalExpr?` is a value of `EvalExpr`, when every
  variable value of `var` is a value of `EvalExpr`.
* `execStmt?_sound`: a `some` outcome of `execStmt?` is reached by `Steps` from the statement
  under every continuation: the `skip` state with the new temporaries, or the returning state
  after the locals are freed.
* `steps_of_execStmt?`: the call of an internal function whose body has the outcome
  `.returned v` returns `v` to the call continuation of its continuation.

Both functions are structural on the syntax and use the model's own operations, so on the
concrete model (`Concrete.clightModel`) they reduce by `simp` or by the kernel. Nothing here is
specific to `lean.h`; `Header.Inline.Concrete` instantiates it at the concrete model and the
Clight1 entry, and `Header.Inline.UInt` applies it to the transcribed header functions.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics

variable (model : Model)

/-- The value of a Clight expression built from constants, variables, temporaries, unary and
binary operations, casts, `sizeof` and `_Alignof`: a variable `x` of type `t` reads `var x t`, a
temporary reads `temps`, the operations are those of `model` at `memory`, and `sizeof(t)`
(`_Alignof(t)`) is the value `model.sizeValue (model.sizeOf t)` (`model.alignValue
(model.alignOf t)`) of `EvalExpr.sizeOf` (`EvalExpr.alignOf`). Every other form is `none`. -/
def evalExpr? (var : Clight.Ident → Clight.CType → Option model.Value)
    (temps : TempEnvironment model) (memory : model.Memory) : Clight.Expr → Option model.Value
  | .constInt bits _ => some (model.intValue bits)
  | .constFloat bits _ => some (model.floatValue bits)
  | .constSingle bits _ => some (model.singleValue bits)
  | .constLong bits _ => some (model.longValue bits)
  | .variable x type => var x type
  | .tempVariable x _ => temps x
  | .unary operation value _ =>
    (evalExpr? var temps memory value).bind fun v => model.unary operation v value.typeOf memory
  | .binary operation left right _ =>
    match evalExpr? var temps memory left, evalExpr? var temps memory right with
    | some a, some b => model.binary operation a left.typeOf b right.typeOf memory
    | _, _ => none
  | .cast value type =>
    (evalExpr? var temps memory value).bind fun v => model.cast v value.typeOf type memory
  | .sizeOf measured _ => some (model.sizeValue (model.sizeOf measured))
  | .alignOf measured _ => some (model.alignValue (model.alignOf measured))
  | .dereference .. | .addressOf .. | .field .. => none

/-- The outcome of a statement of the checked fragment: the temporaries after it completes
normally, or the value it returns. -/
inductive Outcome where
  | normal (temps : TempEnvironment model)
  | returned (value : model.Value)

/-- The outcome of a statement built from `skip`, `setTemp`, `sequence`, `ifThenElse` and
`return` of an expression, from the temporaries `temps`, with the variables read through `var`
and the memory `memory` unchanged: a returned value is cast to `returnType`, as the `return`
step does. Every other form is `none`. -/
def execStmt? (var : Clight.Ident → Clight.CType → Option model.Value)
    (returnType : Clight.CType) (memory : model.Memory) :
    Clight.Statement → TempEnvironment model → Option (Outcome model)
  | .skip, temps => some (.normal temps)
  | .setTemp x value, temps =>
    (evalExpr? model var temps memory value).map fun v => .normal (temps.set x v)
  | .sequence first second, temps =>
    match execStmt? var returnType memory first temps with
    | some (.normal temps') => execStmt? var returnType memory second temps'
    | some (.returned v) => some (.returned v)
    | none => none
  | .ifThenElse condition thenBranch elseBranch, temps =>
    match evalExpr? model var temps memory condition with
    | some v =>
      match model.boolValue v condition.typeOf memory with
      | some true => execStmt? var returnType memory thenBranch temps
      | some false => execStmt? var returnType memory elseBranch temps
      | none => none
    | none => none
  | .return (some value), temps =>
    (evalExpr? model var temps memory value).bind fun v =>
      (model.cast v value.typeOf returnType memory).map .returned
  | .assign .., _ | .call .., _ | .builtin .., _ | .loop .., _ | .break, _ | .continue, _
  | .return none, _ | .switch .., _ | .label .., _ | .goto .., _ => none
termination_by structural statement => statement

variable {model}

/-- A `some` value of `evalExpr?` is a value of the expression in `EvalExpr`, when every value
`var` gives a variable is its value in `EvalExpr`. -/
theorem evalExpr?_sound {var : Clight.Ident → Clight.CType → Option model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model} {memory : model.Memory}
    (hvar : ∀ x type v, var x type = some v →
      EvalExpr model locals temps memory (.variable x type) v) :
    ∀ {e : Clight.Expr} {v : model.Value}, evalExpr? model var temps memory e = some v →
      EvalExpr model locals temps memory e v := by
  intro e
  induction e with
  | constInt => intro v h; cases h; exact .constInt
  | constFloat => intro v h; cases h; exact .constFloat
  | constSingle => intro v h; cases h; exact .constSingle
  | constLong => intro v h; cases h; exact .constLong
  | «variable» x type => intro v h; exact hvar x type v h
  | tempVariable x type => intro v h; exact .temp h
  | unary operation value type ih =>
    intro v h
    simp only [evalExpr?, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hop⟩ := h
    exact .unary (ih ha) hop
  | binary operation left right type ihl ihr =>
    intro v h
    simp only [evalExpr?] at h
    split at h
    · next a b hl hr => exact .binary (ihl hl) (ihr hr) h
    · cases h
  | cast value type ih =>
    intro v h
    simp only [evalExpr?, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hcast⟩ := h
    exact .cast (ih ha) hcast
  | sizeOf => intro v h; cases h; exact .sizeOf
  | alignOf => intro v h; cases h; exact .alignOf
  | dereference | addressOf | field => intro v h; cases h

/-- What a statement outcome promises from the state `start`, under the continuation `k` of the
function `function` with locals `locals` and memory `memory`: for `.normal temps'`, steps to the
`skip` state with the temporaries `temps'`; for `.returned v`, for every memory after freeing the
locals, steps to the state returning `v` to the call continuation of `k`. -/
def Reaches (entry : FunctionEntry model) (function : Clight.Function)
    (locals : LocalEnvironment model) (memory : model.Memory) (k : Continuation model)
    (start : State model) : Outcome model → Prop
  | .normal temps' =>
    ∃ traces, Steps model entry start traces (.executing function .skip k locals temps' memory)
  | .returned v =>
    ∀ memory', model.freeLocals (model.blocksOfLocals locals) memory memory' →
      ∃ traces, Steps model entry start traces (.returning v k.callContinuation memory')

/-- `Reaches` is preserved by prepending steps. -/
theorem Reaches.prepend {entry : FunctionEntry model} {function : Clight.Function}
    {locals : LocalEnvironment model} {memory : model.Memory} {k : Continuation model}
    {start middle : State model} {traces : List model.Trace} {o : Outcome model}
    (pre : Steps model entry start traces middle)
    (h : Reaches entry function locals memory k middle o) :
    Reaches entry function locals memory k start o := by
  cases o with
  | normal temps' =>
    obtain ⟨tr, steps⟩ := h
    exact ⟨_, pre.trans steps⟩
  | returned v =>
    intro memory' hfree
    obtain ⟨tr, steps⟩ := h memory' hfree
    exact ⟨_, pre.trans steps⟩

/-- A `some` outcome of `execStmt?` from the temporaries `temps` is reached (`Reaches`) from the
statement in the function `function`, under every continuation `k`, when `var` reads the
variables of `locals` in `memory` for all temporaries. -/
theorem execStmt?_sound {entry : FunctionEntry model} {function : Clight.Function}
    {var : Clight.Ident → Clight.CType → Option model.Value}
    {locals : LocalEnvironment model} {memory : model.Memory}
    (hvar : ∀ temps x type v, var x type = some v →
      EvalExpr model locals temps memory (.variable x type) v) :
    ∀ (s : Clight.Statement) (temps : TempEnvironment model) (k : Continuation model)
      (o : Outcome model),
      execStmt? model var function.returnType memory s temps = some o →
        Reaches entry function locals memory k (.executing function s k locals temps memory) o
  | .skip, temps, k, o, h => by
    simp only [execStmt?, Option.some.injEq] at h
    subst h
    exact ⟨[], .refl _⟩
  | .setTemp x value, temps, k, o, h => by
    simp only [execStmt?, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨_, .single (.setTemp (evalExpr?_sound (hvar temps) hv))⟩
  | .sequence first second, temps, k, o, h => by
    simp only [execStmt?] at h
    split at h
    · next temps' hfirst =>
      have ih₁ := execStmt?_sound (entry := entry) hvar first temps (.sequence second k) _ hfirst
      have ih₂ := execStmt?_sound (entry := entry) hvar second temps' k o h
      obtain ⟨tr, steps⟩ := ih₁
      exact Reaches.prepend (.cons .sequence (steps.trans (.single .skipSequence))) ih₂
    · next v hfirst =>
      cases h
      have ih₁ := execStmt?_sound (entry := entry) hvar first temps (.sequence second k) _ hfirst
      intro memory' hfree
      obtain ⟨tr, steps⟩ := ih₁ memory' hfree
      exact ⟨_, .cons .sequence steps⟩
    · cases h
  | .ifThenElse condition thenBranch elseBranch, temps, k, o, h => by
    simp only [execStmt?] at h
    split at h
    · next v hv =>
      have heval := evalExpr?_sound (hvar temps) hv
      split at h
      · next hbool =>
        exact Reaches.prepend (.single (.ifThenElse heval hbool))
          (execStmt?_sound (entry := entry) hvar thenBranch temps k o h)
      · next hbool =>
        exact Reaches.prepend (.single (.ifThenElse heval hbool))
          (execStmt?_sound (entry := entry) hvar elseBranch temps k o h)
      · cases h
    · cases h
  | .return (some value), temps, k, o, h => by
    simp only [execStmt?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, converted, hcast, rfl⟩ := h
    intro memory' hfree
    exact ⟨_, .single (.returnSome (evalExpr?_sound (hvar temps) hv) hcast hfree)⟩
  | .assign .., _, _, _, h | .call .., _, _, _, h | .builtin .., _, _, _, h
  | .loop .., _, _, _, h | .break, _, _, _, h | .continue, _, _, _, h
  | .return none, _, _, _, h | .switch .., _, _, _, h | .label .., _, _, _, h
  | .goto .., _, _, _, h => by simp [execStmt?] at h

/-- The call of an internal function `function` on `arguments`, entered by `entry` into the
locals `locals`, the temporaries `temps` and the memory `memory`, returns `v` to the call
continuation of every continuation, when its body has the outcome `.returned v` (`execStmt?`),
`var` reads the variables of `locals` in `memory`, and freeing the locals gives `memory'`. -/
theorem steps_of_execStmt? {entry : FunctionEntry model} {function : Clight.Function}
    {arguments : List model.Value} {initialMemory memory memory' : model.Memory}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {var : Clight.Ident → Clight.CType → Option model.Value} {v : model.Value}
    (hentry : entry function arguments initialMemory locals temps memory)
    (hvar : ∀ temps x type v, var x type = some v →
      EvalExpr model locals temps memory (.variable x type) v)
    (hbody : execStmt? model var function.returnType memory function.body temps =
      some (.returned v))
    (hfree : model.freeLocals (model.blocksOfLocals locals) memory memory')
    (continuation : Continuation model) :
    ∃ traces, Steps model entry
      (.calling (.internal function) arguments continuation initialMemory) traces
      (.returning v continuation.callContinuation memory') := by
  obtain ⟨traces, steps⟩ :=
    execStmt?_sound (entry := entry) hvar function.body temps continuation _ hbody memory' hfree
  exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ hentry steps⟩

end CertiLean.Runtime.Header.Inline
