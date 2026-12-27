/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.CallSite

/-!
# Bodies that loop back to their start

`EmitC` lowers a self tail call `f b` in the body of `f` as the assignments of the arguments `b`
to the parameters they differ from, then `goto _start`, where `_start` labels the code of the body
(`EmitC.Direct.Body.emitTailCall`). A derivation of `CallsReturn` from that label (`target`, with
the statements `after` that follow it) at the arguments `a` reaches the `goto` with a reader of the
variables that reads the arguments `b` at the parameters, and needs the same derivation at `b`:
this module proves it by well-founded induction on the arguments, for every function, label,
relation and reader.

* `ReaderExtends var var'`: every value `var` reads, `var'` reads too.
  `evalExpr?_mono`, `evalArgs?_mono`, `execStmt?_mono`: the evaluations of `var` are those of every
  reader that extends it; `setVariable_mono`, `setDeclaredVariable_mono`: an assignment keeps the
  extension; `CallsReturn.mono`: a derivation of `CallsReturn` holds at every reader that extends
  its reader.
* `ReadsArguments var parameters values`: `var` reads each value at its parameter;
  `ReadsArguments.get`: then `var` reads every value at its parameter (`ParameterValueMember`).
* `CallsReturn.loop`: the statement `target` followed by `after` returns `returned a` from every
  reader that reads the arguments `arguments a` at the parameters, for every `a`, when it does so
  from the reader `reader a` (whose values are those arguments) under the hypothesis that it does
  so at every `b` below `a` in a well-founded relation (the induction hypothesis that the `goto`
  takes).
* `computes_of_callsReturn_loop`: then the call on `arguments a` `Computes` `returned a`, for every
  `a`, when the body returns from the label (`entry`).
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Every value that the reader `var` reads at `x` and `t`, the reader `var'` reads too. -/
def ReaderExtends {V : Type} (var var' : Clight.Ident → Clight.CType → Option V) : Prop :=
  ∀ {x t u}, var x t = some u → var' x t = some u

variable {model : Model}

/-- A value of `evalExpr?` at the reader `var` is its value at every reader that extends `var`. -/
theorem evalExpr?_mono {var var' : Clight.Ident → Clight.CType → Option model.Value}
    (extends_ : ReaderExtends var var') {temps : TempEnvironment model} {memory : model.Memory} :
    ∀ {e : Clight.Expr} {v : model.Value}, evalExpr? model var temps memory e = some v →
      evalExpr? model var' temps memory e = some v := by
  intro e
  induction e with
  | «variable» x type => intro v h; exact extends_ h
  | unary operation value type ih =>
    intro v h
    simp only [evalExpr?, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hop⟩ := h
    exact ⟨a, ih ha, hop⟩
  | binary operation left right type ihl ihr =>
    intro v h
    simp only [evalExpr?] at h ⊢
    split at h
    · next a b hl hr => rw [ihl hl, ihr hr]; exact h
    · cases h
  | cast value type ih =>
    intro v h
    simp only [evalExpr?, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hcast⟩ := h
    exact ⟨a, ih ha, hcast⟩
  | constInt | constFloat | constSingle | constLong | tempVariable | dereference | addressOf
  | field | sizeOf | alignOf => intro v h; exact h

/-- A value list of `evalArgs?` at the reader `var` is its value list at every reader that extends
`var`. -/
theorem evalArgs?_mono {var var' : Clight.Ident → Clight.CType → Option model.Value}
    (extends_ : ReaderExtends var var') {temps : TempEnvironment model} {memory : model.Memory} :
    ∀ {args : List Clight.Expr} {types : List Clight.CType} {vs : List model.Value},
      evalArgs? model var temps memory args types = some vs →
        evalArgs? model var' temps memory args types = some vs
  | [], [], _, h => h
  | e :: es, t :: ts, vs, h => by
    simp only [evalArgs?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨v, hv, c, hc, rest, hrest, rfl⟩ := h
    exact ⟨v, evalExpr?_mono extends_ hv, c, hc, rest, evalArgs?_mono extends_ hrest, rfl⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [evalArgs?] at h

/-- An outcome of `execStmt?` at the reader `var` is its outcome at every reader that extends
`var`. -/
theorem execStmt?_mono {var var' : Clight.Ident → Clight.CType → Option model.Value}
    (extends_ : ReaderExtends var var') {returnType : Clight.CType} {memory : model.Memory} :
    ∀ (statement : Clight.Statement) (temps : TempEnvironment model) {outcome : Outcome model},
      execStmt? model var returnType memory statement temps = some outcome →
        execStmt? model var' returnType memory statement temps = some outcome
  | .skip, _, _, h => h
  | .setTemp x value, temps, _, h => by
    simp only [execStmt?, Option.map_eq_some_iff] at h ⊢
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨v, evalExpr?_mono extends_ hv, rfl⟩
  | .sequence first second, temps, _, h => by
    simp only [execStmt?] at h ⊢
    split at h
    · next temps' hfirst =>
      rw [execStmt?_mono extends_ first temps hfirst]
      exact execStmt?_mono extends_ second temps' h
    · next v hfirst => rw [execStmt?_mono extends_ first temps hfirst]; exact h
    · cases h
  | .ifThenElse condition thenBranch elseBranch, temps, _, h => by
    simp only [execStmt?] at h ⊢
    split at h
    · next v hcondition =>
      rw [evalExpr?_mono extends_ hcondition]
      split at h
      · next hbool => simp only [hbool]; exact execStmt?_mono extends_ thenBranch temps h
      · next hbool => simp only [hbool]; exact execStmt?_mono extends_ elseBranch temps h
      · cases h
    · cases h
  | .return (some value), temps, _, h => by
    simp only [execStmt?, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, hcast⟩ := h
    exact ⟨v, evalExpr?_mono extends_ hv, hcast⟩
  | .assign .., _, _, h | .call .., _, _, h | .builtin .., _, _, h | .loop .., _, _, h
  | .break, _, _, h | .continue, _, _, h | .return none, _, _, h | .switch .., _, _, h
  | .label .., _, _, h | .goto .., _, _, h => by simp [execStmt?] at h
termination_by structural statement => statement

/-- The assignment of `v` to `x` at `t` keeps the extension of readers (`setVariable`). -/
theorem setVariable_mono {V : Type} {var var' : Clight.Ident → Clight.CType → Option V}
    (extends_ : ReaderExtends var var') (x : Clight.Ident) (t : Clight.CType) (v : V) :
    ReaderExtends (setVariable var x t v) (setVariable var' x t v) := by
  intro y s u h
  simp only [setVariable] at h ⊢
  split
  · next hy => simpa [hy] using h
  · next hy => simp only [hy, ite_false] at h; exact extends_ h

/-- The assignment of `v` to `x` at `t` keeps the extension of readers (`setDeclaredVariable`). -/
theorem setDeclaredVariable_mono {V : Type} {var var' : Clight.Ident → Clight.CType → Option V}
    (extends_ : ReaderExtends var var') (x : Clight.Ident) (t : Clight.CType) (v : V) :
    ReaderExtends (setDeclaredVariable var x t v) (setDeclaredVariable var' x t v) := by
  intro y s u h
  simp only [setDeclaredVariable] at h ⊢
  split
  · next hy => simpa [hy] using h
  · next hy => simp only [hy, ite_false] at h; exact extends_ h

/-- **A derivation at every larger reader.** A statement that `CallsReturn` `w` from the reader
`var` does so from every reader `var'` that extends `var`: the premises read variables only through
`evalExpr?`, `evalArgs?` and `execStmt?`, and the assignments keep the extension. -/
theorem CallsReturn.mono {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {statement : Clight.Statement} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)} {w : (clightModel program runtime).Value}
    (h : CallsReturn program runtime function var statement pending temps w) :
    ∀ {var' : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value},
      ReaderExtends var var' → CallsReturn program runtime function var' statement pending temps w := by
  induction h with
  | tail h => intro var' e; exact .tail fun memory => execStmt?_mono e _ _ (h memory)
  | setTemp hvalue _ ih =>
    intro var' e; exact .setTemp (fun memory => evalExpr?_mono e (hvalue memory)) (ih e)
  | call target hargs hcallee _ ih =>
    intro var' e
    exact .call target (fun memory => evalArgs?_mono e (hargs memory)) hcallee (ih e)
  | external target hargs hcall _ ih =>
    intro var' e
    exact .external target (fun memory => evalArgs?_mono e (hargs memory)) hcall (ih e)
  | next _ ih => intro var' e; exact .next (ih e)
  | sequence _ ih => intro var' e; exact .sequence (ih e)
  | label _ ih => intro var' e; exact .label (ih e)
  | assign hlocal byValue hvalue hcast _ ih =>
    intro var' e
    exact .assign hlocal byValue (fun memory => evalExpr?_mono e (hvalue memory)) hcast
      (ih (setVariable_mono e _ _ _))
  | assignDeclared hlocal byValue hvalue hcast _ ih =>
    intro var' e
    exact .assignDeclared hlocal byValue (fun memory => evalExpr?_mono e (hvalue memory)) hcast
      (ih (setDeclaredVariable_mono e _ _ _))
  | ifThenElse hcondition hbool _ ih =>
    intro var' e
    exact .ifThenElse (fun memory => evalExpr?_mono e (hcondition memory)) hbool (ih e)
  | switch hdiscriminant hargument _ ih =>
    intro var' e
    exact .switch (fun memory => evalExpr?_mono e (hdiscriminant memory)) hargument (ih e)
  | goto hfind _ ih => intro var' e; exact .goto hfind (ih e)

/-- The reader `var` reads each value of `values` at its parameter in `parameters` (by position;
nothing is asked past the end of the shorter list). -/
def ReadsArguments {V : Type} (var : Clight.Ident → Clight.CType → Option V) :
    List (Clight.Ident × Clight.CType) → List V → Prop
  | (x, t) :: parameters, v :: values => var x t = some v ∧ ReadsArguments var parameters values
  | _, _ => True

/-- A reader that reads the arguments at the parameters (`ReadsArguments`) reads every argument
of a parameter (`ParameterValueMember`). -/
theorem ReadsArguments.get {var : Clight.Ident → Clight.CType → Option model.Value}
    {x : Clight.Ident} {t : Clight.CType} {u : model.Value} :
    ∀ {parameters : List (Clight.Ident × Clight.CType)} {values : List model.Value},
      ReadsArguments var parameters values → ParameterValueMember x t u parameters values →
        var x t = some u
  | _, _, h, .head _ _ => h.1
  | _, _, h, .tail _ _ _ member => ReadsArguments.get h.2 member

/-- **The loop from a label.** Let `relation` be well-founded on `α`, and let the values of each
reader `reader a` be arguments of the parameters at `arguments a`. If, for every `a`, the statement
`target` followed by `after` returns `returned a` from `reader a`, under the hypothesis that for
every `b` with `relation b a` it returns `returned b` from every reader that reads `arguments b`
at the parameters (and from every temporaries), then for every `a` it returns `returned a` from
every reader that reads `arguments a` at the parameters. -/
theorem CallsReturn.loop {α : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    (arguments : α → List (clightModel program runtime).Value)
    (returned : α → (clightModel program runtime).Value)
    (reader : α → Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    {relation : α → α → Prop} (wf : WellFounded relation)
    (target : Clight.Statement) (after : List Clight.Statement)
    (reads : ∀ a {x t u}, reader a x t = some u →
      ParameterValueMember x t u function.parameters (arguments a))
    (step : ∀ a, (∀ b, relation b a → ∀ var, ReadsArguments var function.parameters (arguments b) →
        ∀ temps, CallsReturn program runtime function var target after temps (returned b)) →
      ∀ temps, CallsReturn program runtime function (reader a) target after temps (returned a)) :
    ∀ a var, ReadsArguments var function.parameters (arguments a) →
      ∀ temps, CallsReturn program runtime function var target after temps (returned a) := by
  intro a
  refine wf.induction (C := fun a => ∀ var, ReadsArguments var function.parameters (arguments a) →
    ∀ temps, CallsReturn program runtime function var target after temps (returned a)) a ?_
  intro a ih var hreads temps
  exact (step a ih temps).mono fun h => hreads.get (reads a h)

/-- **Functions that loop back to their start.** Let the parameter and local variable names of
`function` be duplicate-free, its parameters have by-value types and be as many as each
`arguments a`, each `arguments a` be canonical for the parameter types, `relation` be well-founded
and the values of each reader `reader a` be arguments of the parameters at `arguments a`. Let the
body return `returned a` from `reader a` whenever the statement `target` followed by `after` does
so from every reader that reads `arguments a` at the parameters (`entry`: the path from the start
of the body to the label of `target`), and let `target` followed by `after` return `returned a`
from `reader a` under the hypothesis that it returns `returned b` at every `b` with
`relation b a` (`step`: the derivation of one pass, whose `goto` back to the label takes the
hypothesis). Then the call of `function` on `arguments a` `Computes` `returned a`, for every `a`. -/
theorem computes_of_callsReturn_loop {α : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    (arguments : α → List (clightModel program runtime).Value)
    (returned : α → (clightModel program runtime).Value)
    (reader : α → Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    {relation : α → α → Prop} (wf : WellFounded relation)
    (target : Clight.Statement) (after : List Clight.Statement)
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : ∀ a, function.parameters.length = (arguments a).length)
    (casted : ∀ a, ParametersCasted (clightModel program runtime) function.parameters (arguments a))
    (reads : ∀ a {x t u}, reader a x t = some u →
      ParameterValueMember x t u function.parameters (arguments a))
    (entry : ∀ a, (∀ var, ReadsArguments var function.parameters (arguments a) →
        ∀ temps, CallsReturn program runtime function var target after temps (returned a)) →
      ∀ temps, CallsReturn program runtime function (reader a) function.body [] temps (returned a))
    (step : ∀ a, (∀ b, relation b a → ∀ var, ReadsArguments var function.parameters (arguments b) →
        ∀ temps, CallsReturn program runtime function var target after temps (returned b)) →
      ∀ temps, CallsReturn program runtime function (reader a) target after temps (returned a)) :
    ∀ a, Computes program runtime function (arguments a) (returned a) := fun a =>
  computes_of_callsReturn_reader namesNodup byValue (length_eq a) (casted a) (reads a)
    (entry a (CallsReturn.loop arguments returned reader wf target after reads step a))

end CertiLean.Runtime.Header.Inline
