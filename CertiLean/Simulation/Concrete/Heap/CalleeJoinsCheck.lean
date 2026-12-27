/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.CalleeJoins
public import CertiLean.Simulation.Concrete.Jump.Calls
public import CertiLean.Simulation.Concrete.Jump.Check

import all Lean.Compiler.LCNF.Basic

/-!
# The Boolean check of callee bodies with join points

`CalleeJoinsReady.check step directContext counted code` is the Boolean check of
`CalleeJoinsReady` under the empty join environment, which the kernel evaluates in one pass over
the code: it takes `return` and `unreach` where no join is declared before them, jumps to the
declared joins, join declarations whose variables no enclosing join binds, `let`s of scalar literals
and `let`s that `step` accepts, nonpersistent increments by at most `LEAN_RC_INC_MAX` at
`counted = true`, and `cases` on a `UInt8` local that the emitter lowers to an `if`. The index
`free` of a join body is `CalleeJoinsReady.spineFree` of the body: no join declaration follows the
`let`s and increments that start it.

* `CalleeJoinsReady.ofCallStep`: a call `let` with `JoinCallStep` before a ready code is ready
  (`call` for a module function, `externCall` for a modeled extern; neither is a self tail call,
  `isTailCall_let_fap`).
* `CalleeJoinsReady.checkAt_sound`: a code that `checkAt step directContext counted free joins`
  accepts is `CalleeJoinsReady` at `free` under the join environment of `joins`
  (`JoinEnv.ofList`), when every `let` that `step` accepts has `JoinCallStep`, as every `let` that
  `JoinCallStep.check` accepts has (`JoinCallStep.check_sound`).
* `CalleeJoinsReady.of_check`: a code that `check` accepts is `CalleeJoinsReady` under the empty
  join environment at `free = spineFree code`.

They hold for every program, primitive set, module, function map, emitter context, Clight
function, `let` check and code.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge

namespace CalleeJoinsReady

/-- `spineFree code`: no join declaration follows the `let`s and increments that start `code`. -/
def spineFree : Code .impure → Bool
  | .jp _ _ => false
  | .let _ next => spineFree next
  | .inc _ _ _ _ next => spineFree next
  | _ => true

mutual

/-- `checkAt step directContext counted free joins code`: the Boolean check of `CalleeJoinsReady`
at `free` under the join declarations `joins`, the innermost first. It accepts `return` and
`unreach` at `free = true`, a jump to a join of `joins`, at `free = false` a join declaration
whose variable no join of `joins` binds, whose body is checked at its `spineFree` and whose
continuation is checked at `free = false` under the extended joins, a `let` of a scalar literal
(`JoinBodyReady.scalarLiteralValue`) or one that `step` accepts before checked code, at
`counted = true` a nonpersistent increment by at most `0x10000` before checked code, and a
`cases` on a `UInt8` local (`JoinBodyReady.byteCheck`) that the emitter lowers to an `if`
(`caseAlternativesUseSwitch`), whose arms are checked at `free = true`. -/
def checkAt (step : LetDecl .impure → Bool) (directContext : Direct.Context) (counted : Bool)
    (free : Bool) (joins : List (FunDecl .impure)) : Code .impure → Bool
  | .return _ => free
  | .unreach _ => free
  | .jmp fvarId _ => (JoinEnv.ofList joins fvarId).isSome
  | .jp ⟨fvarId, binderName, params, type, value⟩ next =>
      !free && (JoinEnv.ofList joins fvarId).isNone &&
        checkAt step directContext counted (spineFree value) joins value &&
        checkAt step directContext counted false
          (⟨fvarId, binderName, params, type, value⟩ :: joins) next
  | .let declaration next =>
      (JoinBodyReady.scalarLiteralValue declaration.value || step declaration) &&
        checkAt step directContext counted free joins next
  | .inc _ count _ persistent next =>
      counted && !persistent && decide (count ≤ 0x10000) &&
        checkAt step directContext counted free joins next
  | .cases ⟨_, _, discriminant, ⟨alternatives⟩⟩ =>
      JoinBodyReady.byteCheck directContext discriminant &&
        !caseAlternativesUseSwitch alternatives &&
        checkAltsAt step directContext counted joins alternatives
  | _ => false

/-- `checkAltsAt step directContext counted joins alternatives`: every alternative is checked by
`checkAt` at `free = true`. -/
def checkAltsAt (step : LetDecl .impure → Bool) (directContext : Direct.Context) (counted : Bool)
    (joins : List (FunDecl .impure)) : List (Alt .impure) → Bool
  | [] => true
  | .alt _ _ code _ :: alternatives =>
      checkAt step directContext counted true joins code &&
        checkAltsAt step directContext counted joins alternatives
  | .ctorAlt _ code _ :: alternatives =>
      checkAt step directContext counted true joins code &&
        checkAltsAt step directContext counted joins alternatives
  | .default code :: alternatives =>
      checkAt step directContext counted true joins code &&
        checkAltsAt step directContext counted joins alternatives

end

/-- `check step directContext counted code`: `checkAt` at `free = spineFree code` under no join
declaration. -/
def check (step : LetDecl .impure → Bool) (directContext : Direct.Context) (counted : Bool)
    (code : Code .impure) : Bool :=
  checkAt step directContext counted (spineFree code) [] code

variable {program : CheckedProgram} {primitives : Runtime.Primitives} {P : List (Decl .impure)}
  {functions : Name → Option Clight.Function} {directContext : Direct.Context}
  {function : Clight.Function} {counted : Bool}

/-- A call `let` with `JoinCallStep` before a code that is ready at `free` is ready at `free`: an
ordinary call is `call`, a call of a modeled extern `externCall`, and neither is a self tail call,
as the callee is not the current function (`isTailCall_let_fap`). -/
theorem ofCallStep {free : Bool} {env : JoinEnv} {declaration : LetDecl .impure}
    {next : Code .impure}
    (step : JoinCallStep program primitives directContext function functions P declaration)
    (nextReady :
      CalleeJoinsReady program primitives P functions directContext function counted free env
        next) :
    CalleeJoinsReady program primitives P functions directContext function counted free env
      (.let declaration next) := by
  cases step with
  | ordinary call notCurrent parameterTypes variables resultType =>
      exact .call call (isTailCall_let_fap call.value_eq notCurrent) parameterTypes variables
        resultType nextReady
  | extern call notCurrent parameterTypes variables externCalls resultType =>
      exact .externCall call (isTailCall_let_fap call.value_eq notCurrent) parameterTypes
        variables externCalls resultType nextReady

mutual

/-- **Soundness of `checkAt`.** A code that `checkAt step directContext counted free joins`
accepts is `CalleeJoinsReady` at `free` under the join environment of `joins`, when every `let`
that `step` accepts has `JoinCallStep` (`stepSound`). -/
theorem checkAt_sound {step : LetDecl .impure → Bool}
    (stepSound : ∀ declaration, step declaration = true →
      JoinCallStep program primitives directContext function functions P declaration) :
    ∀ (free : Bool) (joins : List (FunDecl .impure)) (code : Code .impure),
      checkAt step directContext counted free joins code = true →
        CalleeJoinsReady program primitives P functions directContext function counted free
          (JoinEnv.ofList joins) code
  | _, _, .return fvarId, checked => by
      simp only [checkAt] at checked
      subst checked
      exact .return fvarId
  | _, _, .unreach type, checked => by
      simp only [checkAt] at checked
      subst checked
      exact .unreachable type
  | _, _, .jmp fvarId arguments, checked => by
      simp only [checkAt] at checked
      obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp checked
      exact .jmp arguments found
  | _, joins, .jp ⟨fvarId, binderName, params, type, value⟩ next, checked => by
      simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true'] at checked
      obtain ⟨⟨⟨notFree, fresh⟩, body⟩, rest⟩ := checked
      subst notFree
      exact .jp (Option.isNone_iff_eq_none.mp fresh)
        (checkAt_sound stepSound _ joins value body)
        (checkAt_sound stepSound false (⟨fvarId, binderName, params, type, value⟩ :: joins) next
          rest)
  | free, joins, .let declaration next, checked => by
      simp only [checkAt, Bool.and_eq_true, Bool.or_eq_true] at checked
      obtain ⟨literal | called, rest⟩ := checked
      · obtain ⟨_, valueShape, scalarLiteral⟩ := JoinBodyReady.scalarLiteralValue_sound literal
        exact .scalarLiteral valueShape scalarLiteral (checkAt_sound stepSound free joins next rest)
      · exact ofCallStep (stepSound _ called) (checkAt_sound stepSound free joins next rest)
  | free, joins, .inc _ _ _ _ next _, checked => by
      simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
      obtain ⟨⟨⟨counted_eq, rfl⟩, small⟩, rest⟩ := checked
      exact .inc counted_eq small (checkAt_sound stepSound free joins next rest)
  | _, joins, .cases ⟨_, _, _, ⟨alternatives⟩⟩, checked => by
      simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true'] at checked
      obtain ⟨⟨byte, route⟩, arms⟩ := checked
      exact .scalarIf (JoinBodyReady.byteCheck_sound byte) route
        (checkAltsAt_sound stepSound joins alternatives arms)
  | _, _, .fun _ _ _, checked => by simp [checkAt] at checked
  | _, _, .oset _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .uset _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .sset _ _ _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .setTag _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .dec _ _ _ _ _ _ _, checked => by simp [checkAt] at checked
  | _, _, .del _ _ _, checked => by simp [checkAt] at checked

/-- Soundness of `checkAltsAt`: every alternative is `CalleeJoinsReady` at `free = true`. -/
theorem checkAltsAt_sound {step : LetDecl .impure → Bool}
    (stepSound : ∀ declaration, step declaration = true →
      JoinCallStep program primitives directContext function functions P declaration) :
    ∀ (joins : List (FunDecl .impure)) (alternatives : List (Alt .impure)),
      checkAltsAt step directContext counted joins alternatives = true →
        ∀ alt ∈ alternatives,
          CalleeJoinsReady program primitives P functions directContext function counted true
            (JoinEnv.ofList joins) alt.getCode
  | _, [], _, _, member => nomatch member
  | joins, .alt _ _ code _ :: alternatives, checked, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_sound stepSound true joins code checked.1
      · exact checkAltsAt_sound stepSound joins alternatives checked.2 selected member
  | joins, .ctorAlt _ code _ :: alternatives, checked, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_sound stepSound true joins code checked.1
      · exact checkAltsAt_sound stepSound joins alternatives checked.2 selected member
  | joins, .default code :: alternatives, checked, selected, member => by
      simp only [checkAltsAt, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · exact checkAt_sound stepSound true joins code checked.1
      · exact checkAltsAt_sound stepSound joins alternatives checked.2 selected member

end

/-- **Soundness of `check`.** A code that `check step directContext counted` accepts is
`CalleeJoinsReady` under the empty join environment at `free = spineFree code`, when every `let`
that `step` accepts has `JoinCallStep` (`stepSound`). -/
theorem of_check {step : LetDecl .impure → Bool}
    (stepSound : ∀ declaration, step declaration = true →
      JoinCallStep program primitives directContext function functions P declaration)
    {code : Code .impure} (checked : check step directContext counted code = true) :
    CalleeJoinsReady program primitives P functions directContext function counted
      (spineFree code) JoinEnv.empty code :=
  checkAt_sound stepSound _ [] code checked

end CalleeJoinsReady

end CertiLean.CompCert.V318.Concrete.Runtime
