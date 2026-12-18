/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureKeepsReady

/-!
# A case whose arms return a parameter or are unreachable keeps worklists ready

The declaration `picker` takes a flag and a payload and cases on the flag: its `false` arm is
unreachable and its `true` arm returns the payload. Its body keeps worklists ready with released
closures (`BodyKeepsReady.cases` over `BodyKeepsReady.unreachable` and
`BodyKeepsReady.returnedOwned`; the flag leaves the worklist), so its body runs keep worklists
ready in the model of every primitives (`RunCallTarget.bodyRuns_keepsReadyWith`) and in the closed
model of the module `[picker]` over primitives whose calls keep worklists ready
(`RunCallTarget.bodyRuns_keepsReadyClosed`). The same case after a projection of a field of the
flag and an erased binding keeps worklists ready too (`BodyKeepsReady.letObjectProjection`,
`BodyKeepsReady.letErased`). A case whose `true` arm jumps with the payload to a join point that
returns its parameter keeps worklists ready too (`ReadyBody.keepsReady`), and the checker
`readyBodyCheck` accepts it and the projection example (`readyBodyCheck_keepsReady`).
-/

namespace CertiLeanTest.Closure.ClosureKeepsReady

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The flag parameter of `picker`. -/
def pickFlagParam : Param .impure where
  fvarId := ⟨`flag⟩
  binderName := `flag
  type := default
  borrow := false

/-- The payload parameter of `picker`. -/
def pickPayloadParam : Param .impure where
  fvarId := ⟨`payload⟩
  binderName := `payload
  type := default
  borrow := false

/-- A case on the flag: the `false` arm is unreachable, the `true` arm returns the payload. -/
def pickPayload : Code .impure :=
  .cases ⟨`Bool, default, pickFlagParam.fvarId,
    #[.ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.unreach default),
      .ctorAlt ⟨`Bool.true, 1, 0, 0, 0⟩ (.return pickPayloadParam.fvarId)]⟩

/-- A declaration whose body is `pickPayload`. -/
def picker : Decl .impure where
  name := `picker
  levelParams := []
  type := default
  params := #[pickFlagParam, pickPayloadParam]
  value := .code pickPayload
  inlineAttr? := none

/-- The body of `picker` keeps worklists ready with released closures, with an erased closure or
none, at every primitives: every arm does on its parameters. -/
theorem pickPayload_keepsReady (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) pickPayload :=
  BodyKeepsReady.cases fun alternative member => by
    simp only [Cases.alts, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact BodyKeepsReady.unreachable _
    · exact BodyKeepsReady.returnedOwned (List.mem_cons.2 (.inr (List.mem_singleton_self _)))

/-- The body runs of `picker` keep worklists ready, with released closures and an erased closure
or none: an instance of `RunCallTarget.bodyRuns_keepsReadyWith`. For every primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    CallsKeepReady (RunCallTarget.bodyRuns primitives picker pickPayload) :=
  RunCallTarget.bodyRuns_keepsReadyWith (pickPayload_keepsReady primitives) (by decide)

/-- In the closed model of the module `[picker]` over primitives whose calls keep worklists ready,
the body runs of `picker` keep worklists ready (`RunCallTarget.bodyRuns_keepsReadyClosed`). For
every such primitives and table of arities. -/
example (primitives : CertiLean.Runtime.Primitives) (globals : CertiLean.GlobalInfo)
    (base : CallsKeepReady primitives.call) :
    CallsKeepReady (RunCallTarget.bodyRuns (primitives.closeCallsAt globals [picker]) picker
      pickPayload) :=
  RunCallTarget.bodyRuns_keepsReadyClosed base
    (fun _ _ declaration member body value => by
      rw [List.mem_singleton] at member
      subst member
      injection value with same
      subst same
      exact pickPayload_keepsReady _)
    (fun declaration member => by
      rw [List.mem_singleton] at member
      subst member
      decide)
    (List.mem_singleton_self picker) rfl

/-- The case `pickPayload` after a projection of the first field of the flag and an erased
binding. -/
def projectThenPick : Code .impure :=
  .let ⟨⟨`field⟩, `field, default, .oproj 0 pickFlagParam.fvarId⟩
    (.let ⟨⟨`ignored⟩, `ignored, default, .erased⟩ pickPayload)

/-- `projectThenPick` keeps worklists ready on the parameters of `picker`, at every primitives: the
projection and the erased binding keep the state and bind neither parameter. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) projectThenPick :=
  .letObjectProjection (by decide) rfl
    (.letErased (by decide) rfl (pickPayload_keepsReady primitives))

/-- The parameter of the join point of `pickThroughJoin`. -/
def joinedParam : Param .impure where
  fvarId := ⟨`joined⟩
  binderName := `joined
  type := default
  borrow := false

/-- A join point that returns its parameter, then a case on the flag: the `false` arm is
unreachable, the `true` arm jumps to the join point with the payload. -/
def pickThroughJoin : Code .impure :=
  .jp ⟨⟨`join⟩, `join, #[joinedParam], default, .return joinedParam.fvarId⟩
    (.cases ⟨`Bool, default, pickFlagParam.fvarId,
      #[.ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.unreach default),
        .ctorAlt ⟨`Bool.true, 1, 0, 0, 0⟩ (.jmp ⟨`join⟩ #[.fvar pickPayloadParam.fvarId])]⟩)

/-- `pickThroughJoin` keeps worklists ready on the parameters of `picker`, at every primitives: it
is in `ReadyBody` (the join point returns its own parameter, the jump passes a parameter). -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) pickThroughJoin :=
  ReadyBody.keepsReady (.joinPoint (by decide) (.returned (List.mem_singleton_self _))
    (.cases fun alternative member => by
      simp only [Cases.alts, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · exact .unreachable _
      · exact .jump [pickPayloadParam.fvarId] rfl fun _ passed => by
          rw [List.mem_singleton] at passed
          subst passed
          exact List.mem_cons.2 (.inr (List.mem_singleton_self _))))

/-- `readyBodyCheck` accepts `pickThroughJoin` on the parameters of `picker`. -/
theorem pickThroughJoin_checked :
    readyBodyCheck 4 (picker.params.toList.map Param.fvarId) pickThroughJoin = true := by
  decide

/-- The checked `pickThroughJoin` keeps worklists ready (`readyBodyCheck_keepsReady`), at every
primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) pickThroughJoin :=
  readyBodyCheck_keepsReady pickThroughJoin_checked

/-- `readyBodyCheck` accepts `projectThenPick` (a field projection and an erased binding before the
case), so it keeps worklists ready at every primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId) projectThenPick :=
  readyBodyCheck_keepsReady (fuel := 4) (by decide)

/-- `readyBodyCheck` rejects a jump whose argument is no parameter. -/
example : readyBodyCheck 4 (picker.params.toList.map Param.fvarId)
    (.jmp ⟨`join⟩ #[.fvar ⟨`other⟩]) = false := by
  decide

/-- `readyBodyCheck` accepts the body of `picker`, so the body runs of `picker` in the closed model
of `[picker]` keep worklists ready (`RunCallTarget.bodyRuns_keepsReadyChecked`), over primitives
whose calls do. For every such primitives and table of arities. -/
example (primitives : CertiLean.Runtime.Primitives) (globals : CertiLean.GlobalInfo)
    (base : CallsKeepReady primitives.call) :
    CallsKeepReady (RunCallTarget.bodyRuns (primitives.closeCallsAt globals [picker]) picker
      pickPayload) :=
  RunCallTarget.bodyRuns_keepsReadyChecked base 4
    (fun declaration member body value => by
      rw [List.mem_singleton] at member
      subst member
      injection value with same
      subst same
      decide)
    (fun declaration member => by
      rw [List.mem_singleton] at member
      subst member
      decide)
    (List.mem_singleton_self picker) rfl

/-- `readyBodyCheck` accepts a sharedness test of the flag before `pickPayload`, so it keeps
worklists ready at every primitives. -/
example (primitives : CertiLean.Runtime.Primitives) :
    BodyKeepsReady primitives (picker.params.toList.map Param.fvarId)
      (.let ⟨⟨`shared⟩, `shared, default, .isShared pickFlagParam.fvarId⟩ pickPayload) :=
  readyBodyCheck_keepsReady (fuel := 4) (by decide)

end CertiLeanTest.Closure.ClosureKeepsReady
