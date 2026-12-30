/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Rows.Inline.Constants
public import CertiLean.Contract.Rows.Inline.UpdateBodies
public import CertiLean.Source.Claim.RefCall

meta import CertiLean.Contract.Rows.Inline.Constants
meta import CertiLean.Contract.Rows.Inline.UpdateBodies
meta import CertiLean.Source.Claim.RefCall

/-!
# The state token in `lean.h`

The source step for `ST.Internal.Void.mk` consumes a tagged value. Such a
value has no reference count. The proof executes both the decrement and
the boxing call, and covers every tagged payload of the source step.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Token

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (RefOp)
open ObjectBody (object object_same var release)

/-- `lean_void_mk(a)` calls `lean_dec(a)` before it returns `lean_box(0)`. -/
def code : Code where
  symbol := RefOp.token.symbol
  function :=
    let zero := boxedConstant "a" 0
    { zero with body := .sequence (release (var "a" object)) zero.body }
  callees := [dec, isScalar, box]
  dropped := RefOp.token.dropped

/-- For a tagged argument the call leaves memory unchanged and returns the token. -/
theorem reads {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}
    (within : code.In program) (layer : IsScalarRuntimeLayer.Includes runtime) (n : Nat) :
    Reads program runtime memory code.function [.long (taggedWord n)] (.long (taggedWord 0)) := by
  have drop := dec_reads (memory := memory) within.nodup (within.callee (.tail _ (.head _)))
    layer (IsScalarRuntimeLayer.taggedWord_odd n)
  have zero := ObjectBody.box_reads (program := program) (runtime := runtime) (memory := memory) 0
  exact .of_body (by decide +kernel) rfl rfl ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .callNone ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.first object_same) (fun _ => rfl) .nil) drop <| .next <|
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))), by decide +kernel⟩
      (.cons (.int _ _) (fun _ => rfl) .nil) zero <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- The token rule for any program containing the helper and its callees. -/
@[inline_row ST.Internal.Void.mk]
theorem refines : Refines (RefOp.table.Step .token) Untied code :=
  refines_of_reads untied_keeps (fun ⟨_, _, _, _, same, _⟩ => same)
    (by
      rintro program runtime ids ghost within data - _ state _ _ ⟨_, n, rfl, -, rfl, rfl⟩
        reserved allocation memory values relation - related
      cases related with
      | cons head tail =>
        cases tail
        obtain ⟨_, rfl⟩ := head.bound_of_tagged
        exact ⟨_, reads within data.isScalar n, .tagged _ (by decide), trivial⟩)
    (by simp [code])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.untied
      ⟨[.tagged 0, .tagged 0], _, _, RefOp.token_step _ _ (by decide), by passes⟩)

end CertiLean.Tactic.Header.Inline.Token
