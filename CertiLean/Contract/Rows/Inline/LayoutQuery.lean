/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Constants

public import CertiLean.Contract.Rows.Inline.Constants
public import CertiLean.Contract.Rows.Inline.Step
import all Lean.Runtime

/-!
# Constructor limits and pointer sizes

The three constructor limits are the constants of Lean 4.37.0's lean.h.
The two size queries evaluate the Clight size expressions on LP64.
The source step of an opaque query specifies a result and leaves the
state unchanged. The platform bit count uses the existing number table.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Query

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (NumberOp)
open ObjectBody (straight object size t1)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- A query takes the unit value and returns its answer without changing the state. -/
def answer (v : CertiLean.Runtime.Value) : Step :=
  fun xs s t r => xs = [.tagged 0] ∧ t = s ∧ r = v

/-- Lift the execution of a query from a boxed unit argument. The same
witness supplies a represented input, including for opaque primitives. -/
theorem refines {v : CertiLean.Runtime.Value} {code : Code} (sound : code.Sound)
    (dropped : code.dropped = []) (passed : Sample.Passed code [.tagged 0])
    (run : ∀ {p : CheckedProgram} {rt : Interface} {m : Memory.State} {a : BlockAllocation},
      code.In p → ∃ w, Reads p rt m code.function [.long (taggedWord 0)] w ∧
        a.ValueRelation v w) :
    Refines (answer v) Untied code :=
  refines_of_reads untied_keeps (fun ⟨_, same, _⟩ => same)
    (by
      rintro p rt ids ghost within - - _ s _ _ ⟨rfl, rfl, rfl⟩ reserved a m vs rel - related
      rw [dropped] at related
      cases related with
      | cons head rest =>
        cases rest
        obtain ⟨representation, _⟩ := head
        cases representation
        exact run within)
    sound.foreign
    (Sample.covers sound.names sound.placed Sample.untied
      ⟨[.tagged 0], _, _, ⟨rfl, rfl, rfl⟩, passed⟩)

/-- The three constructor macros in lean.h, lines 118 and 133–134. -/
inductive Limit
  | objects
  | scalars
  | tag

namespace Limit

def all : List Limit := [.objects, .scalars, .tag]

def source : Limit → Lean.Name
  | .objects => ``Lean.getMaxCtorNumObjs
  | .scalars => ``Lean.getMaxCtorScalarsSize
  | .tag => ``Lean.getMaxCtorTag

def symbol : Limit → String
  | .objects => "lean_get_max_ctor_num_objs"
  | .scalars => "lean_get_max_ctor_scalars_size"
  | .tag => "lean_get_max_ctor_tag"

def bound : Limit → Nat
  | .objects => 255
  | .scalars => 1023
  | .tag => 243

/-- Each body in lean.h, lines 3740–3754, calls lean_box on a macro. -/
def code (q : Limit) : Code where
  symbol := q.symbol
  function := boxedConstant "_unit" q.bound
  callees := [box]

/-- Every constructor limit is returned as a tagged natural. -/
@[inline_family all source]
theorem refines (q : Limit) :
    Refines (.given q.source (answer (.tagged q.bound))) Untied q.code := by
  refine Query.refines ⟨by cases q <;> decide +kernel, by cases q <;> decide +kernel, by simp [code]⟩
    rfl (by cases q <;> passes) ?_
  intro p rt m a within
  exact ⟨_, boxedConstant_reads within.nodup (within.callee (.head _)) (by decide +kernel)
    (by cases q <;> decide) (fun _ => by cases q <;> rfl) (fun _ => rfl),
    .tagged _ (by cases q <;> decide), trivial⟩

end Limit

/-- The argument to lean_box here is sizeof(size_t), already of type size_t. -/
def wordBytes : Code where
  symbol := "lean_get_usize_size"
  function := straight object [(cName "_unit", object)]
    [⟨t1, box.1, ObjectBody.box, [.sizeOf size size]⟩] (.tempVariable t1 object)
  callees := [box]

/-- The LP64 implementation of Lean.getUSizeSize returns eight bytes. -/
@[inline_row Lean.getUSizeSize]
theorem wordBytes_refines :
    Refines (.given ``Lean.getUSizeSize (answer (.tagged 8))) Untied wordBytes := by
  refine refines ⟨by decide +kernel, by decide +kernel, by simp [wordBytes]⟩ rfl (by passes) ?_
  intro p rt m a within
  refine ⟨_, ?_, .tagged _ (by decide), trivial⟩
  exact .of_body (show [cName "_unit"].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (fun _ _ => rfl) (fun _ => rfl) .nil) (ObjectBody.box_reads 8) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

/-- runtime/platform.cpp, lines 12–18. Keep the branch testing sizeof(void*). -/
def platformBits : Code where
  symbol := "lean_system_platform_nbits"
  function := { boxedConstant "_unit" 64 with
    body := .ifThenElse
      (.binary .equal (.sizeOf (.pointer .void Clight.noAttr) size)
        (.constInt 8 ScalarClight.signedIntType) ScalarClight.signedIntType)
      (boxedConstant "_unit" 64).body (boxedConstant "_unit" 32).body }
  callees := [box]

/-- The bit count agrees with the LP64 operation of the number table. -/
@[inline_row System.Platform.getNumBits]
theorem platformBits_refines :
    Refines (NumberOp.table.Step .platformBits) Untied platformBits := by
  refine refines (v := .tagged 64) ⟨by decide +kernel, by decide +kernel,
    by simp [platformBits]⟩ rfl (by passes) ?_
  intro p rt m a within
  refine ⟨_, ?_, .tagged _ (by decide), trivial⟩
  exact .of_body (show [cName "_unit"].Nodup from List.pairwise_singleton _ _) rfl rfl
    ⟨fun _ => rfl, trivial⟩ fun _ =>
    .ifThenElse true
      (.binary (a := .long 8) (b := .int 8) (v := .int 1) (fun _ _ => rfl) (.int _ _)
        fun _ => rfl) (fun _ => rfl) <|
    .sequence <| .sequence <| .next <|
    .call ⟨within.nodup, within.callee (.head _), by decide +kernel⟩
      (.cons (.int _ _) (fun _ => rfl) .nil) (ObjectBody.box_reads 64) <| .next <|
    .return (.temporary (ite_eq_left rfl)) fun _ => rfl

end CertiLean.Tactic.Header.Inline.Query
