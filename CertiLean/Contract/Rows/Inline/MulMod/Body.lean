/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Lowering.LP64Names
public import CertiLean.Runtime.Lowering.Scalar

/-!
# The portable body of `lean_uint64_mul_mod`

This is the branch of lean.h:2371–2394 used without `__SIZEOF_INT128__`.
The two calls of the pure `lean_uint64_add_mod` are inlined at their
arguments. Its conditional expression becomes an if assigning the
destination. The loop and its actual writes to parameter and local
blocks remain in the Clight1 body.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.MulMod

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight

inductive Slot
  | a | b | modulus | result
  deriving DecidableEq

open Slot

def Slot.id : Slot → Clight.Ident
  | a => LP64ClightContext.sourceIdentifier "a"
  | b => LP64ClightContext.sourceIdentifier "b"
  | modulus => LP64ClightContext.sourceIdentifier "modulus"
  | result => LP64ClightContext.sourceIdentifier "result"

theorem Slot.id_injective {x y : Slot} (h : x.id = y.id) : x = y := by
  cases x <;> cases y <;> revert h <;> decide +kernel

def Slot.read (x : Slot) : Expr := .variable x.id uint64Type

def gap : Expr := .binary .sub modulus.read a.read uint64Type

/-- Add `a` to the selected slot, reducing without overflow. -/
def addInto (x : Slot) : Statement :=
  .ifThenElse (.binary .greaterEqual x.read gap signedIntType)
    (.assign x.read (.binary .sub x.read gap uint64Type))
    (.assign x.read (.binary .add x.read a.read uint64Type))

def nonzero : Expr := .binary .notEqual b.read zero signedIntType

def low : Expr := .binary .and b.read one uint64Type

def shift : Statement := .assign b.read (.binary .shiftRight b.read one uint64Type)

def pass : Statement :=
  .sequence (.ifThenElse low (addInto result) .skip)
    (.sequence shift (.ifThenElse nonzero (addInto a) .skip))

def loop : Statement :=
  .loop (.sequence (.ifThenElse nonzero .skip .break) pass) .skip

def reduce : Statement := .assign a.read (.binary .mod a.read modulus.read uint64Type)

def start : Statement :=
  .sequence reduce (.sequence (.assign result.read zero)
    (.sequence loop (.return (some result.read))))

def product : Expr := .binary .mul a.read b.read uint64Type

def function : Clight.Function where
  returnType := uint64Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(a.id, uint64Type), (b.id, uint64Type), (modulus.id, uint64Type)]
  variables := [(result.id, uint64Type)]
  temporaries := []
  body :=
    .sequence
      (.ifThenElse (.binary .equal modulus.read zero signedIntType)
        (.return (some product)) .skip)
      (.sequence
        (.ifThenElse (.binary .equal modulus.read one signedIntType)
          (.return (some zero)) .skip)
        start)

end CertiLean.Tactic.Header.Inline.MulMod
