/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteOrder.Sign
public import CertiLean.Contract.Rows.Inline.Utf8Validate.Buffer

/-!
# A portable Clight lowering of the comparison wrappers

Compare unsigned bytes while **both** inputs still have data. On the
first mismatch, the sign alone supplies the wrapper's return value.
At the end of the common prefix use the two length tests. Equal-length
slices enter the same loop with both lengths set to the count. Each
iteration uses ordinary Clight loads and unsigned comparisons. This
lowering has no library calls.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement CType Ident)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position (current)
open ObjectBody (bytePointer sizeTemp size t1 t2 t3 t4 t5)

def more (count : Ident) : Expr :=
  .binary .less current (sizeTemp count) signedIntType

def cell (base : Ident) : Expr :=
  .cast (ObjectBody.index (.tempVariable base bytePointer) current uint8Type) uint32Type

def before (a b : Ident) : Expr :=
  .binary .less (cell a) (cell b) signedIntType

def Reply.done (q : Reply) (o : Ordering) : Statement :=
  .return (some (.constInt (q.encode o) signedIntType))

def Reply.both (q : Reply) : Statement :=
  .ifThenElse (before t4 t5) (q.done .lt) <|
    .ifThenElse (before t5 t4) (q.done .gt) (.setTemp t2 (Utf8Position.Advance.amount 1))

def Reply.loop (q : Reply) : Statement :=
  .loop (.ifThenElse (more t1)
    (.ifThenElse (more t3) q.both (q.done .gt))
    (.ifThenElse (more t3) (q.done .lt) (q.done .eq))) .skip

def registers : List (Ident × CType) :=
  [(t1, size), (t2, size), (t3, size), (t4, bytePointer), (t5, bytePointer)]

variable {p : CheckedProgram} {rt : Runtime.Interface}
    {l : LocalEnvironment (clightModel p rt)} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)}

/-- All three encodings fit the wrapper's unsigned byte result. -/
theorem Reply.done_runs (q : Reply) (o : Ordering) :
    Runs (clightModel p rt) l uint8Type (q.done o) t m (.returned (.int (q.encode o)) m) := by
  cases q <;> cases o <;> exact .returnSome .constInt rfl

end CertiLean.Tactic.Header.Inline.ByteOrder
