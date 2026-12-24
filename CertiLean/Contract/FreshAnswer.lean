/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.FreshAnswer
import CertiLean.Contract.PrintBuffer
import CertiLean.Simulation.Contract.BigSizeToInt
import CertiLean.Contract.Panic
import CertiLean.Simulation.Concrete.HeapImage

/-! # Memory effects of returning a fresh tree -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.Source.Model (FreshAnswer IntSmall intPayload)
open CertiLean.EmitC

/-- Allocate a constructor with exactly the supplied object words and scalar bytes.
Lean 4.37.0, src/runtime/io.cpp:705-709, uses two fields for the timestamp and one
for the IO result. The option in io.cpp:1029-1035 also uses one field. -/
def answerRecord (tag : Nat) (fields : List Value) (bytes : List UInt8) (m : Memory.State) :=
  let image : ConstructorImage := ⟨tag, (List.range fields.length).map ImageValue.ref, [], bytes⟩
  image.place fields m

/-- Materialize a single chosen answer. Lean 4.37.0, src/runtime/io.cpp:696-710,
1005-1041, 1043-1096 and 1149-1187. The environment lookup can also return an immediate none. -/
inductive Builds (ghost : MpzGhost) (arg : Value) : FreshAnswer → Memory.State → Value → Memory.State → Prop
  | argument {m} : Builds ghost arg .argument m arg m
  | tagged {m n} : Builds ghost arg (.tagged n) m (.long (taggedWord n)) m
  | small {m i} (h : IntSmall i) : Builds ghost arg (.integer i) m (.long (taggedWord (intPayload i))) m
  | big {m i v out} (h : ¬ IntSmall i) (made : Allocates ghost m i v out) :
      Builds ghost arg (.integer i) m v out
  | text {m s v out} (made : PrintBuffer.run m s = some (v, out)) : Builds ghost arg (.text s) m v out
  | unary {m x v mid tag bytes} (child : Builds ghost arg x m v mid) :
      Builds ghost arg (.unary tag x bytes) m (.pointer mid.nextBlock Offset.zero)
        (answerRecord tag [v] bytes mid)
  | binary {m x y v w mid last tag bytes} (left : Builds ghost arg x m v mid)
      (right : Builds ghost arg y mid w last) :
      Builds ghost arg (.binary tag x y bytes) m (.pointer last.nextBlock Offset.zero)
        (answerRecord tag [v, w] bytes last)

open CertiLean.Source.Model (AnswerOp)

/-- Lean 4.37.0, src/runtime/io.cpp:696-710, 1005-1041, 1043-1096 and 1172-1187.
The clock has no argument. The other calls receive a path or environment key. -/
def AnswerArgs (op : AnswerOp) (args : List Value) (m : Memory.State) (arg : Value) (text : String) : Prop :=
  if op = .now then args = [] ∧ arg = .long (taggedWord 0)
  else args = [arg] ∧ CertiLean.Source.Claim.stringObjectRep.holds m text arg

/-- The answer describes the object graph and any reference to the supplied path.
Lean 4.37.0, src/runtime/io.cpp:264-386, 696-710, 1005-1041, 1043-1096 (POSIX),
1149-1187. Error constructors that retain the path take a reference. Realpath
consumes its argument. The rule specifies the net effect on old blocks separately
from the construction of the new tree. New blocks use canonical field order.
AnswerOp.Allowed checks the same input text as the source (io.cpp:393-395,
994-1009), using Linux x86-64 errno numbers. System answers are unverified. -/
def answerEntry (op : AnswerOp) : Entry where
  spec := ⟨op.symbol, if op = .now then []
    else [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule ghost args m v out := ∃ arg x u w text, AnswerArgs op args m arg text ∧ op.Allowed text x ∧ x.Fits ∧
    (if x.retains then IncrementWord m arg u else u = m) ∧
    (if op = .realpath then DecrementWord u arg w else w = u) ∧
    Builds ghost arg x w v out

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
