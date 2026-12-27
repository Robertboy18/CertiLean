/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.PayloadPart

/-! # The two words of an external object

An external object holds a pointer to its class and one to its C++ object (`lean_external_object`,
lean.h:361-364). The class says what kind of handle it is: a lock and an open file have different classes. The
source model records the class of a handle, and the C function that takes the handle does not check it. A tie
that a caller of such a call needs has the part `ExternalHeld`: the word of the class, and a pointer to some C++
object.

Which C++ object it is stays open. No rule of the source reads the number `data` of a payload
`external cls data`, and nothing here relates it to memory. Two handles of a class differ in their
addresses, like all objects. No C function that the route knows writes either word, and neither is the count
word.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The two words of an external object with a C++ object: the word of the class
(`RefCountRuntimeLayer.classWord`) and the pointer. Both point to blocks that no Lean code reads. -/
def Contract.externalWords (cls data : Nat) : List Value :=
  [RefCountRuntimeLayer.classWord cls,
    .pointer (FrontendHelpers.positiveAdvance .one data) Offset.zero]

/-- The block has the class of an external object after its header, and then a pointer to some C++
object. -/
structure ExternalAt (m : Memory.State) (b : Block) (cls : Nat) : Prop where
  cls : m.load .int64 b 8 = some (RefCountRuntimeLayer.classWord cls)
  object : ∃ block, m.load .int64 b 16 = some (.pointer block Offset.zero)

/-- **A block has at most one class.** -/
theorem ExternalAt.unique {m : Memory.State} {b : Block} {cls cls' : Nat}
    (one : ExternalAt m b cls) (two : ExternalAt m b cls') : cls = cls' := by
  have := congrArg RefCountRuntimeLayer.classOf (Option.some.inj (one.cls.symm.trans two.cls))
  simpa only [RefCountRuntimeLayer.classOf_classWord] using this

/-- An unchanged block keeps both words. -/
theorem ExternalAt.agrees {m later : Memory.State} {b : Block} {cls : Nat} (held : ExternalAt m b cls)
    (same : m.AgreesAt later b) : ExternalAt later b cls :=
  ⟨(same.load _ _).symm.trans held.cls, held.object.imp fun _ => (same.load _ _).symm.trans⟩

/-- A store of the count word keeps both words. -/
theorem ExternalAt.storeCount {m later : Memory.State} {b : Block} {cls : Nat} {v : Value}
    (held : ExternalAt m b cls) (store : m.store .int32 b 0 v = some later) : ExternalAt later b cls :=
  ⟨(Memory.State.load_store_other_same_block store (by decide)).trans held.cls,
    held.object.imp fun _ => (Memory.State.load_store_other_same_block store (by decide)).trans⟩

/-- An external object has its class and a pointer to some C++ object at its block. Nothing is asked of an
object of another kind. -/
def ExternalHeld (payload : CertiLean.Runtime.Payload) (m : Memory.State) (b : Block) : Prop :=
  ∀ cls data, payload = .external cls data → ExternalAt m b cls

/-- Neither word overlaps the count word, and a constructor or a closure is no external object. -/
theorem externalHeld_reads : PayloadReads ExternalHeld where
  agrees := fun _ _ _ _ held same cls data eq => (held cls data eq).agrees same
  count := fun _ _ _ _ _ held store cls data eq => (held cls data eq).storeCount store
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

end CertiLean.CompCert.V318.Concrete.Runtime
