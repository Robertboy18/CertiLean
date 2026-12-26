/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Built.Objects
import CertiLean.Tactic.Certify.Certify

/-!
# Big numbers that one call leaves for the next one

* `wrong_digits_refused`: a held heap says which number each of its big number objects holds. With a table that
  has other digits at the same places it is not held.
* `two_calls`: two calls in a row run in one runtime, the one of the table of the first world. The second call
  starts in the memory that the first one leaves, so it can read a number that the first one made. `double` makes
  a big number from `2 ^ 62` on and reads one, and the last example is `double (double n)`.
-/

namespace CertiLeanTest.Certify.NumberCalls

open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Runtime (State HeapObject)

/-! ## A heap with wrong digits -/

/-- The table with the next number at each place. -/
def next (digits : DigitTable) : DigitTable where
  number place := (digits.number place).map (· + 1)
  places i :=
    let ⟨place, held⟩ := digits.places (i - 1)
    ⟨place, by rw [held, Option.map_some, Int.sub_add_cancel]⟩

/-- Its ghost reads the next number from the same block. -/
theorem read_next (digits : DigitTable) (memory : Memory.State) (block : Block) :
    (next digits).ghost.mpzOf memory block = (digits.ghost.mpzOf memory block).map (· + 1) := by
  simp only [DigitTable.ghost, MpzGhost.headed, MpzGhost.ofDigits, next]
  repeat' split
  all_goals first | rfl | simp_all

/-- **A heap with wrong digits is not held**: a heap with a big number that is held at a table is not held at the table
with the next numbers. -/
theorem wrong_digits_refused {need : RouteNeeds} {codes : Lean.Name → Value} {strings : Prop}
    {reserved : Block → Prop} {world : BlockAllocation} {state : State} {memory : Memory.State}
    {address : SourceAddress} {object : HeapObject} {value : Int}
    (held : HeapHeld need codes strings reserved world state memory)
    (found : state.heap address = some object) (number : object.payload = .mpz value) :
    ¬ HeapHeld need codes strings reserved (world.withDigits (next world.digits)) state memory := by
  intro other
  have right := (held.objects address object found).bigNumber value number
  have wrong : (next world.digits).ghost.mpzOf memory (world.embedding address) = some value :=
    (other.objects address object found).bigNumber value number
  rw [read_next, right] at wrong
  have same : value + 1 = value := Option.some.inj wrong
  omega

/-! ## Two calls in one runtime -/

/-- **Two calls in a row run in one runtime.** Let `f` and `g` have the claim at the built memories, and let the
source run `f` from a held heap and then `g` from the state that `f` leaves. Then the C function `f` runs from every
caller frame to a memory from which the C function `g` runs, for all words of its arguments and from every caller
frame. Both runs are in the runtime `base` at the table of the first world. -/
theorem two_calls {need : RouteNeeds} {codes : Lean.Name → Value}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
    {base : MpzGhost → Concrete.Runtime.Interface} {prims : CertiLean.Runtime.Primitives}
    {f g : Clight.Function} {d e : Decl .impure} {code after : Code .impure}
    (first : BuiltRuns need codes warm program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed) prims
      f d code)
    (second : BuiltRuns need codes warm program (fun entry heap => base (MpzGhost.withMalloc entry heap).headed) prims
      g e after)
    {reserved : Block → Prop} {world : BlockAllocation} {state : State} {memory : Memory.State}
    (held : BuiltMemory need codes program warm reserved world state memory)
    {xs ys entered body y entered' body' z}
    (typed : ParametersTyped d.params.toList xs)
    (bound : bindParams (CertiLean.Runtime.model prims) d.params.toList xs (Source.Model.enter state) = some entered)
    (ran : Exec (CertiLean.Runtime.model prims) .empty entered code (.returned y body))
    (typed' : ParametersTyped e.params.toList ys)
    (bound' : bindParams (CertiLean.Runtime.model prims) e.params.toList ys
      (Source.Model.enter (Source.Model.leave state body)) = some entered')
    (ran' : Exec (CertiLean.Runtime.model prims) .empty entered' after (.returned z body'))
    {words : List Value} (related : world.ArgumentsRelation (nonvoidEntries d.params.toList xs) words)
    (casted : ArgumentsCasted program (base world.digits.ghost) memory (f.parameters.map Prod.snd) words)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program (base world.digits.ghost)))
    (temps : ClightSemantics.TempEnvironment (clightModel program (base world.digits.ghost)))
    (continuation : ClightSemantics.Continuation (clightModel program (base world.digits.ghost)))
    (temporary : Clight.Ident) :
    ∃ word between, ∃ later : BlockAllocation, ∃ traces,
      ClightSemantics.Steps (clightModel program (base world.digits.ghost))
        (Clight1FunctionEntry program (base world.digits.ghost))
        (.calling (.internal f) words (.call (some temporary) caller locals temps continuation) memory) traces
        (.executing caller .skip continuation locals (temps.set temporary word) between) ∧
      later.ValueRelation y word ∧
      ∀ words', later.ArgumentsRelation (nonvoidEntries e.params.toList ys) words' →
        ArgumentsCasted program (base world.digits.ghost) between (g.parameters.map Prod.snd) words' →
        ∀ (caller : Clight.Function)
          (locals : ClightSemantics.LocalEnvironment (clightModel program (base world.digits.ghost)))
          (temps : ClightSemantics.TempEnvironment (clightModel program (base world.digits.ghost)))
          (continuation : ClightSemantics.Continuation (clightModel program (base world.digits.ghost)))
          (temporary : Clight.Ident), ∃ word' last, ∃ final : BlockAllocation, ∃ traces,
          ClightSemantics.Steps (clightModel program (base world.digits.ghost))
            (Clight1FunctionEntry program (base world.digits.ghost))
            (.calling (.internal g) words' (.call (some temporary) caller locals temps continuation) between) traces
            (.executing caller .skip continuation locals (temps.set temporary word') last) ∧
          final.ValueRelation z word' ∧
          BuiltMemory need codes program warm reserved final
            (Source.Model.leave (Source.Model.leave state body) body') last := by
  obtain ⟨word, between, later, traces, steps, -, same, -, holds, value, -⟩ :=
    first xs state entered y body typed bound ran reserved world memory words held related casted caller locals temps
      continuation temporary
  refine ⟨word, between, later, traces, steps, value, ?_⟩
  cases later
  dsimp only at same
  subst same
  intro words' related' casted' caller' locals' temps' continuation' temporary'
  obtain ⟨word', last, final, traces', steps', -, -, -, holds', value', -⟩ :=
    second ys _ entered' z body' typed' bound' ran' reserved _ between words' holds related' casted' caller' locals'
      temps' continuation' temporary'
  exact ⟨word', last, final, traces', steps', value', holds'⟩

/-- Twice a number. -/
def double (n : Nat) : Nat := n + n

certilean double

/-- `double (double n)`, at every number and every held heap: the second call reads the number that the first one
made. -/
example (codes : Lean.Name → Value) {reserved : Block → Prop} {world : BlockAllocation}
    {state : State} {memory : Memory.State} :=
  two_calls (reserved := reserved) (world := world) (state := state) (memory := memory)
    (double.certified.refines_built _ (.least _ _ _) codes) (double.certified.refines_built _ (.least _ _ _) codes)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms read_next wrong_digits_refused two_calls double.certified.refines_built

end CertiLeanTest.Certify.NumberCalls
