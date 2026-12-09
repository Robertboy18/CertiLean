/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-
Copyright (c) 2026 Robert Joel.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joel
-/

import LeanCodegen.CompCert.V318.Concrete.LocalBody
import LeanCodegen.EndToEnd.CallChain.IncludesFor
import LeanCodegen.EndToEnd.Closing.ImportCall
import LeanCodegen.EndToEnd.EmptyByte
import LeanCodegen.EndToEnd.EntryCheck.CallSteps
import LeanCodegen.EndToEnd.Examples.IdentityFile
import LeanCodegen.EndToEnd.ExitSeven.Exit
import LeanCodegen.EndToEnd.FieldOf.Call
import LeanCodegen.EndToEnd.FirstExport.Execution
import LeanCodegen.EndToEnd.FlipLoop.Execution
import LeanCodegen.EndToEnd.JoinLit.Execution
import LeanCodegen.EndToEnd.KeepOpt
import LeanCodegen.EndToEnd.MkPair32
import LeanCodegen.EndToEnd.PairWith.Steps
import LeanCodegen.EndToEnd.ShiftLoop.Execution
import LeanCodegen.EndToEnd.ToneOf.Entry
import LeanCodegen.EndToEnd.WrapOf.IncludesFor
import LeanCodegen.Passes.Boxing.Checker
import LeanCodegen.Passes.Boxing.Pass
import LeanCodegen.Passes.CoalesceRC
import LeanCodegen.Passes.ElimDead.ObjectReadiness
import LeanCodegen.Runtime.Contract.IntArith
import LeanCodegen.Runtime.Contract.OfBitVecDec
import LeanCodegen.Runtime.Contract.OfBitVecRoute
import LeanCodegen.Runtime.Header.ConstantsAgree
import LeanCodegen.Runtime.Header.Inline.CallSiteOwned
import LeanCodegen.Runtime.Header.Inline.CallSitePap
import LeanCodegen.Runtime.Header.Inline.CallSiteString
import LeanCodegen.Runtime.Header.Inline.CodePointer
import LeanCodegen.Simulation.Concrete.Closure.Application
import LeanCodegen.Simulation.Concrete.Closure.Counts
import LeanCodegen.Simulation.Concrete.Closure.VariableLetStep
import LeanCodegen.Simulation.Concrete.Heap.CalleesModule
import LeanCodegen.Simulation.Concrete.Heap.CountedErase
import LeanCodegen.Simulation.Concrete.Heap.CountedRelease
import LeanCodegen.Simulation.Concrete.Heap.DecrementCall
import LeanCodegen.Simulation.Concrete.Heap.Link
import LeanCodegen.Simulation.Concrete.Heap.ModuleClaim
import LeanCodegen.Simulation.Concrete.Jump.Bodies
import LeanCodegen.Simulation.Concrete.Jump.Spine
import LeanCodegen.Simulation.Concrete.Let.BigNat
import LeanCodegen.Simulation.Concrete.Let.String
import LeanCodegen.Simulation.Let.ClosureApplication
import LeanCodegen.Simulation.Let.Setters
import LeanCodegen.Source.Answer
import LeanCodegen.Source.Choose
import LeanCodegen.Source.Classify
import LeanCodegen.Source.Closed.Effects
import LeanCodegen.Source.ColorCode
import LeanCodegen.Source.Corpus.Arith
import LeanCodegen.Source.Corpus.EvenM
import LeanCodegen.Source.Corpus.IsEven
import LeanCodegen.Source.Corpus.JpEx
import LeanCodegen.Source.Corpus.Pow3
import LeanCodegen.Source.GetOr0
import LeanCodegen.Source.Identity
import LeanCodegen.Source.IsSome
import LeanCodegen.Source.Mixed
import LeanCodegen.Source.Negative
import LeanCodegen.Source.Ownership.CasesKnown
import LeanCodegen.Source.Ownership.Initial
import LeanCodegen.Source.Ownership.ReuseBody
import LeanCodegen.Source.Pick
import LeanCodegen.Tactic.Body.Callee
import LeanCodegen.Tactic.Coverage
import LeanCodegen.Tactic.Decide
import LeanCodegen.Tactic.Header.ClaimApplication
import LeanCodegen.Tactic.Header.Domain
import LeanCodegen.Tactic.Header.Int64Sint
import LeanCodegen.Tactic.Header.IntEmod
import LeanCodegen.Tactic.Header.IntMod
import LeanCodegen.Tactic.Header.UIntOfNat
import LeanCodegen.Tactic.Ownership.Search
import LeanCodegen.Tactic.Readback.CodegenEq

/-!
# LeanCodegen

The library root. It imports every module that no other module imports, so
`import LeanCodegen` brings in the whole library; `lake build` checks every
module under `LeanCodegen/` through the library globs either way.
-/
