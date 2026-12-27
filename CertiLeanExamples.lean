/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.BubbleSort
import CertiLeanExamples.BubbleSort.Correctness
import CertiLeanExamples.CallChain.Certificate
import CertiLeanExamples.CallChain.IncludesFor
import CertiLeanExamples.CallChain.Leaf
import CertiLeanExamples.CallChain.Mid
import CertiLeanExamples.CallChain.Source
import CertiLeanExamples.DropEmptyRows
import CertiLeanExamples.DropExport.Certificate
import CertiLeanExamples.DropExport.Source
import CertiLeanExamples.EmptyByte
import CertiLeanExamples.EmptyByte.Certificate
import CertiLeanExamples.EmptyByte.Source
import CertiLeanExamples.Examples
import CertiLeanExamples.Examples.Cases
import CertiLeanExamples.Examples.IdentityFile
import CertiLeanExamples.ExitSeven.Callback
import CertiLeanExamples.ExitSeven.Certificate
import CertiLeanExamples.ExitSeven.Constant
import CertiLeanExamples.ExitSeven.Exit
import CertiLeanExamples.ExitSeven.Initializer
import CertiLeanExamples.ExitSeven.Prefix
import CertiLeanExamples.ExitSeven.Run
import CertiLeanExamples.ExitSeven.Source
import CertiLeanExamples.FieldOf.Call
import CertiLeanExamples.FieldOf.Certificate
import CertiLeanExamples.FieldOf.Field
import CertiLeanExamples.FieldOf.Source
import CertiLeanExamples.FirstExport.Body
import CertiLeanExamples.FirstExport.Certificate
import CertiLeanExamples.FirstExport.Entry
import CertiLeanExamples.FirstExport.Execution
import CertiLeanExamples.FirstExport.Source
import CertiLeanExamples.FlipLoop.Body
import CertiLeanExamples.FlipLoop.Certificate
import CertiLeanExamples.FlipLoop.Certified
import CertiLeanExamples.FlipLoop.Execution
import CertiLeanExamples.FlipLoop.Placement
import CertiLeanExamples.FlipLoop.Source
import CertiLeanExamples.GetOr0
import CertiLeanExamples.GetOr0.Source
import CertiLeanExamples.IncludesFor
import CertiLeanExamples.IsSome
import CertiLeanExamples.IsSome.Source
import CertiLeanExamples.JoinLit.Certificate
import CertiLeanExamples.JoinLit.Certified
import CertiLeanExamples.JoinLit.Source
import CertiLeanExamples.KeepOpt
import CertiLeanExamples.KeepOpt.Certificate
import CertiLeanExamples.KeepOpt.Source
import CertiLeanExamples.LoopParameters
import CertiLeanExamples.MkPair32
import CertiLeanExamples.MkPair32.Certificate
import CertiLeanExamples.MkPair32.Exclusive
import CertiLeanExamples.MkPair32.Setters
import CertiLeanExamples.MkPair32.Source
import CertiLeanExamples.NameText
import CertiLeanExamples.PairWith.Application
import CertiLeanExamples.PairWith.ApplyTo
import CertiLeanExamples.PairWith.Certificate
import CertiLeanExamples.PairWith.Closure
import CertiLeanExamples.PairWith.ClosureRun
import CertiLeanExamples.PairWith.HeaderRun
import CertiLeanExamples.PairWith.Pair
import CertiLeanExamples.PairWith.PapLet
import CertiLeanExamples.PairWith.Source
import CertiLeanExamples.PairWith.Steps
import CertiLeanExamples.RefinesFrom
import CertiLeanExamples.ShiftLoop.Body
import CertiLeanExamples.ShiftLoop.Certificate
import CertiLeanExamples.ShiftLoop.Certified
import CertiLeanExamples.ShiftLoop.Execution
import CertiLeanExamples.ShiftLoop.Placement
import CertiLeanExamples.ShiftLoop.Source
import CertiLeanExamples.SingleParameter
import CertiLeanExamples.SingleParameterRoot
import CertiLeanExamples.Source.Answer
import CertiLeanExamples.Source.Choose
import CertiLeanExamples.Source.Classify
import CertiLeanExamples.Source.ColorCode
import CertiLeanExamples.Source.Corpus.Arith
import CertiLeanExamples.Source.Corpus.EvenM
import CertiLeanExamples.Source.Corpus.IsEven
import CertiLeanExamples.Source.Corpus.JpEx
import CertiLeanExamples.Source.Corpus.Pow3
import CertiLeanExamples.Source.Corpus.Rank
import CertiLeanExamples.Source.Corpus.Recorded
import CertiLeanExamples.Source.DropRC
import CertiLeanExamples.Source.GetOr0
import CertiLeanExamples.Source.Identity
import CertiLeanExamples.Source.IsSome
import CertiLeanExamples.Source.Joins
import CertiLeanExamples.Source.Mixed
import CertiLeanExamples.Source.Negative
import CertiLeanExamples.Source.Pick
import CertiLeanExamples.ToneOf.Certificate
import CertiLeanExamples.ToneOf.Certified
import CertiLeanExamples.ToneOf.Entry
import CertiLeanExamples.ToneOf.Source
import CertiLeanExamples.ToneOf.Tone
import CertiLeanExamples.Retry
import CertiLeanExamples.WrapOf.Callee
import CertiLeanExamples.WrapOf.Certificate
import CertiLeanExamples.WrapOf.Execution
import CertiLeanExamples.WrapOf.IncludesFor
import CertiLeanExamples.WrapOf.Source

/-!
# Examples

Closed theorems about single functions, each from the recorded output of Lean's compiler to the run of the emitted C code. They use the library
and nothing in the library uses them.
-/
