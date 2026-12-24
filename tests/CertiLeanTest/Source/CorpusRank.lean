/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Source.Corpus.Arith
import CertiLeanExamples.Source.Corpus.EvenM
import CertiLeanExamples.Source.Corpus.IsEven
import CertiLeanExamples.Source.Corpus.JpEx
import CertiLeanExamples.Source.Corpus.Pow3

/-!
# The rank of the corpus checks

Each check of `CertiLean.Source.Corpus.*` ranks its keys by `levelRank level measure`
(`CertiLeanExamples.Source.Corpus.Rank`). The examples below state the retired `rank_level` theorem of
each check, each one application of `levelRank_level` at the check's own `level` and `measure`.
-/

namespace CertiLean.Source.Corpus.ArithCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end CertiLean.Source.Corpus.ArithCheck

namespace CertiLean.Source.Corpus.EvenMCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end CertiLean.Source.Corpus.EvenMCheck

namespace CertiLean.Source.Corpus.IsEvenCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end CertiLean.Source.Corpus.IsEvenCheck

namespace CertiLean.Source.Corpus.Pow3Check

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end CertiLean.Source.Corpus.Pow3Check

namespace CertiLean.Source.Corpus.JpExCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`.
The rank of `jpEx` is `levelRank level fun _ => 0`, with the same order on levels as
`invImage (fun k => level k.1) Nat.lt_wfRel`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end CertiLean.Source.Corpus.JpExCheck
