/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Corpus.Arith
import LeanCodegen.Source.Corpus.EvenM
import LeanCodegen.Source.Corpus.IsEven
import LeanCodegen.Source.Corpus.JpEx
import LeanCodegen.Source.Corpus.Pow3

/-!
# The rank of the corpus checks

Each check of `LeanCodegen.Source.Corpus.*` ranks its keys by `levelRank level measure`
(`LeanCodegen.Source.Corpus.Rank`). The examples below state the retired `rank_level` theorem of
each check, each one application of `levelRank_level` at the check's own `level` and `measure`.
-/

namespace LeanCodegen.Source.Corpus.ArithCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end LeanCodegen.Source.Corpus.ArithCheck

namespace LeanCodegen.Source.Corpus.EvenMCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end LeanCodegen.Source.Corpus.EvenMCheck

namespace LeanCodegen.Source.Corpus.IsEvenCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end LeanCodegen.Source.Corpus.IsEvenCheck

namespace LeanCodegen.Source.Corpus.Pow3Check

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end LeanCodegen.Source.Corpus.Pow3Check

namespace LeanCodegen.Source.Corpus.JpExCheck

/-- The statement of the retired `rank_level`,
one application of `levelRank_level`.
The rank of `jpEx` is `levelRank level fun _ => 0`, with the same order on levels as
`invImage (fun k => level k.1) Nat.lt_wfRel`. -/
example {k k' : Key specs} (h : level k.1 < level k'.1) : rankRel.rel k k' := levelRank_level h

end LeanCodegen.Source.Corpus.JpExCheck
