/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Built.Inline
public import CertiLean.Contract.Rows.Inline.Utf8Option.Claim

/-! Caller graphs supply the string storage read by the optional character lookup. -/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

instance Utf8Option.onGraphs : OnGraphs Utf8Option.strings Untied where
  ghost := fun _ => exists_untied
  tied := fun graph held scalars numbers =>
    ((Objects.onGraphs.tied graph held scalars numbers).1.2 trivial).1

end CertiLean.Tactic.Header.Inline
