import re
from pathlib import Path
for f in 'BPQ':
 s=Path(f+'.lean').read_text().replace('Json','CheckedJson').replace('strLt','checkedStrLt')
 if f=='P':
  w=Path('W.lean').read_text()
  w=w[w.index('/-- Each skipped'):w.index('/--\nTakes a fixed',w.index('/-- Each skipped'))]
  s=s.replace('public import W','public import Std.Internal.Parsec').replace('namespace Lean.CheckedJson.Parser','namespace Lean.CheckedJson.Parser\n'+w.replace('def ws :','def whitespace :'))
  s=re.sub(r'\bws\b','whitespace',s)
 Path(f+'.lean.test').write_text(s)
s=Path('Goals.lean').read_text().replace('import Init','import CertiLean.Tactic.Decide').replace('Json.','CheckedJson.').replace('by decide +kernel','by certified_decide +fast')
Path('ShadowFast.lean').write_text(s)
Path('Shadow.lean').write_text(s.replace('by certified_decide +fast','by certified_decide (share := 0)'))
