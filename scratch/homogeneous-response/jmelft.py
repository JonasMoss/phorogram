from pathlib import Path
p=Path("oracle/notes/homogeneous-gap.md")
s=p.read_text()
a=s.index("### The cost of projecting the convex minorant")
b=s.index('## 9.',a)
text=Path('/workspace/jleft-proof.md').read_text().rstrip()
text=text.replace("**Numerical details.**", "**Computer-assisted.**").replace('the measures\n', 'the following measures and cost\n').replace('of $X_s$ for that plateau.', 'of $X_s$ for that plateau.').replace('the increase over the preceding cost.', 'the positive part of the increase over the preceding cost.')
s=s[:a]+text+'\n\n'+s[b:]
a=s.index("### Isotonic comparison at low prices")
b=s.index('**Reproduction.**',a)
text=Path('/workspace/jleft-table.md').read_text().rstrip().replace('In the last row free\nsplitting', 'In the last row free splitting').replace('step $3/4$ for the contacts, and','step $3/4$ for the contacts and').replace('The checker uses the lower sums of §8. For the upper tail bound round square', 'The checker uses the lower sums of §8.\nFor the upper tail bound round square')
s=s[:a]+text+'\n\n'+s[b:]
s=s.replace('leaves $1.16<','leaves $1.17<')
s=s.replace('| Largest floor | 1.14 | 1.12 | 1.09 | 1.05','| Largest floor | 1.16 | 1.14 | 1.12 | 1.09 | 1.05')
s=s.replace('|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|\n| Largest price | 0.005 | 0.045 | 0.08 |', '|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|\n| Largest price | 0.01 | 0.025 | 0.065 | 0.095 |')
s=s.replace('The first three\ncolumns use the [isotonic','The first four\ncolumns use the [isotonic')
s=s.replace(r'give $R>0.826$ through $\delta=1.16$.',r'give $R>0.828$ through $\delta=1.17$.')
s=s.replace('extends the first bound through $1.16$.', 'strengthens the first bound to $0.828$ through $1.17$.')
s=s.replace(r'At zero price $1.16\,P(1.16,0)\ge2.407$.',r'''At zero price the two half-windows give
$$
 1.16\,P(1.16,0)\ge2.407,\qquad 1.17\,P(1.17,0)\ge2.415.
$$''')
p.write_text(s)
p=Path("oracle/entries/width-and-price.md")
s=p.read_text().replace('$1.16<','$1.17<').replace('above $0.826$ through $1.16$', 'above $0.828$ through $1.17$').replace('through $1.14$ at prices up to $0.012$', 'through $1.16$ at prices up to $0.016$')
p.write_text(s)
p=Path("oracle/sim/homogeneous/check-isotonic.py")
s=Path('/workspace/jleft-final.py').read_text()
assert 'Q(".828")' in s
p.write_text(s)
