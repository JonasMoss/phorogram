"""Figure of entries/oracle-loss.md: loss per unit of length in the local model against the number of
bins, or of allowed edges, per unit. Run in this folder: python3 entry_figure.py"""
from math import log
C = 0.2197                                             # brownian-constant.md, section 7
free = [(float(a), C + float(b)) for a, b in
        (l.split()[1:3] for l in open('fit.txt').read().splitlines()[1:])]
rows = [l.split() for l in open('../placement/phi_fine.txt') if l.strip() and l[0] != '#']
edges = [(float(r), float(p)) for r, p, *_ in rows if .33 <= float(r) < 64]
ml, v = [], None                                       # phi(2), then phi(r/2)-phi(r) for r = 4, 8, ...
for l in open('../placement/multilevel.txt'):
    r, d = map(float, l.split()[:2]); v = d if v is None else v - d; ml.append((r, v))
edges += [p for p in ml if 64 <= p[0] <= 1024]
fixed = [(r, r + 1/(12*r*r)) for r in (.24*1.03**i for i in range(200)) if r + 1/(12*r*r) <= 1.2 and r > .28]
x0, x1, y1 = .25, 1024, 1.2
X = lambda r: 60 + 560*log(r/x0)/log(x1/x0)
Y = lambda y: 290 - 260*y/y1
s = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 345" font-family="sans-serif" font-size="13" fill="#333">',
     '<rect width="640" height="345" fill="#fff"/>']
for y in (0, .2, .4, .6, .8, 1, 1.2):
    s.append(f'<line x1="60" x2="620" y1="{Y(y):.1f}" y2="{Y(y):.1f}" stroke="#e5e5e5"/>'
             f'<text x="52" y="{Y(y)+4:.1f}" text-anchor="end">{y:g}</text>')
for r in (.25, .5, 1, 2, 4, 16, 64, 256, 1024):
    s.append(f'<text x="{X(r):.1f}" y="308" text-anchor="middle">{r:g}</text>')
s.append(f'<line x1="60" x2="620" y1="{Y(C):.1f}" y2="{Y(C):.1f}" stroke="#666" stroke-dasharray="4 4"/>')
for pts, col in ((fixed, '#00b894'), (edges, '#f47230'), (sorted(free), '#257de0')):
    s.append(f'<polyline fill="none" stroke="{col}" stroke-width="2" stroke-linejoin="round" points="'
             + ' '.join(f'{X(a):.1f},{Y(b):.1f}' for a, b in pts if b <= y1) + '"/>')
for a, b in free:
    s.append(f'<circle cx="{X(a):.1f}" cy="{Y(b):.1f}" r="4" fill="#257de0" stroke="#fff" stroke-width="1.5"/>')
def name(x, y, col, t):
    s.append(f'<circle cx="{x}" cy="{y-4}" r="4" fill="{col}"/><text x="{x+9}" y="{y}">{t}</text>')
name(208, 50, '#00b894', 'equal bins, fixed before the data')
name(208, 166, '#f47230', 'equally spaced allowed edges, the best subset is used')
name(208, 265, '#257de0', 'bins placed freely')
s.append(f'<text x="620" y="{Y(C)+17:.1f}" text-anchor="end">C = 0.22, no restriction</text>')
s.append('<text x="340" y="334" text-anchor="middle">bins, or allowed edges, per unit of length (log scale)</text>'
         '<text transform="translate(18 160) rotate(-90)" text-anchor="middle">loss per unit of length</text></svg>')
open('../../entries/oracle-loss.svg', 'w').write('\n'.join(s) + '\n')
for r, p in edges + ml: print(f'{r:9.3f} {p:.4f} {100*(p/C-1):6.1f}%')
