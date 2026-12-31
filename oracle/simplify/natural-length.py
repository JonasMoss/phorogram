"""Figure of natural-length.md. Run in this folder: python3 natural-length.py
All values are read from files in ../sim, except the table of greedy splitting
(../notes/random-candidates.md, section 9) and the exact values of the string and the fixed bins."""
import csv
from math import log
BLUE, ORANGE, AQUA, INK, SOFT = '#257de0', '#f47230', '#00b894', '#191919', '#666666'
C = .2197
fit = [l.split() for l in open('../sim/fewbins/fit.txt').read().splitlines()[1:]]
free = sorted((float(a[1]), C + float(a[2])) for a in fit)
menu = [tuple(map(float, l.split()[:2])) for l in open('../sim/placement/phi_fine.txt') if l.strip() and l[0] != '#']
ml, v = [], None                                    # as in ../sim/fewbins/entry_figure.py
for l in open('../sim/placement/multilevel.txt'):
    r, d = map(float, l.split()[:2]); v = d if v is None else v - d; ml.append((r, v))
menu = [p for p in menu if p[0] < 16] + [p for p in ml if 16 <= p[0] <= 64]
cart = [r for r in csv.DictReader(open('../sim/cart/model.csv')) if r['r'] == '64' and r['L'] == '64']
def tree(rule, method):                             # best price, (bins, loss)
    return min(((float(r['bins per length'] if 'bins per length' in r else r['bins']), float(r['loss']))
                for r in cart if r['rule'] == rule and r['method'] == method), key=lambda p: p[1])
pruned = {}
for r in cart:
    if r['rule'].startswith('all:') and r['method'] == 'subtree':
        pruned[64/int(r['rule'][4:])] = float(r['loss'])
pruned = sorted(pruned.items())
loss = list(csv.DictReader(open('../sim/fixed_width/loss.csv')))
best = {}
for r in loss:
    if r['mesh'] == '16':
        k = 1/float(r['delta']); best[k] = min(best.get(k, 9), float(r['loss']))
priced = sorted(best.items())
width = min(((float(r['bins']), float(r['loss'])) for r in loss if r['mesh'] == '32'), key=lambda p: p[1])
greedy = [(1.04, .7228), (1.34, .5829), (2.13, .4187), (3.18, .3415), (4.58, .3111)]
string = (1.328, .664)
kogure = (6**(-1/3), 1.5*6**(-1/3))
Y1 = 2.0
Y = lambda y: 400 - 290*y/Y1
s = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1120 470" font-family="Helvetica,Arial,sans-serif" font-size="13" fill="%s"><rect width="1120" height="470" fill="#fff"/>' % INK]
def text(x, y, t, a='start', c=INK, z=13, w=400):
    s.append(f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{a}" fill="{c}" font-size="{z}" font-weight="{w}">{t}</text>')
def panel(left, lo, hi, ticks, title, xlabel):
    X = lambda r: left + 460*log(r/lo)/log(hi/lo)
    text(left, 84, title, z=15, w=700)
    for y in (0, .5, 1, 1.5, 2):
        s.append(f'<line x1="{left}" x2="{left+460}" y1="{Y(y):.1f}" y2="{Y(y):.1f}" stroke="#e5e5e5"/>')
        text(left - 8, Y(y) + 4, f'{y:g}', 'end', SOFT)
    for r in ticks: text(X(r), 420, f'{r:g}', 'middle', SOFT)
    text(left + 230, 444, xlabel, 'middle')
    return X
def line(X, pts, col, dash=''):
    s.append(f'<polyline fill="none" stroke="{col}" stroke-width="2" stroke-linejoin="round" {dash} points="'
             + ' '.join(f'{X(a):.1f},{Y(b):.1f}' for a, b in pts) + '"/>')
def dot(X, p, col, t='', dx=9, dy=4, a='start', r=5):
    s.append(f'<circle cx="{X(p[0]):.1f}" cy="{Y(p[1]):.1f}" r="{r}" fill="{col}" stroke="#fff" stroke-width="2"/>')
    if t: text(X(p[0]) + dx, Y(p[1]) + dy, t, a)
text(56, 26, 'Who picks the bins:', w=700)
x = 196
for col, t in ((AQUA, 'nobody, fixed before the data'), (BLUE, 'the truth'), (ORANGE, 'the fit to the sample')):
    s.append(f'<circle cx="{x}" cy="22" r="5" fill="{col}"/>'); text(x + 11, 26, t); x += 28 + 7.0*len(t)
text(56, 54, 'Vertical axis in both panels: loss per natural length, in the local model', c=SOFT)
X = panel(56, .2, 8, (.25, .5, 1, 2, 4, 8), 'Bins per natural length do not decide the loss', 'bins per natural length r')
line(X, [(r, r + 1/(12*r*r)) for r in (.2*1.02**i for i in range(200)) if .21 < r < 1.98], AQUA)
line(X, free, BLUE)
for p in greedy: dot(X, p, BLUE, r=4)
text(X(4.58) + 4, Y(.3111) - 27, 'greedy, best of', 'middle'); text(X(4.58) + 4, Y(.3111) - 12, '2 to 256 cuts', 'middle')
text(X(1.0), Y(.10), 'best possible with r bins'); text(X(1.75), Y(1.70), 'equal bins, fixed')
dot(X, kogure, AQUA, 'best fixed bins', -10, 14, 'end')
dot(X, string, ORANGE, 'taut string', 10, 0)
dot(X, tree('mid', 'subtree'), BLUE, 'halving', -4, 20, 'middle')
dot(X, tree('half', 'subtree'), BLUE); dot(X, tree('half', 'prune'), ORANGE, 'CART*, best price', 10, 0)
text(X(.459) + 9, Y(.8942) - 7, 'CART*')
dot(X, tree('mid', 'prune'), ORANGE, 'halving, best price', 10, 0)
dot(X, width, ORANGE, 'best least width', 10, -3)
X = panel(620, .333, 64, (.5, 1, 2, 4, 8, 16, 32, 64), 'More places to cut help the truth and hurt the fit', 'places per natural length q')
s.append(f'<line x1="620" x2="1080" y1="{Y(kogure[1]):.1f}" y2="{Y(kogure[1]):.1f}" stroke="{AQUA}" stroke-width="2"/>')
text(1080, Y(kogure[1]) + 17, 'best fixed bins', 'end')
line(X, [p for p in menu if p[0] >= .333], BLUE)
line(X, [p for p in pruned if p[0] >= .333], BLUE, 'stroke-dasharray="6 4"')
line(X, priced, ORANGE)
for p in pruned: dot(X, p, BLUE, r=4)
for p in priced: dot(X, p, ORANGE, r=4)
text(X(4.6), Y(1.87) + 4, 'best fit, at its best price'); text(1080, Y(1.30) - 12, 'CART, pruned by the truth', 'end')
text(1080, Y(.40), 'all places, picked by the truth', 'end')
s.append('</svg>')
open('natural-length.svg', 'w').write('\n'.join(s) + '\n')
print(tree('mid', 'subtree'), tree('half', 'subtree'), tree('half', 'prune'), tree('mid', 'prune'), width)
print(pruned, priced, menu[-3:], sep='\n')
