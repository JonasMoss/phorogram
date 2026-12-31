"""Figure of entries/bin-number.md: limiting loss against the number of bins, for f(x) = 1/2 + x and
n^(1/3) w -> 0.4. The dots are the rows of packed.txt on the finest mesh, one for each price per bin.
Run in this folder: python3 number_figure.py"""
c, mesh = .4, 256
rows = [l.split() for l in open('packed.txt') if l.startswith('linear')]
dots = sorted((float(r[7]), float(r[10]), float(r[6])) for r in rows if float(r[1]) == c and int(r[5]) == mesh)
b = c**3/12                                            # squared bias of equal bins, int f'^2 = 1
top = (1, 1 + b)                                       # all bins of least width, exact
even = [(z, z + b/z**2) for z in (.03 + .005*i for i in range(195)) if z + b/z**2 <= 2.6]
X = lambda z: 60 + 560*z
Y = lambda y: 290 - 100*y
s = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 345" font-family="sans-serif" font-size="13" fill="#333">',
     '<rect width="640" height="345" fill="#fff"/>']
for y in (0, .5, 1, 1.5, 2, 2.5):
    s.append(f'<line x1="60" x2="620" y1="{Y(y):.1f}" y2="{Y(y):.1f}" stroke="#e5e5e5"/>'
             f'<text x="52" y="{Y(y)+4:.1f}" text-anchor="end">{y:g}</text>')
for z in (0, .2, .4, .6, .8, 1):
    s.append(f'<text x="{X(z):.1f}" y="308" text-anchor="middle">{z:g}</text>')
for pts, col in ((even, '#00b894'), ([d[:2] for d in dots] + [top], '#257de0')):
    s.append(f'<polyline fill="none" stroke="{col}" stroke-width="2" stroke-linejoin="round" points="'
             + ' '.join(f'{X(z):.1f},{Y(y):.1f}' for z, y in pts) + '"/>')
for z, y in [d[:2] for d in dots] + [top]:
    s.append(f'<circle cx="{X(z):.1f}" cy="{Y(y):.1f}" r="4" fill="#257de0" stroke="#fff" stroke-width="1.5"/>')
for z, y, p in dots:
    if p in (0, 1, 2, 3, 4, 5, 6):
        up = p < 2
        s.append(f'<text x="{X(z)+(0 if up else 9):.1f}" y="{Y(y)-(10 if up else -15):.1f}"'
                 f'{" text-anchor=" + chr(34) + "middle" + chr(34) if up else ""}>{"price " if p == 2 else ""}{p:g}</text>')
z, y, p = min(dots, key=lambda d: d[1])
s.append(f'<text x="{X(z)+4:.1f}" y="{Y(y)+26:.1f}">best number, price {p:g}</text>')
s.append(f'<text x="{X(1)-14:.1f}" y="{Y(top[1])-10:.1f}" text-anchor="end">all bins of least width</text>')
s.append(f'<text x="{X(.5):.1f}" y="{Y(1.55):.1f}" fill="#257de0">bins fitted to the data</text>')
s.append(f'<text x="{X(.42):.1f}" y="{Y(.28):.1f}" fill="#00856b">equal bins</text>')
s.append('<text x="340" y="334" text-anchor="middle">number of bins, as a share of the largest possible number</text>'
         '<text transform="translate(18 165) rotate(-90)" text-anchor="middle">loss, times nw</text></svg>')
open('../../entries/bin-number.svg', 'w').write('\n'.join(s) + '\n')
for d in dots: print('price %5g  kw %.3f  loss %.3f' % (d[2], d[0], d[1]))
print('equal bins: least loss %.3f' % min(y for _, y in even))
