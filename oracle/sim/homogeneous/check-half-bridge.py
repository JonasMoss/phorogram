"""Two half-window score certificate for homogeneous-gap.md §10."""
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from runpy import run_path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

bridge = run_path(str(Path(__file__).with_name('check-signed-bridge.py')))
I = bridge['I']
S = I.S
T = 10**11


def interval(x):
    if not isinstance(x,I):
        x=I(x)
    return x.lo*T//S, -(-x.hi*T//S)

def norm():
    pairs = [(g,p) for g,p in bridge["normal_grid"](6) if g>0]
    atoms = [(g,p) for g,p in pairs if g<3*S]
    tail = [(g,p) for g,p in pairs if g>=3*S]
    mass=sum(p for g,p in tail)
    atoms.append((sum(g*p for g,p in tail)//mass,mass))
    result=[(s*(g*T//S),p*T//S) for g,p in atoms for s in [-1,1]]
    result.append((0,T-sum(p for g,p in result)))
    assert all(p>0 for g,p in result)
    return result

def tables(width,alpha,data):
    out = StringIO()
    drifts = bridge['drifts']
    atoms = norm()
    print(T,len(atoms),len(drifts),file=out)
    for g,p in atoms:
        print(g,p,file=out)
    for b in drifts:
        cells = list(bridge['bridge_cells'](b,8))
        print(*interval(b),len(cells),file=out)
        assert sum(p for _,p,*r in cells) <= S
        for low,prob,m,p,vm,vu,mu,sig in cells:
            sigma = I(sig,sig)
            print(prob*T//S,*interval(low),*interval(m),*interval(p),
                  *interval(vm),*interval(vu),*interval(mu),
                  *(interval(((sigma*sigma+i)/2).sqrt())[0] for i in [0,1]),file=out)
    print(*interval(I('.5').sqrt()),*interval(I(width**3).sqrt()),
          *interval(alpha),*interval('.87'),file=out)
    w = [v*(T//10**6) for v in data]
    assert T%10**6 == 0 and len(w) == 81
    print(*w,file=out)
    return out.getvalue(), w


def check(rows,w):
    rate=8
    assert len(rows)==80 and len(w)==81
    margins = []
    for i, coeff in enumerate(rows):
        a,b,c = [Q(x,T) for x in coeff]
        l,r = Q(i-40,rate), Q(i+1-40,rate)
        slope=Q(rate*(w[i+1]-w[i]),T)
        b -= slope
        c += slope*l-Q(w[i],T)
        if a <= 0:
            assert 0 < i < 79
            margins.append(min(a*pt*pt+b*pt+c for pt in (l,r)))
            continue
        point = -b/(2*a)
        if i:
            point = max(point,l)
        if i < 79:
            point = min(point,r)
        margins.append(a*point*point+b*point+c)
    return min(margins)


# Piecewise linear part in millionths at the same grid as the signed bridge.
tests = [
    ('1.16', '2.407', [
        -2331638, -2334151, -2332779, -2327491, -2318409, -2305494, -2288766,
        -2268308, -2244189, -2216354, -2184907, -2149964, -2111410, -2069520,
        -2024226, -1975548, -1923754, -1868746, -1810720, -1749769, -1685866,
        -1619306, -1550072, -1478384, -1404334, -1328059, -1249634, -1169269,
        -1087077, -1003275, -917932, -831241, -743275, -654198, -564065,
        -472954, -380784, -287591, -193197, -97439, 0, 99615,
        201957, 307671, 417609, 532499, 653398, 781107, 916609,
        1060812, 1214359, 1377936, 1552036, 1736985, 1932917, 2139820,
        2357547, 2585769, 2824022, 3071719, 3328210, 3592736, 3864535,
        4142825, 4426878, 4715974, 5009498, 5306901, 5607762, 5911728,
        6218547, 6528075, 6840095, 7154445, 7471139, 7790220, 8111722,
        8435738, 8762330, 9091573, 9423541,
    ]),
    ('1.17', '2.415', [
        -2420735, -2421144, -2417666, -2410263, -2399068, -2384037, -2365182,
        -2342596, -2316343, -2286368, -2252788, -2215690, -2174980, -2130923,
        -2083459, -2032602, -1978630, -1921425, -1861194, -1798028, -1731912,
        -1663127, -1591632, -1517702, -1441379, -1362810, -1282092, -1199424,
        -1114909, -1028803, -941087, -852049, -761711, -670266, -577769,
        -484306, -389773, -294271, -197579, -99592, 0, 101650,
        205961, 313480, 425067, 541435, 663658, 792510, 928993,
        1074029, 1228284, 1392480, 1567121, 1752567, 1949027, 2156469,
        2374820, 2603727, 2842780, 3091412, 3348970, 3614708, 3887882,
        4167702, 4453411, 4744297, 5039725, 5339139, 5642083, 5948191,
        6257214, 6568960, 6883224, 7199835, 7518795, 7840137, 8163901,
        8490175, 8819012, 9150493, 9484688,
    ]),
]

with TemporaryDirectory() as directory:
    exe = Path(directory)/'checker'
    run(['g++', '-O3', '-std=c++17', '-fsanitize=undefined',
         '-fno-sanitize-recover=all', Path(__file__).with_suffix('.cpp'),
         '-o', exe], check=True)
    for width, alpha, data in tests:
        source,w = tables(Q(width), Q(alpha), data)
        result = run([exe], input=source, text=True, stdout=PIPE, check=True)
        margin = check([list(map(int,line.split())) for line in result.stdout.splitlines()], w)
        print('Half-window comparison at floor, score, minimum margin in millionths',
              width, alpha, margin*10**6//1, flush=True)
        assert margin>0
