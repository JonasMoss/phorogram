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

def norm(grid):
    pairs = [(g,p) for g,p in bridge["normal_grid"](grid) if g>0]
    atoms = [(g,p) for g,p in pairs if g<3*S]
    tail = [(g,p) for g,p in pairs if g>=3*S]
    mass=sum(p for g,p in tail)
    atoms.append((sum(g*p for g,p in tail)//mass,mass))
    result=[(s*(g*T//S),p*T//S) for g,p in atoms for s in [-1,1]]
    result.append((0,T-sum(p for g,p in result)))
    assert all(p>0 for g,p in result)
    return result

def tables(width,alpha,data,theta=".87",grid=6):
    out = StringIO()
    drifts = bridge['drifts']
    atoms = norm(grid)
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
          *interval(alpha),*interval(theta),file=out)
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


# Floor, target score, price, quadratic coefficient, normal grid rate and
# piecewise linear part in millionths at the same states as the signed bridge.
tests = [
    ('1.16', '2.407', '0', '.87', 6, [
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
    ('1.17', '2.415', '0', '.87', 6, [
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
    ('1.02', '1.8893', '.5396', '.5', 6, [
        8027734, 7541172, 7070108, 6614448, 6174313, 5749524, 5340006,
        4945953, 4567106, 4203426, 3854989, 3521757, 3203414, 2900194,
        2611933, 2338342, 2079739, 1835701, 1606151, 1391315, 1190605,
        1004298, 831994, 673663, 529285, 398487, 281282, 177421,
        86738, 9244, -55408, -107312, -146516, -173090, -187113,
        -188587, -177376, -153330, -115993, -65059, 0, 79913,
        175504, 287549, 417103, 564904, 731983, 919101, 1127005,
        1356305, 1607455, 1880839, 2176511, 2494519, 2834671, 3196697,
        3580125, 3984370, 4408753, 4852521, 5314859, 5795002, 6292206,
        6805712, 7334883, 7879186, 8438264, 9011708, 9599420, 10201150,
        10816922, 11446660, 12090466, 12748374, 13420435, 14106793, 14807434,
        15522602, 16252262, 16996550, 17755535,
    ]),
    ('1.539', '2.7102', '0', '.805', 8, [
        -4352840, -4349641, -4340381, -4325044, -4303689, -4276357, -4243093,
        -4203842, -4158674, -4107663, -4050796, -3988092, -3919678, -3845555,
        -3765727, -3680281, -3589309, -3492869, -3390995, -3283796, -3171349,
        -3053717, -2931018, -2803353, -2670810, -2533631, -2391720, -2245348,
        -2094554, -1939630, -1780564, -1617607, -1450906, -1280585, -1106745,
        -929641, -749463, -566290, -380222, -191463, 0, 193948,
        390497, 589577, 791343, 995809, 1203399, 1414322, 1629031,
        1848066, 2071980, 2301602, 2537775, 2781404, 3033387, 3294738,
        3566370, 3849156, 4143895, 4451206, 4771620, 5105500, 5452979,
        5814003, 6188394, 6575753, 6975557, 7387130, 7809777, 8242697,
        8685051, 9136044, 9594912, 10060973, 10533607, 11012320, 11496714,
        11986479, 12481395, 12980460, 13485717,
    ]),
    ('2.539', '2.178', '1.48', '.5', 6, [
        -8661931, -8722425, -8782919, -8843413, -8887889, -8916215, -8928711,
        -8925093, -8905490, -8869873, -8818345, -8750743, -8667318, -8567808,
        -8452370, -8320927, -8173632, -8010581, -7831740, -7636986, -7426410,
        -7200048, -6958003, -6700533, -6427316, -6138438, -5834263, -5514696,
        -5179846, -4829530, -4464231, -4083847, -3688396, -3278178, -2852967,
        -2413383, -1959212, -1490794, -1007892, -510860, 0, 524524,
        1062408, 1614017, 2179100, 2757035, 3347757, 3951103, 4566703,
        5194832, 5835311, 6487244, 7150802, 7825579, 8511545, 9208717,
        9916508, 10635205, 11364128, 12103245, 12852469, 13611658, 14380754,
        15160342, 15949569, 16748946, 17558344, 18367742, 19177140, 19986538,
        20795936, 21605334, 22414732, 23224130, 24033528, 24842926, 25652324,
        26461722, 27271120, 28080518, 28889916,
    ]),
]

with TemporaryDirectory() as directory:
    exe = Path(directory)/'checker'
    run(['g++', '-O3', '-std=c++17', '-fsanitize=undefined',
         '-fno-sanitize-recover=all', Path(__file__).with_suffix('.cpp'),
         '-o', exe], check=True)
    for width, alpha, price, theta, grid, data in tests:
        assert 0 < Q(theta) <= 1 and Q(price) >= 0
        source,w = tables(Q(width), Q(alpha), data, theta, grid)
        result = run([exe], input=source, text=True, stdout=PIPE, check=True)
        margin = check([list(map(int,line.split())) for line in result.stdout.splitlines()], w) - Q(price)
        print('Half-window comparison at floor, price, score, minimum margin in millionths',
              width, price, alpha, margin*10**6//1, flush=True)
        assert margin>0
