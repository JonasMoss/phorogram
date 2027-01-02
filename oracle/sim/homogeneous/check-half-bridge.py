"""Two half-window score certificate for homogeneous-gap.md §10."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from runpy import run_path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled.")

parser = ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=1, help="concurrent C++ checks")
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be positive")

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
    ('1.532', '2.7054', '0', '.805', 8, [
        -4282120, -4285403, -4272393, -4258656, -4239073, -4213355, -4181831,
        -4144192, -4100819, -4051408, -3996312, -3935300, -3868624, -3796143,
        -3718058, -3634369, -3545144, -3450417, -3350286, -3244848, -3134167,
        -3018313, -2897379, -2771487, -2640759, -2505365, -2365230, -2220702,
        -2071713, -1918654, -1761422, -1600347, -1435511, -1267046, -1095103,
        -919927, -741680, -560370, -376298, -189500, 0, 192015,
        386583, 583720, 783547, 986111, 1191856, 1400985, 1614012,
        1831402, 2053856, 2282139, 2517079, 2759619, 3010617, 3271136,
        3542099, 3824320, 4118594, 4425554, 4745621, 5079198, 5426378,
        5787053, 6161082, 6547922, 6947165, 7358035, 7779873, 8211805,
        8653067, 9102821, 9560336, 10024949, 10496014, 10973106, 11455782,
        11943803, 12436936, 12933346, 13438133,
    ]),
    ('1.9', '3.027', '0', '.74', 6, [
        -6639298, -6623633, -6599930, -6567910, -6527658, -6479459, -6422900,
        -6358246, -6285628, -6204710, -6115848, -6018994, -5914037, -5801200,
        -5680380, -5551717, -5415269, -5270935, -5118901, -4959178, -4791836,
        -4617005, -4434824, -4245105, -4048078, -3843837, -3632584, -3414316,
        -3189223, -2957247, -2718718, -2473641, -2222209, -1964589, -1700823,
        -1431139, -1155758, -874843, -588475, -296823, 0, 301713,
        607967, 918938, 1234238, 1554127, 1878076, 2206209, 2538392,
        2874594, 3214976, 3559440, 3908499, 4262317, 4620969, 4985024,
        5354899, 5731208, 6114627, 6505872, 6905887, 7315681, 7735918,
        8167548, 8611641, 9068907, 9540111, 10026052, 10527171, 11043945,
        11576557, 12125016, 12689217, 13268899, 13863568, 14472717, 15095567,
        15731423, 16370243, 17009097, 17688176,
    ]),
    ('1.9', '2.868', '.2', '.74', 6, [
        -6672245, -6656134, -6632246, -6599596, -6559065, -6510572, -6453222,
        -6388178, -6315373, -6233282, -6144214, -6046901, -5941182, -5827727,
        -5706222, -5577059, -5439975, -5294707, -5141901, -4981297, -4813184,
        -4637718, -4454694, -4264026, -4066261, -3860910, -3648585, -3429311,
        -3203400, -2970175, -2730602, -2484452, -2231957, -1973328, -1708211,
        -1437216, -1160472, -878252, -590936, -297979, 0, 303007,
        610119, 922096, 1239047, 1559393, 1884353, 2213702, 2547297,
        2884159, 3225197, 3569900, 3919575, 4273401, 4631907, 4995979,
        5365272, 5740855, 6123816, 6513741, 6912471, 7320247, 7738960,
        8168476, 8610359, 9064742, 9533343, 10016271, 10514570, 11028402,
        11558130, 12103692, 12665213, 13242432, 13834812, 14441953, 15062960,
        15697202, 16333677, 16970185, 17649070,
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

def verify(exe, source, w, width, price, alpha, theta, grid):
    result = run([exe], input=source, text=True, stdout=PIPE, check=True)
    margin = check([list(map(int,line.split())) for line in result.stdout.splitlines()], w) - Q(price)
    if Q(width)==Q('1.532'):
        # Preserve curvature when contracting z before g.
        b, c, t = Q('.62'), Q('.3535'), Q(theta)
        assert t-1+2*b-b*b-(1-b*b-2*t)**2/(4*t)>c
        credit = c*(1-sum(Q(p*z*z,T**3) for z,p in norm(grid)))
        assert credit>Q('.0005305')
        target = '2.705712'
        assert Q(target)>Q(alpha)
        margin += credit - 2*(Q(target)-Q(alpha))
        alpha = target
    print('Half-window comparison at floor, price, score, minimum margin in millionths',
          width, price, alpha, margin*10**6//1, flush=True)
    assert margin>0


with TemporaryDirectory() as directory, ThreadPoolExecutor(args.jobs) as pool:
    exe = Path(directory)/'checker'
    run(['g++', '-O3', '-std=c++17', '-fsanitize=undefined',
         '-fno-sanitize-recover=all', Path(__file__).with_suffix('.cpp'),
         '-o', exe], check=True)
    # Generate the rational inputs serially. Only independent cases run in parallel.
    pending = []
    for width, alpha, price, theta, grid, data in tests:
        assert 0 < Q(theta) <= 1 and Q(price) >= 0
        source,w = tables(Q(width), Q(alpha), data, theta, grid)
        pending.append(pool.submit(verify, exe, source, w, width, price, alpha, theta, grid))
    for task in pending:
        task.result()
