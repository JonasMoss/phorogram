"""Tables from the output of menus.cpp. python3 menus.py FILE..."""
import sys, collections, numpy as np
D = collections.OrderedDict()
for f in sys.argv[1:]:
    lines = open(f).read().split('\n')[:-1]
    for l in lines:
        a = l.split()
        if len(a) == 6: D.setdefault((f, int(a[0]), a[2]), collections.OrderedDict()).setdefault(int(a[3]), []).append((float(a[4]), float(a[5])))
for f in sys.argv[1:]:
    for per in sorted({k[1] for k in D if k[0] == f}, reverse=True):
        print(f.split('/')[-1], 'mesh 1/%d' % per)
        for (g, q, name), v in D.items():
            if g != f or q != per: continue
            Ls = list(v); n = min(len(v[l]) for l in Ls)
            e = np.array([[x[1] for x in v[l][:n]] for l in Ls])
            m = e.mean(1); d = np.diff(e, axis=0)
            print('%-9s n %d' % (name, n), *['%.4f' % x for x in m], ' se %.4f' % (e[-1].std()/n**.5),
                  ' last steps', *['%.4f(%.0f)' % (x.mean(), 1e4*x.std()/n**.5) for x in d[-3:]])
