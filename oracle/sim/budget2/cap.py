"""Table of cap.cpp. Arguments: a directory with rows new_LAW_N (the 16 laws here) and old_LAW_N (the 12 of ../budget)."""
import collections,csv,sys
import numpy as np
S=['string']+[f'{c} {r}' for r in('cosine','mixed') for c in(1,2,4,6)]
print('Mean loss over that of the spline histogram, 500 draws, lambda = 1. Number: at most that many times n^{1/3} cosines, with x and x^2.')
for w,laws in(('new',range(1,17)),('old',(1,2,3,4,6,7,8,9,11,12,13,14))):
    for n in(500,2000):
        print(f'\n{"The 16 laws of SPEC.md" if w=="new" else "The 12 laws of the first benchmark"}, n={n}\n{"law":>6}'+''.join('%10s'%s for s in S)+'   all terms used: 1, 4');T=[]
        for k in laws:
            D=collections.defaultdict(list)
            for r in csv.reader(open(f'{sys.argv[1]}/{w}_{k}_{n}')):D[r[3]].append(float(r[4]))
            assert len(D['spline'])==500;T.append([np.mean(D[s])/np.mean(D['spline']) for s in S])
            print('%6d'%k+''.join('%10.2f'%z for z in T[-1])+'   %.2f, %.2f'%(len(D['1 full'])/500,len(D['4 full'])/500))
        T=np.array(T)
        for a,b in(('median',np.median(T,0)),('max',T.max(0))):print('%6s'%a+''.join('%10.2f'%z for z in b))
        print('<=1.25'+''.join('%10d'%z for z in (T<=1.25).sum(0)))
