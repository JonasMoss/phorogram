# usage: python3 state_table.py out1 out2 ...   (output of ./state with the same L)
import sys, numpy as np
C={}; D={}; fail=0; n=0
for f in sys.argv[1:]:
    for x in open(f):
        w=x.split()
        if w[0]=='fail': fail+=1; continue
        if w[-3][0]!='r': continue                      # unfinished line
        n+=1; i=2
        while i<len(w):
            s=float(w[i][1:])
            if w[i][0]=='s': C.setdefault(s,[]).append([int(a) for a in w[i+1:i+6]]); i+=6
            else: D.setdefault(s,[]).append([float(w[i+1]),float(w[i+2])]); i+=3
print('samples',n,'no chain',fail)
for s in C:
    a=np.array(C[s]); q=lambda j: '%.2f/%d'%(a[:,j].mean(),np.quantile(a[:,j],.95))
    d=np.array(D[s]); e=np.abs(d[d[:,1]<s*s,0])/s; g=np.abs(d[:,0])/s
    print('| %g | '%s+' | '.join(q(j) for j in range(5))+' | %d of %d | '%(len(e),n)+' / '.join('%.2f'%np.quantile(e,p) for p in(.5,.9,.95,.99))+' |')
