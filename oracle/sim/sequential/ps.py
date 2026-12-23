import sys,time;from seq import *
n,sec=int(sys.argv[1]),float(sys.argv[2]);rng=np.random.default_rng(n+1);I=(1.5**(5/3)-.5**(5/3))*.6;A=[];t0=time.time();K=pre(n)
while time.time()-t0<sec:
    X=np.sort(Q(rng.random(n)));s=online(X);A.append([loss(K,X),loss(s,X),(np.diff(np.searchsorted(X,s))>0).sum()])
A=np.array(A);c=n**(2/3)/I;m=A.mean(0);se=A.std(0)/len(A)**.5;d=(A[:,1]-A[:,0]);print(n,len(A),'pre %.3f+-%.3f seq %.3f+-%.3f bins %.0f'%(m[0]*c,se[0]*c,m[1]*c,se[1]*c,m[2]))
