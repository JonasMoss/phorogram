import sys,subprocess;from seq import *
n,R,q=map(int,sys.argv[1:4]);c=n**(2/3)/((1.5**(5/3)-.5**(5/3))*.6);rng=np.random.default_rng(77);Xs=[np.sort(Q(rng.random(n))) for _ in range(R)]
o=subprocess.run(['./orc'],input='\n'.join(f'{n} {q} '+' '.join(map(repr,map(float,X))) for X in Xs),capture_output=True,text=True).stdout.split('\n')
A=[]
for X,l in zip(Xs,o):
    K=np.array(l.split(),float);N=np.diff(np.searchsorted(X,K[1:]-1e-12,side='right'));A.append([K[0]*c,(np.diff(np.searchsorted(X,K[1:]))>0).sum(),(np.diff(np.searchsorted(X,K[1:]))==1).sum()])
A=np.array(A);print(n,'q',q,'oracle loss %.4f +- %.4f bins %.1f single %.1f'%(A[:,0].mean(),A[:,0].std()/R**.5,A[:,1].mean(),A[:,2].mean()))
