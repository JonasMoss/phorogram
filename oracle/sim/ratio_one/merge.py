# usage: python3 merge.py out_L (mode 1): share of samples where two starting heights lead to the same knot
import numpy as np,sys
for f in sys.argv[1:]:
    L=float(f.split('_')[1]); r=L**1.5; xs=[0,1,2,4,8,16]+[a*r for a in(.05,.1,.2,.3,.4,.5,.6,.7,.8,1.)]
    R=np.array([x for x in [[float(x) for x in l.split()] for l in open(f)] if len(x)>100]); M=R[:,35:].reshape(len(R),7,16); print(f,len(M))
    for s in range(1,16): 
        ok=(M[:,2,0]>=0)&(M[:,2,s]>=0); print('  x/L^1.5=%.4f same knot at L/4,L/2,3L/4: '%(xs[s]/r),np.round((M[ok][:,:3,0]==M[ok][:,:3,s]).mean(0),3))
