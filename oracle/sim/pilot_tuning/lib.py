import numpy as np
NM=['cv','ise','slope','w3','q2','loss','scv','wcv','nb','w3c5','w3c3','qcv']
FAM='KLSCQ'
def load(p):
    b=open(p,'rb').read();n,R,NL,F,G=np.frombuffer(b,'i4',5);lv=np.frombuffer(b,'f4',2*NL,20).reshape(NL,2)
    a=np.frombuffer(b,'f4',offset=20+8*NL).reshape(R,NL*F+2).astype(float)
    x=a[:,2:].reshape(R,NL,F);return dict(n=int(n),R=int(R),fam=lv[:,0].astype(int),t=lv[:,1].astype(float),orc=a[:,0],onb=a[:,1],**{k:x[:,:,i] for i,k in enumerate(NM[:F])})
