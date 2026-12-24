"""fits.png: four failures, each on the draw where the failing rule has its median loss. Usage: fits.py OUT"""
import csv,gzip,os,subprocess,sys
import numpy as np
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
out=sys.argv[1];os.environ['WIDTH_SOLVER']=out+'/width'
import plot
from plot import INK,MUTE,GRID,RULES,L
src=open('residual.py').read().replace('main(*sys.argv[1:5],len(sys.argv)>5)','');exec(src)
color={s:c for s,c,_ in RULES}
fig,ax=plt.subplots(2,2,figsize=(10,6.2))
for a,(s,k,n) in zip(ax.flat,[('adaptive residual',2,500),('adaptive residual',12,500),('string slope',12,500),('mixed slope',13,2000)]):
    l=L(s,'1',n,k);r=int(np.argsort(l)[250])
    x=np.fromfile(f'{out}/x_{k}_{n}')[2:].reshape(500,-1)[r,:n]
    e=subprocess.run([out+'/slopes',out,str(k),str(n),'3'],env={**os.environ,'SHOW':str(r+1)},capture_output=True,text=True,check=True).stderr
    e={t.split(',')[1]:np.array(t.split(',')[2:],float) for t in e.splitlines() if t.startswith('1,')}
    if s=='adaptive residual':
        c,kk,d,B,K=design(x,1.);cnt=np.bincount((x*128).astype(int),minlength=128).tolist()
        cuts,knots,_=adaptive.select((cnt,kk,d,B,K),geometry='haar',charge=6);e[s]=cuts/128
        for i,z in enumerate(knots[1:-1]):a.axvline(z/128,color=MUTE,lw=1,ls=(0,(4,3)),label='trend boundary' if i==0 else None)
    F=np.fromfile(f'{out}/law_{k}')[1:];g=np.linspace(0,1,513);a.plot((g[1:]+g[:-1])/2,np.diff(F[::32])*512,color='#a8a8a8',lw=2,label='density')
    for name,c in(('spline',INK),(s,color[s])):
        H=np.histogram(x,e[name])[0]/n/np.diff(e[name]);t=e[name]
        a.stairs(H,t,baseline=0,color=c,lw=1.6,label={'spline':'spline pilot'}.get(name,name))
    a.set_title(f'law {k}, n = {n}: loss {l[r]:.3f} against {L("spline","1",n,k)[r]:.3f}',fontsize=9.5,loc='left');a.set_xlim(0,1);a.set_ylim(0,1.3*a.get_ylim()[1]);a.tick_params(length=0);a.legend(framealpha=1,facecolor='white',edgecolor='none',fontsize=8,loc='upper right',ncol=2)
fig.tight_layout();fig.savefig('fits.png',dpi=170)
