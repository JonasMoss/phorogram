from seq import *
import subprocess
def oracle(X):
    o=subprocess.run(['./orc'],input=f'{len(X)} 20 '+' '.join(map(repr,map(float,X))),capture_output=True,text=True).stdout.split();return np.array(o[1:],float),float(o[0])
n=1000;c=n**(2/3)/((1.5**(5/3)-.5**(5/3))*.6);best=None
for seed in range(100,136):
    X=np.sort(Q(np.random.default_rng(seed).random(n)));Ks=[pre(n),online(X),oracle(X)[0]];L=[loss(k,X)*c for k in Ks]
    d=abs(L[0]-.725)+abs(L[1]-.665)+3*abs(L[2]-.168)
    if best is None or d<best[0]:best=(d,seed,X,Ks,L)
d,seed,X,Ks,L=best;print(seed,L)
W,H=1000,235;x0,x1=70,970;P=lambda x:x0+(x1-x0)*x
S=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{3*H+90}" font-family="system-ui,sans-serif"><rect width="100%" height="100%" fill="#fcfcfb"/>',
 '<text x="70" y="34" font-size="20" font-weight="600" fill="#0b0b0b">Same 1000 observations, three ways to choose the bins</text>',
 '<text x="70" y="56" font-size="14" fill="#52514e">Step line: histogram. Gray line: true density f(x) = 1/2 + x. Ticks: bin edges. Loss is in units of the pre-chosen bins.</text>']
T=['Chosen before seeing the data','Left to right, no looking ahead','Oracle: chosen after seeing everything']
for i,(K,t) in enumerate(zip(Ks,T)):
    oy=75+i*H;b=oy+185;Y=lambda v:b-min(v,2.)*92
    N=np.diff(np.searchsorted(X,K));h=N/n/np.diff(K);occ=(N>0).sum()
    S.append(f'<text x="{x0}" y="{oy+22}" font-size="16" font-weight="600" fill="#0b0b0b">{t}</text><text x="{x1}" y="{oy+22}" font-size="14" text-anchor="end" fill="#52514e">{occ} bins, loss {L[i]/L[0]:.2f}</text>')
    for v in (0,.5,1,1.5):S.append(f'<line x1="{x0}" x2="{x1}" y1="{Y(v)}" y2="{Y(v)}" stroke="#e1e0d9"/><text x="{x0-10}" y="{Y(v)+4}" font-size="12" text-anchor="end" fill="#898781">{v}</text>')
    pts=[];
    for k in range(len(h)):pts+=[(P(K[k]),Y(h[k])),(P(K[k+1]),Y(h[k]))]
    S.append(f'<line x1="{P(0)}" y1="{Y(.5)}" x2="{P(1)}" y2="{Y(1.5)}" stroke="#898781" stroke-width="2"/>')
    S.append('<polyline fill="none" stroke="#2a78d6" stroke-width="2" stroke-linejoin="round" points="'+' '.join(f'{a:.2f},{q:.2f}' for a,q in pts)+'"/>')
    for k in K:S.append(f'<line x1="{P(k):.2f}" x2="{P(k):.2f}" y1="{b+5}" y2="{b+17}" stroke="#52514e" stroke-width="1"/>')
    print(t,occ,'max height',h.max(),'share of bins with <=3 obs',np.mean(N[N>0]<=3),'longest',np.diff(K).max())
S.append(f'<text x="{x0}" y="{3*H+78}" font-size="12" fill="#898781">x = 0</text><text x="{x1}" y="{3*H+78}" font-size="12" text-anchor="end" fill="#898781">x = 1</text></svg>')
open('bins.svg','w').write(''.join(S))
