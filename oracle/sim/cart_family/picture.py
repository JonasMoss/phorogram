"""One sample, CART against the taut string. python picture.py OUT.png [SEED]
f(x)=2x, cuts on a mesh of 1/M. CART: largest T^2/(pq), grown fully, then pruned
with the price that has the least loss for this sample. String: largest T, stop at T<=0."""
import sys, numpy as np
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
n, M = 150, 100; x = np.arange(M+1)/M
def T(S,a,b):
    i=np.arange(a+1,b); p=(i-a)/(b-a); return i,p,S[a]+(S[b]-S[a])*p-S[i]
def string(S,a=0,b=M):
    if b-a<2: return []
    i,p,t=T(S,a,b)
    if t.max()<=1e-12: return []
    c=i[t.argmax()]; return string(S,a,c)+[c]+string(S,c,b)
def cart(S,lam,a=0,b=M):
    """best pruning value, cuts, and (a,b,cut) of kept splits; price per cut lam * height/n"""
    if b-a<2: return 0,[],[]
    i,p,t=T(S,a,b); j=(t*t/(p*(1-p))).argmax(); c=i[j]; w=(b-a)/M
    g=t[j]**2/(p[j]*(1-p[j])*w)-lam*(S[b]-S[a])/n/w
    L,R=cart(S,lam,a,c),cart(S,lam,c,b); v=g+L[0]+R[0]
    return (v,L[1]+[c]+R[1],[(a,b,c)]+L[2]+R[2]) if v>0 else (0,[],[])
def loss(S,cuts):
    e=np.array([0]+cuts+[M]); w=np.diff(e)/M; h=np.diff(S[e])/w; P=np.diff(x[e]**2)
    return (h*h*w).sum()-2*(h*P).sum()+4/3
def sample(seed):
    X=np.sqrt(np.random.default_rng(seed).random(n)); S=np.searchsorted(np.sort(X),x,side="right")/n
    s=string(S); best=min((cart(S,l) for l in np.arange(0,16,.5)),key=lambda r:loss(S,r[1])); return S,s,best
def pick(S,best):
    """a kept CART split whose cut is above the chord, longest bin"""
    r=[]
    for a,b,c in best[2]:
        i,p,t=T(S,a,b)
        if t[c-a-1]<0 and t.max()>0: r.append((b-a,a,b,c,i[t.argmax()]))
    return max(r) if r else None
if __name__=="__main__":
    seed=int(sys.argv[2]) if len(sys.argv)>2 else 0
    S,s,best=sample(seed); c=best[1]; k=pick(S,best)
    O,B,INK,MUT,G="#eb6834","#2a78d6","#0b0b0b","#52514e","#c3c2b7"
    plt.rcParams.update({"font.size":10,"axes.spines.top":False,"axes.spines.right":False,"axes.edgecolor":G,"xtick.color":MUT,"ytick.color":MUT,"text.color":INK,"axes.labelcolor":MUT,"axes.titlesize":11})
    fig,ax=plt.subplots(3,2,figsize=(10.5,10.8),sharey="row",facecolor="#fcfcfb"); Y=S-x
    _,a,b,cc,cs=k; m=slice(a,b+1); chord=lambda i:Y[a]+(Y[b]-Y[a])*(i-a)/(b-a)
    for q,(col,cut,cuts,name) in enumerate([(O,cc,c,"CART"),(B,cs,s,"Taut string")]):
        A=ax[0,q]; A.plot(x[m],Y[m],color=MUT,lw=1.5,marker="o",ms=3); A.plot([x[a],x[b]],[Y[a],Y[b]],color=INK,lw=1,ls=(0,(4,3)))
        A.plot([x[cut]]*2,[Y[cut],chord(cut)],color=col,lw=2.5); A.plot(x[cut],Y[cut],"o",color=col,ms=9,mec="#fcfcfb",mew=1.5,zorder=5)
        A.set_title(["CART: farthest from the chord on either side,\nwith a bonus near the ends","Taut string: farthest below the chord"][q],loc="left")
        A=ax[1,q]; A.plot(x,Y,color=MUT,lw=1); e=[0]+cuts+[M]; A.plot(x[e],Y[e],color=col,lw=2,marker="o",ms=6,mec="#fcfcfb",mew=1)
        A.axvspan(x[a],x[b],color="#e9e8e2",zorder=0,lw=0); A.set_title([f"All cuts after pruning: {len(cuts)}, on both sides of the data",f"All cuts, no pruning: {len(cuts)}, all along the underside"][q],loc="left")
        A=ax[2,q]; h=np.diff(S[e])/np.diff(x[e]); A.stairs(h,x[e],fill=True,color=col,alpha=.18,lw=0); A.stairs(h,x[e],color=col,lw=2); A.plot([0,1],[0,2],color=INK,lw=1,ls=(0,(4,3)))
        A.set_title(f"Slopes of those lines = histogram. Loss {loss(S,cuts):.3f}",loc="left"); A.set_xlabel("x"); A.text(.60,1.08,"true density",ha="left",va="top",color=INK,fontsize=9)
    ax[0,0].set_ylabel("one bin: $F_n(x)-x$"); ax[1,0].set_ylabel("whole sample: $F_n(x)-x$"); ax[2,0].set_ylabel("density")
    fig.suptitle("The same data, the same recursion, a different place to cut",x=.012,ha="left",fontsize=14,weight="bold")
    fig.text(.012,.008,f"One simulated sample picked to show the difference, $n={n}$, $f(x)=2x$. Dashed line on top: the chord. Shaded: the bin of the top row. CART has the best price for this sample.",fontsize=8.5,color=MUT)
    fig.tight_layout(rect=(0,.02,1,.975),h_pad=2); fig.savefig(sys.argv[1],dpi=200)
