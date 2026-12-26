# Writes notes/cart-one-bin.png and notes/cart-choice.png
import numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt, os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),"../../../notes/")
INK,MUT,GRID,BL,OR="#191919","#666666","#e4e4e4","#257de0","#f47230"
plt.rcParams.update({"font.size":12,"text.color":INK,"axes.edgecolor":GRID,"xtick.color":MUT,"ytick.color":MUT,"axes.labelcolor":MUT,"axes.spines.top":False,"axes.spines.right":False})
# one bin of length 3 in the local model: signal sqrt a and noise Z at every cut
# the first seed where the CART cut has noise of size 2 to 2.5 (the mean over many bins is 1.9) and the two cuts are apart
n=1500; l=3.
for seed in range(1000):
  rng=np.random.default_rng(seed)
  W=np.r_[0,np.cumsum(rng.normal(size=n))*np.sqrt(l/n)]; p=np.arange(n+1)/n; R=W-p*W[-1]
  k=slice(15,n-14); q=p[k]; s=np.sqrt(l*q*(1-q)); sig=l*s/2; Z=R[k]/s
  c=np.argmax((sig-Z)**2); g=np.argmax(sig**2-Z**2)
  if 2<abs(Z[c])<2.5 and .1<q[c]<.4 and .45<q[g]<.65 and abs(Z).max()<3: break
print("seed",seed,"CART: cut %.3f signal %.2f noise %.2f | greedy: cut %.3f signal %.2f noise %.2f"%(q[c],sig[c],Z[c],q[g],sig[g],Z[g]))
f,a=plt.subplots(figsize=(9,4.8)); a.plot(q,Z,color="#9a9a9a",lw=1.3); a.plot(q,sig,color=INK,lw=2); a.axhline(0,color=GRID,lw=1,zorder=0)
for i,co in((c,OR),(g,BL)):
    a.plot([q[i]]*2,[Z[i],sig[i]],color=co,lw=2.5); a.plot(q[i],Z[i],"o",color=co,ms=9,mec="white",mew=2)
a.set_xlabel("position of the cut in the bin"); a.set_xlim(0,1); a.set_yticks(range(-3,4)); a.set_ylim(min(Z.min(),0)-.5,max(Z.max(),sig.max())+.5); a.set_ylabel("size")
f.text(.07,.955,"The same bin and the same noise, two different cuts",fontsize=15,weight="bold"); f.text(.07,.905,"Simulated bin of length 3. CART takes the largest gap between signal and noise. Greedy takes noise near zero.",color=MUT,fontsize=11)

def lab(x,y,t,co=INK,**k): a.text(x,y,t,color=co,fontsize=11.5,**k)
lab(.70,sig[int(.7*len(q))]+.18,"signal"); 
j=int(.80*len(q)); lab(q[j],Z[j-20:j+90].min()-.3,"noise",MUT)
r=q[c]>.8; lab(q[c]+(-.015 if r else .015),Z[c]-.05,"CART: noise %.1f"%Z[c],ha="right" if r else "left",va="center"); lab(q[g]+.015,Z[g]-.05,"greedy: noise %.1f"%(Z[g]+0.),va="center")
f.subplots_adjust(left=.07,right=.98,top=.86,bottom=.13); f.savefig(D+"cart-one-bin.png",dpi=160); plt.close(f)
# cost against the number of random candidates, from random-candidates.md and grow-and-prune.md
M=[1,2,4,16,64]; G=[1.149,.723,.583,.419,0.3415]; C=[.898,.854,.869,.958,1.03]
f,a=plt.subplots(figsize=(9,4.8)); x=np.arange(5)*1.
x=np.log2(M)
for y,t in((.825,"equal bins 0.825"),(.664,"taut string 0.664"),(.220,"best possible 0.220")):
    a.hlines(y,-.2,6.02,color="#9a9a9a",lw=1.2,ls=(0,(5,4)),zorder=0); a.text(6.12,y,t,color=MUT,fontsize=11,va="center")
a.plot(x,C,color=OR,lw=2.2,marker="o",ms=8,mec="white",mew=1.5); a.plot(x,G,color=BL,lw=2.2,marker="o",ms=8,mec="white",mew=1.5)
a.text(6.12,C[-1],"CART, perfect pruning",fontsize=11.5,va="center",weight="bold"); a.text(6.12,G[-1],"greedy, $f$ known",fontsize=11.5,va="center",weight="bold")
a.set_xticks(x); a.set_xticklabels(M); a.set_xlim(-.2,8.1); a.set_ylim(0,1.25); a.spines["bottom"].set_bounds(-.2,6.05); a.set_xlabel("random cuts to choose from in each bin",x=.38); a.set_ylabel("loss constant $C$"); 
f.text(.07,.955,"More choice helps greedy and hurts CART",fontsize=15,weight="bold"); f.text(.07,.905,"Simulation in the local model. The pruning of CART knows $f$ and the noise, so no real pruning can do better.",color=MUT,fontsize=11)
f.subplots_adjust(left=.07,right=.98,top=.86,bottom=.13); f.savefig(D+"cart-choice.png",dpi=160)
