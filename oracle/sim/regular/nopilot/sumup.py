import numpy as np,glob,sys
for d in("normal","beta22","tent","bimodal"):
  for m in sys.argv[1:]:
    fs=glob.glob("out/%s_%s_*.npz"%(d,m))
    if not fs: continue
    Z=[np.load(f) for f in fs]; o=np.vstack([z["o"] for z in Z]); s=np.vstack([z["s"] for z in Z]); print("\n",d,m,"n=%.2e r=%.3f reps=%d"%(Z[0]["n"],Z[0]["r"],len(o)), "rho LSCV %.2f energy %.2f"%(-(1+3*Z[0]["r"])**-.5,(1+3*Z[0]["r"])**-.5))
    for i,k in enumerate(Z[0]["names"]): print("%-22s %6.3f (%.3f) m/m0 %.2f sd %.2f"%(k,o[:,i].mean(),o[:,i].std()/len(o)**.5,s[:,i].mean(),s[:,i].std()))
