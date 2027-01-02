import numpy as np,glob
K=["hindsight","BCV","lag4 a=3","lag2 a=1","intrinsic c=1 corr","intrinsic c=2 corr","intrinsic c=4 corr","spline c=1","spline c=2","spline c=4","spline c=1 corr","energy (own A)","8n rule","LSCV"]
print("| density | $m_0$ | $n$ | "+" | ".join(K)+" |\n|"+"---|"*(len(K)+3))
for d in("normal","beta22","tent","bimodal"):
  for m in(20,60):
    Z=[np.load(f) for f in glob.glob("out/%s_%d_*.npz"%(d,m))]; o=np.vstack([z["o"] for z in Z]); n=list(Z[0]["names"])
    print("| %s | %d | %.1e | "%(d,m,Z[0]["n"])+" | ".join("%.2f (%.2f)"%(o[:,n.index(k)].mean(),o[:,n.index(k)].std()/len(o)**.5) for k in K)+" |")
