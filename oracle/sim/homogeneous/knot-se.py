"""Monte Carlo secant means and standard errors."""
import numpy as np
import sys
a=np.loadtxt(sys.argv[1],delimiter=',',skiprows=1)
for q in np.unique(a[:,1]):
    v=a[a[:,1]==q,2]
    print(f"{q:6.3f} {len(v):4} {v.mean():.6f} {v.std(ddof=1)/np.sqrt(len(v)):.6f}")
