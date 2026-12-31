"""Two-point lower bound for M: best value over b of (Bayes risk between the constants 0 and b on a block of length b)/b."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
def rho(t): return t*t*(1-quad(lambda z: np.tanh(t*t+t*z)*np.exp(-z*z/2)/np.sqrt(2*np.pi), -12, 12, epsabs=1e-13)[0])
value = lambda t: rho(t)/(4**(1/3)*t**(2/3))
r = minimize_scalar(lambda t: -value(t), bounds=(.3, 3), method='bounded')
print(f"tau={r.x:.4f} b={(4*r.x**2)**(1/3):.4f} bound={-r.fun:.6f}   at b=3/2: {value((1.5**3/4)**.5):.6f}")
