# Fixed-offset risk predictions

[The fixed-offset draft](../../notes/critical-curve.md) gives the following
predictions for the continuum model. Here $r$ is the preferred long-bin
width divided by $(L/n)^{1/3}$. It is constant for densities of the form
$(a+bt)^2$ on the positive branch. The dots show half of the transition
from three times the risk floor to the floor itself.

![Predicted risk by price offset for three constant width factors](curve.png)

| Width factor | Midpoint offset | Risk / floor at offset zero |
|---:|---:|---:|
| 1 | −3.471071 | 1.245272 |
| 2 | −2.084776 | 1.454205 |
| 4 | −0.698482 | 1.787225 |

Run `python3 curve.py` here with NumPy, SciPy and Matplotlib.
The script plots the closed form and checks it against a numerical
solution of the radial equation $v''=2t e^{-y}v$. It sets $v(0)=0$,
$v'(0)=1$ and recovers the transform by dividing by $v'(52)$, using
52 as a numerical approximation to infinity. The maximum absolute
disagreement in the mark probability over 69 checks was below $10^{-10}$.
It also checks the predicted horizontal shifts and monotonicity on
a grid. These checks concern the last transform calculation only.
The earlier [finite-grid experiment](README.md) studies different
endpoint constraints.
