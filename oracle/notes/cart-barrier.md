# A low midpoint and two Brownian survival factors

*Computer-assisted paper argument, Brownian model, awaiting review.*

The [coupled layers](cart-layers.md) also apply at lengths $l\ge7$. At length 33 the guaranteed unscaled noise payment through $(7/4)^2$ rises from 0.0455 to 0.1261. The key is to use the observed midpoint in the [crossing argument](cart-midpoint.md#1-a-distant-split-with-little-noise). We can integrate the resulting barrier without subtracting a worst-case probability of a distant winner.

## 1. A boundary with one junction

Write $Z_0=-z$ at the midpoint, $y=2|p-1/2|$, $u=2y/(1-y)$, $H=\sqrt{1+u}$ and $B(u)=HZ(p)-Z_0$ as in the midpoint argument. Let $a\le A=l^{3/2}/4$ be a nonnegative lower bound. Fix a radius $0<r\le7/4$. A partial payment below $r^2$ requires a signed winner with $|Z_*|<r$, since a switch pays at least $A^2/6$. For $0<d\le1/2$ put
$$
 t=2d/(1-d),\quad H_d=\sqrt{1+t},\qquad
 b=a d^2/2-r(H_d-1).
$$
If $z\ge r+a d^2/2$ and $b>0$, such a winner must hit the following boundary on one of the two sides,
$$
 B(u)\ \ge\ \begin{cases}
 b&u\le t,\\
 bu/t&u\ge t .
 \end{cases}
$$
Indeed on the near part $B(u)\ge z-rH_d$. On the far part the signed winner beats the midpoint, so the earlier crossing comparison gives $B(u)/u\ge a d(1-d)/4-r/(H_d+1)=b/t$.

On a free bridge the two residual motions are independent Brownian motions conditional on the midpoint. Extend each motion after time 2, which can only decrease survival. Write $x=b/\sqrt t$. Given $B(t)=w<b$, the probability of staying below $b$ up to $t$ is $1-\exp(-2b(b-w)/t)$ by reflection. From $t$ onwards an independent increment must stay below a line of slope $b/t$ and starting height $b-w$. Its infinite-horizon survival is the same expression, by the Brownian hitting probability with constant negative drift. Equivalently invert time and apply pinned reflection again. Thus one side survives with probability
$$
 f(x)=\int_{-\infty}^x\phi(v)(1-e^{-2x(x-v)})^2\,dv
     =1-3\overline\Phi(x)+e^{4x^2}\overline\Phi(3x).
$$
This is increasing by the survival interpretation. Use both sides, giving $f(x)^2$. An alternative for $z\ge r\sqrt3$ keeps both motions below $z-r\sqrt3$ up to time 2, giving $[2\Phi((z-r\sqrt3)/\sqrt2)-1]^2$.

## 2. Earlier caps and selected nodes

Take the maximum of all available bounds at $z$, or zero if none applies. Call this $g_r(z)$. It is nondecreasing and vanishes for $z<r$. With $r_i\le r_j=r$, impose the earlier cap $Z_0\le r_i$ and, optionally, the [raw maximum cap](cart-wedge.md#2-the-joint-test) $W\le w_i$ with $W=\max Y$ and $w_i=r_i+0.134(A_+-r_i)$ rounded upwards. Failure at layer $j$ implies the analogous cap at $j$.

Given the midpoint, each survival event is decreasing in the remaining path. Further upper tests can only increase its probability by bridge association. Now average the lower bound $g_r(-Z_0)$, itself decreasing in the path. Association conditional on $Z_0\le r_i$ again allows us to drop all other upper tests. This gives the coefficient
$$
 \alpha_{ji}\ \ge\ \frac{\int g_{r_j}(z)\phi(z)\,dz}{\Phi(r_i)}
$$
where $\alpha_{ji}$ denotes the actual conditional chance of paying layer $j$ inside cap $i$. An alternative is $F(-r_j)/\min(F(w_i),\Phi(r_i))$, since $W\le-r_j$ suffices and is inside both caps. Omit the raw cap for lengths from 96 onwards.

For precision about selection, reconstruct the signed address by the [exterior procedure](cart-signed.md#3-why-this-applies-at-a-selected-node). At fixed core and exterior, condition also on the midpoint for the first comparison, including cap $i$ among the upper tests. The free conditional survival probabilities now use the given midpoint and the two core pins. Multiply by the acceptance probabilities before summing. On the realized path these free probabilities have liminf at least the corresponding open-event probabilities on the full pinned bridge, by coupling the two halves and taking strict survival on $[0,2]$. The same reasoning works with a chosen witness for each midpoint bin, since there are only finitely many witnesses. This bounds the accepted success mass below by the accepted integral of $g_r(-Z_0)$. For the second comparison apply the exterior procedure without the extra midpoint exposure to this latter integral. The limiting free midpoint has a density, so the step bounds converge off a null set. Neither step conditions a descendant charge on success at an ancestor.

## 3. Calculation

Run `python3 -B oracle/sim/cart/gate/barrier.py` from the repository root. The script uses lengths rounded down to whole units for $a$, spacings $1/64$ for $r$, $1/128$ for $z,d$ and $1/2048$ for the normal integrals in $f$. Round the starting $z$ bin up, the boundary height and $x$ down. Each bin keeps the best previously available bound. Sum through $z=6$ with the right endpoint for the free density. For $x\ge0$ use $e^{4x^2}\overline\Phi(3x)\ge\phi(x)3x/(1+9x^2)$ by Mills' inequality and $e^{4x^2}\phi(3x)=\phi(x)$. Truncate $x$ at 6 before estimating survival. Use the same normal lower sums as in [the midpoint calculation](cart-midpoint.md#5-reproduction-and-scope).

Apply the [finite assignment](cart-layers.md#1-allocating-the-layers) to the best coefficient at each pair of thresholds. Keep the better of the two complete lower integrals, old and new, at each truncation used for the child bonus. At 96 the new credit is 259561 millionths, valid at all larger lengths. An offset of 0.250 gives $L C(R)>0.9464$ for $R\ge24$ after restoring common noise, by the same linear recursion. Below 24 the previous estimate $0.8041+3.63/24$ from 1.75, or the common noise alone below 1.75, suffices. The eight-cut lower sums are 0.6056 uniformly and 0.7662 at length 33. The comparison with 3 remains open.

[CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the near boundary, junction and reflection exponents, the arithmetic using a Mills bound and the assignment. Brownian survival, selection, integration and the numerical conclusions are outside Lean.
