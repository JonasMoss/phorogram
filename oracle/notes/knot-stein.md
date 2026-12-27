# Knot noise at the target tuning and an equal-count obstruction

Paper draft for the [homogeneous experiment](homogeneous-gap.md). Use
$N=\sum (\Delta W)^2/l$ and $m$ fitted bins. Independent refitting at
the selected cuts costs exactly $m$ in conditional mean noise. The
quantity $E(N-m)$ measures the difference using the training noise.

## One movable knot, including the option to reject it

On a deterministic parent of length $T$ with $2d<T$, permit one split
at any $u\in[d,T-d]$. Set
$$
 r=d/(T-d),\qquad V=(1-\tfrac12\log r)^{-1},\qquad
 b=T^{3/2}/4,\qquad \beta=b-\sqrt{Td(T-d)}/2,
$$
$$
 J=\left(\sqrt{V+4(1-r)/\pi}-\beta\right)_+^2-1.
$$
For a mandatory split the best-fitting cut satisfies $E(N-2)\ge J$.
For an optional split at price $\lambda$, if
$b-\beta>\sqrt\lambda$ and $b-\sqrt\lambda\ge1$, then
$$
 E(N-m)\ge J-p\{G(b-\sqrt\lambda)-G(b+\sqrt\lambda)\},
$$
$$
 p=\min\left(1,\frac{2\lambda}{\pi(1-r)}\right),\qquad
 G(x)=x\exp(-x^2/2)/\sqrt{2\pi}.
$$

For $T=4,d=1.58,\lambda=0.24$ this gives **0.16785** extra noise
per parent for a mandatory split and **0.10276** for the penalised fit.
Here $T<3d$, so the optional rule covers every feasible partition of
this deterministic interval. The latter lower bound is over 0.025 per
unit length. It also exceeds 0.026 per parent uniformly at $T=4$,
$d\in[1.54,1.62]$, $0\le\lambda\le0.25$. Indeed, bound $V$ below
and $\beta$ above at the lower endpoint, use the upper endpoint for
the other occurrences of $r$, and take the largest price in the
correction since $G$ decreases above one. At the regular-optimal
parent length $T=2\sqrt[3]6$, $d=1.58$, $\lambda=0.24$ the extra
noise still exceeds 0.044 per parent. Also $B+m\ge T r_*$ for every partition by the
regular-bin inequality applied binwise. Consequently this gives a strict
gap for repeated length-four blocks with forced block boundaries.
The proof does not condition on endpoints selected from the data.

**Proof.** The fitted noise on a split parent equals the squared
normalised total increment plus $Z_u^2$, where $Z_u$ is the standardised
right-minus-left Brownian contrast. The selector maximises $|Z_u+\mu_u|$
with $\mu_u=\sqrt{Tu(T-u)}/2\in[b-\beta,b]$. Write $M=\max_u Z_u$.
The chosen noise magnitude is at least $(|M|-\beta)_+$.
Indeed for $M<0$ every noise contrast is at most $M$. For $M\ge0$
compare with a knot attaining $M$ and apply the triangle inequality.
The normalised total increment contributes one in expectation. The
reverse triangle inequality in $L^2$ therefore reduces the first claim
to $E M^2\ge V+4(1-r)/\pi$.

In log odds coordinates $t=\log(u/(T-u))-\log r$ the contrasts have
Ornstein–Uhlenbeck covariance $e^{-|t-s|/2}$ on $[0,H]$, $H=-2\log r$,
by the bridge covariance. Define
$$
 C=V\left((Z_0+Z_H)/2+\tfrac14\int_0^H Z_t\,dt\right)
$$
in these coordinates. Direct integration yields
$\operatorname{Cov}(C,Z_t)=V$ for every $t$, hence
$\operatorname{Var}C=V$ and the process $Z-C$ is independent of $C$.
Thus $\operatorname{Var}M\ge V$. Furthermore the increment variance
$2(1-e^{-x/2})$ dominates $2(1-r)x/H$ on $[0,H]$ by concavity.
Sudakov–Fernique comparison with $\sqrt{2(1-r)/H}\,W(t)$ and reflection
give $EM\ge2\sqrt{(1-r)/\pi}$. This proves the desired second moment.
The comparison can be applied on nested finite grids followed by
monotone convergence of the maxima minus their initial value.

If no split is chosen, all observed contrasts have absolute value at
most $\sqrt\lambda$. Then $M<0$ and $|M|\le|Z_{T/2}|$ in the original
coordinates. The previously credited lower bound $(|M|-\beta)_+^2-1$
can therefore be removed at cost at most
$(Z_{T/2}^2-1)1_{\{|Z_{T/2}+b|\le\sqrt\lambda\}}$ in expectation,
since the displayed variable is nonnegative even on samples where
some other knot earns a split. Moreover both endpoint cuts
must also fail to earn a split. Given the midpoint contrast, their
noise contrasts are conditionally independent normals with variance
$1-r$ by the OU covariance. Each must land in an interval of length
$2\sqrt\lambda$. Bounding both probabilities by length times peak
density shows that their joint conditional probability is at most
$p$. Multiplying the midpoint bound by $p$ and integrating against
a standard normal density gives the stated correction. The parent increment is common
to both choices.

## Why a general equal-rank Stein argument can fail

A two-partition example shows that even fixed counts and a straight
line do not ensure $E(N-m)\ge0$ for every menu. Let $s$ grow and fit
on $[0,20s]$. Give the optimiser just two partitions, each with three
bins, specified by their internal cuts in units of $s$:
$$
 P_s=(4+\epsilon_s,9),\qquad Q=(8,10),\qquad
 \epsilon_s=\frac{8\sqrt{80}}9 s^{-3/2}.
$$
Both respect any fixed floor eventually and all prices cancel.
In the white-noise coordinates rescaled to $[0,20]$ write $D_s=P_s-Q$
for the projection difference, $D$ for its limit, $f(x)=x$ and
$Z$ for white noise. The signal in these coordinates is $s^{3/2}f$.
Direct projection gives
$$
 \langle f,Df\rangle=0,\quad \|Df\|^2=80,\quad
 \langle Df,D^2 f\rangle=435/22 .
$$
For example $Df$ has successive values $-2,5/2,-5/2,11/2,-1/2$
on the common refinement with cuts $4,8,9,10$.
Differentiating minus the sum of cubic biases yields
$\langle f,D_sf\rangle=(9/4)\epsilon_s+O(\epsilon_s^2)$.
After division by $2s^{3/2}\sqrt{80}$, the score difference converges
to $1+\langle n,Z\rangle$, $n=Df/\sqrt{80}$.
This follows in probability since the moving interval projections
converge in Hilbert–Schmidt norm. The quadratic noise forms converge
in $L^2$ as well, by the Gaussian quadratic moment identity and zero
trace. Ties in the limit have probability zero. Subtracting the
baseline noise of $Q$ and conditioning on the scalar normal gives
$$
 \lim E(N-3)=E[\langle Z,DZ\rangle 1_{\{\langle n,Z\rangle>-1\}}]
 =-\frac{87}{352}\frac{e^{-1/2}}{\sqrt{2\pi}}
 =-0.05980\ldots .
$$
Indeed the conditional mean given $\langle n,Z\rangle=x$ is
$\langle n,Dn\rangle(x^2-1)$. This is a restricted-menu obstruction.
The [comparison for many freely moving cuts](knot-tilt.md#many-movable-knots-near-the-largest-count)
uses the full set of feasible locations near the largest count.
For the unrestricted penalised optimum, [positive excess is proved
on part of the parameter range](knot-tilt.md#positive-excess-at-the-penalised-count).
