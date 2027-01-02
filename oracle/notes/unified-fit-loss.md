# One count curve for least squares and likelihood

See [Density power histograms, critical prices and leave-one-out](power-penalties.md) for the extension to arbitrary nonnegative powers.

For least squares fitted and evaluated in squared error,
[Fit then count, section 5](fit-then-count.md#5-the-least-squares-count-curve-in-mean)
proves the prescribed-count and count-oracle statements in mean on
paper. [Perfect CIC](count-optimism.md#7-perfect-cic-below-the-cube-root-width)
then matches hindsight. The other combinations remain separate questions.

**Research draft.** Proposed sample theorem, conditional on the uniform
score and partition estimates in [Fit then count, §§2–3](fit-then-count.md).
The deterministic deductions and the change of loss are given below.
Neither the sample proof nor the local notes have been independently
verified. The results concern realised losses in probability.

## Experiment and conventions

Take iid observations from a continuous density $f$ bounded away from
zero on $[0,1]$. On each of finitely many pieces it is constant or
$C^1$ up to the ends with $0<c\le |f'|\le C$. At least one piece slopes.
Allow every real partition of the known interval with bin width at least
$w=n^{-\beta}$, for fixed $1/3<\beta<1$. Every fitted height is
$g_I=N_I/(n|I|)$. With $q=1$ or $q=f$, maximise respectively
$$
Q_1=n\int g^2,\qquad Q_f=2\sum_I N_I\log g_I.
$$
The label $q=f$ records the curvature of likelihood. Computing the score
requires only the data. Use $0\log0=0$, left-closed bins including the
rightmost endpoint, and any measurable choices within 1 of the supremum
in total score. Write $g_{q,m}$ for such a fit at each feasible count.
For a price $p$, maximise $Q_q-p\Lambda m$ across partitions. The count
oracle instead minimises the evaluation loss over the fitted list.

Independently choose the evaluation index $r$:
$$
R_1(g)=\int(g-f)^2,\qquad
R_f(g)=2\,\mathrm{KL}(f\Vert g)=2\int f\log(f/g).
$$
All statements for $R_f$ also hold for $2\,\mathrm{KL}(g\Vert f)$.
**Halve the displayed KL constants for ordinary KL.** Define
$$
\Lambda=2\log(n^{-1/3}/w),\quad h=(\Lambda/n)^{1/3},\quad
d=h^{-1},\quad T=nh^2=\Lambda d,\quad z=m/d,\quad
a=f'^2/12,\quad k=6^{-1/3},\quad \kappa=k/2.
$$

## The proposed joint theorem

Set $v=f/q$, $V=\max v$, $A=a/q$. For $p>V/2$ let
$$
t=p-(v-p)_+,\quad u=(2A/t)^{1/3},\quad
y=\begin{cases}
0 & v<p,\\
[0,u] & v=p,\\
u & v>p.
\end{cases}
$$
On a tie take a measurable selection. Set $u=0$ and bias zero on flats.
Here $u$ counts long bins per unit length in units of $d$, and $y$
counts additional short bins in the same units. Define
$$
Z=\int(u+y),\quad
D_q(p)=\int(A/u^2+t u),\qquad
G_{q,r}(p,y)=\int\frac{a/u^2+f y}{r}.
\tag{1}
$$

1. **Penalised fits.** At fixed $p>V/2$, the vector
   $(m/d,R_1/h^2,R_f/h^2)$ approaches the set
   $(Z,G_{q,1},G_{q,f})$ in probability. Use the **same** $y$ in
   all coordinates. For unique coordinates this means convergence.
2. **Prescribed counts.** For $m/d\to z\in(0,\infty)$ use (1)
   with a supporting price satisfying $Z=z$. Equivalently that price
   maximises $D_q(p)-pz$ over $p\ge V/2$, extending $D_q$ by continuity.
   Use the boundary rule below when necessary. The distance to this
   graph tends to zero uniformly on compact count ranges, so the
   prescription also applies to sample-dependent counts. This is an
   inclusion for possible limits. It makes no assertion that all
   critical allocations occur for exact fits.
3. **Count oracle.** The limit of $h^{-2}\min_m R_r(g_{q,m})$ is
   $\inf_{p>V/2,y}G_{q,r}(p,y)$. For ML the smallest critical count
   attains the lower edge. For LS the infimum includes the endpoint
   by continuity. Both count tails have diverging scaled loss.

**Boundary rule.** For LS write $F=\max f$ and let $z_0=Z(F/2+)$.
For $z\ge z_0$ the limiting losses are
$$
G_{1,r}(F/2+)+\frac{F}{2r_F}(z-z_0),\qquad
r_F=1\text{ for squared error},\quad r_F=F\text{ for twice KL}.
$$
For ML the interior prices cover every finite count. At linear prices
$p\le1/2$ both ML count and loss diverge in the indicated units.
For LS, $p<F/2$ similarly implies divergence. At $p=F/2$ any finite
limiting count lies on the boundary ray, with no count selection
claimed at that price.

### The matched-loss identity

When $q=r$, the leading loss at a supporting price is exactly
$$
\boxed{\ \mathcal R_{q,q}(z)=pz-D_q(p)/3.\ }
\tag{2}
$$
This includes the LS boundary ray. Indeed $tu=2A/u^2$, so $D_q$
is three times the fit-weighted bias. The fitted cost is bias minus
noise, $D_q-pz$, whereas loss is bias plus noise. This proves (2).
A scalar count suffices even at a tie. For crossed losses the spatial
weight $q/r$ must be applied before integration.

## Explicit consequences

Put
$$
s=(f'^2/f)^{1/3},\quad K=\int s,\quad J=\int f s,
\qquad M_r=\int(f/r)s.
$$
The four count-oracle constants on dividing by $h^2$ are

| Fit at each count | Squared error | Ordinary KL, either direction |
|---|---:|---:|
| Least squares | $\inf_{p>F/2}G_{1,1}(p)$ | $\tfrac12\inf_{p>F/2}G_{1,f}(p)$ |
| Likelihood | $\kappa J$ | $\kappa K/2$ |

For LS the tie set carries no long-bin mass, so $y$ is suppressed.

**A common lower bound.** For either fitting rule let $b=t/v$.
Then $u=ks b^{-1/3}$. The integrand of (1) divided by
$\kappa(f/r)s$ on slopes is
$$
b^{2/3}\quad(v<p),\qquad
1+2y/u\quad(v=p),\qquad
b^{2/3}+2b^{-1/3}\quad(v>p).
$$
Each is at least one. ML at $p=1,y=0$ gives equality simultaneously
for both losses. For LS no single price equals $f$ almost everywhere
on a sloping piece. The strict gap persists at the infimum by continuity
at $F/2$ and divergence as $p\to\infty$. Thus the proposed ordering
is strict for each fixed density in this class. This compares the two
families after count selection, with the same width restriction.

**ML with KL evaluation has the entire Brownian curve.** For $x=z/K$,
$$
\frac{2\,\mathrm{KL}(f\Vert g_{f,m})}{h^2}
\ \longrightarrow\ K H(x),\qquad
H(x)=\begin{cases}
1/(12x^2)&0<x\le k,\\
\kappa+x-k&k\le x\le2k,\\
1/(3x^2)+x/2&x\ge2k.
\end{cases}
$$
Indeed the three cases correspond to $u=xs,y=0$,
$u=ks,\int y=z-kK$, and $u=y=xs/2$.
For ML evaluated in squared error replace $K H(x)$ by $J H(x)$
outside the middle interval. Inside it the limit set is bounded by
the range of $\kappa J+\int f y$ with $0\le y\le ks$ and
$\int y=z-kK$. The lowest and highest values fill the lowest and
highest density levels first, respectively, splitting ties as needed.
The first-order proof does not pick an allocation inside this range.

**Linear likelihood penalty.** For either evaluation loss the ratio
to its own count-oracle value tends to
$$
p^{2/3}\ (p>1),\qquad
(2p-1)^{2/3}+2(2p-1)^{-1/3}\ (1/2<p<1).
$$
At 1 both ratios lie asymptotically in $[1,3]$. Only the KL ratio
is determined by the count throughout that interval.

**Nonlinear RMG penalty.** With the same width restriction and
$2[\log\binom{n-1}{m-1}+m-1+(\log m)^{5/2}]$ subtracted from $Q_f$,
the localisation argument of the companion note gives effective price
$(2/3)/(\beta-1/3)>1$. Hence the proposed limits on the
$(\log n/n)^{2/3}$ scale are $J/3$ for squared error and $K/6$
for ordinary KL. The model with $w=1/n$ lies outside the argument.

## What must be checked to change losses

On the uniform interval event of the companion note,
$\sup_I|g_I-f_I|=o_P(1)$ with $f_I=\int_I f/|I|$.
In particular all allowed bins are occupied with high probability.
Both KL directions are then uniformly comparable to squared error,
since $f,g$ stay between positive constants. For fits with
$R_1=O(h^2)$, $\sum_I\int_I(f-f_I)^2\le R_1$ implies maximum
within-bin oscillation $o(1)$ by Lipschitz continuity. Thus
$\|g-f\|_\infty=o_P(1)$. Taylor expansion in either direction,
using $\int(g-f)=0$, gives uniformly on these fits
$$
2\,\mathrm{KL}=\int(g-f)^2/f+o_P(h^2)
=\sum_I\frac{1}{f_I}\left[\int_I(f-f_I)^2+
 |I|(g_I-f_I)^2\right]+o_P(h^2).
$$
The mixed term integrates to zero after replacing $1/f$ by $1/f_I$.
This proves the evaluation step for every bounded-loss subsequence.
Comparability handles divergent losses. Forward KL can be infinite
on rare samples with empty bins. No convergence in expectation follows.

For the optimisation step the companion estimates bound the local
fitted cost plus price from below by
$$
A/u^2+p(u+y)-v\min\{y,(u+y)/2\}.
$$
Minimising over $y$ and then $u$ gives (1). The matching partitions
and nonnegative gap estimates in the companion note force saturation
of both bias and noise bounds on each fixed mesh as it is refined.
In the likelihood tie case the short counts, viewed as measures,
have subsequential weak limits dominated by $u\,dx$: the excess
above the long count has a positive linear cost. Hence the same
density $y$ works against both continuous evaluation weights.
At the LS boundary, off any neighbourhood of the maximum level
the price has positive slack against extra pairs. The excess noise
measure is therefore supported on $f=F$, where both evaluation
weights are constant. Its LS mass is $F(z-z_0)/2$ by (2).
The integrability at the endpoint follows on sloping pieces from
$\int (F-f)^{-1/3}dx<\infty$ there. For $p<F/2$ the boundary
ray makes the penalised cost arbitrarily negative as $z$ grows.
These arguments also justify passing to a count oracle: lower
bounds hold simultaneously, and a deterministic sequence of counts
approaches each required minimum, including the smallest ML tie count.
