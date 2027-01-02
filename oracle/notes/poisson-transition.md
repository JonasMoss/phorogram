# A Poisson return model for the second grid transition

**Update.** [Return branches](return-branch.md) now give the exact least-count value at $1/2$ and the formula down to $1/3$ exclusive.

**Research draft, unreviewed, no Lean proof.** We derive a candidate for
$F$ in the [grid conjecture](grid-count-conjecture.md). The propositions
below concern the auxiliary model. For linear densities see the subsequent [phase proof](grid-phase.md)
for the transfer with a secondary tie rule. Full identification for
general densities remains open. The most surprising predictions are saturation at a
finite resolution and possible arithmetic ties.

## 1. Zoom in at one contact

Reflect if necessary. Write $a=f(x)>0$, $s=f'(x)>0$, and use coordinates

$$
t=na(y-x),\qquad \epsilon=\frac{s}{na^2},\qquad
z=\frac{Gs}{n^2a^3},\qquad \delta=\frac{na}G=\frac\epsilon z.
$$

For linear $f$ the intensity in $t$ is $1+\epsilon t$. If a bin of
length $h$ in these units contains $k$ points and has midpoint $b$, then
its squared loss times $n/a$ is exactly
$$
\epsilon^2 h^3/12+(k-h-\epsilon bh)^2/h .
$$
This follows by integrating around the midpoint. For smooth $f$ the
linearization is local. We first discuss fixed bounded windows.

Freeze a crossing of the fitted cumulative curve at rank zero. In the
rate-one Poisson approximation, candidate contacts have integer times
$i$ satisfying $N(i)=i$. After time zero their successive spacings $K$
are iid with
$$
p_k=e^{-k}k^{k-1}/k!,\qquad
u_k=\Pr(k\text{ is a contact})=e^{-k}k^k/k!.
$$
Indeed the integer skeleton is a walk with increments $\mathrm{Pois}(1)-1$.
The renewal calculation is in [Borel law, section 7](borel-law.md).
This is exact for an ordinary Poisson process started at a fixed return.
Selection of a crossing by an optimizer needs a separate argument.

A grid step between candidate ranks $i,j$ with $k=j-i$ has length
$h=\delta l$ for an integer $l$. Put $m=l-k\lfloor1/\delta\rfloor$,
$U=\{1/\delta\}$. Thus $h=k+\delta(m-Uk)$. For fixed ranks and bounded
displacements, multiply the preceding cost by $z^2/\epsilon^2$ and
let $\epsilon\to0$ with $z$ fixed. The leading cost is
$$
C(i,j;m)=\frac{z^2 k^3}{12}+
\frac{(m-Uk+z(j^2-i^2)/2)^2}{k}.                         \tag{1}
$$
The midpoint tends to $(i+j)/2$. At any finite list of fixed Poisson
contacts, sufficiently small displacements preserve the counts almost
surely. The same statement need not hold uniformly over a growing window.

A fitted slope at the crossing can shift the phase. A change of $U$
in (1) adds only boundary terms to any chain with **fixed total integer
displacement**, by telescoping. The endpoints in the real fit impose
precisely such constraints. Our auxiliary problem relaxes the final
displacement and averages over one uniform tilt $U$ independent of the
returns. It would be wrong to resample the tilt at each site.

## 2. A concrete candidate

Write $T_0=0$, $T_j=K_1+\cdots+K_j$. Partition $[0,T_M]$ using a subset
of these contacts. With zero initial integer displacement and free
terminal integer displacement the increments $m$ can be optimized
separately. With $\|\cdot\|_{\mathbb Z}$ denoting distance to an integer,
the edge cost becomes
$$
B(i,j)=z^2 k^3/12+
  \|Uk-z(j^2-i^2)/2\|_{\mathbb Z}^2/k.                 \tag{2}
$$
Let $D_M$ be the **least** number of edges among minimizers. Define
$$
q(z)=\lim_{M\to\infty}\mathbb E D_M/M,\qquad
\boxed{F_{\rm ret}(z)=\kappa q(z)}.
$$
The multiplier is a hypothesis that the supply of contacts per unit
length is still $\kappa n^{2/3}(as)^{1/3}$ from the free problem.
The model predicts the fraction used. It does not derive $\kappa$.

**Proposition 1.** The limit defining $q$ exists for every $z>0$.

*Proof.* Introduce the lifted height $Y_i=M_i-Ui+zi^2/2$ with integer
cumulative displacement $M_i$. Splitting an edge at an available return
with left and right lengths $u,v$ changes cost by
$$
(u+v)\left(\frac{d^2}{uv}-\frac{z^2uv}{4}\right),
$$
where $d$ is the new height minus the interpolated height. We can achieve
$|d|\le1/2$. Thus **a return with $zuv>1$ cannot be skipped**.

Any elementary gap $K>1/z$ therefore forces both endpoints, including
when one is a boundary. Such gaps occur with probability $p>0$. They
separate independent lists of spacings. Conditional on all spacings the
phase at rank $i$ is $U-zi$ modulo one, still marginally uniform.
Integer translation of the height is immaterial. Hence the conditional
expected counts add over runs, using a fresh uniform phase per run for
the expectation only. A cycle consists of all gaps up to and including
the next forcing gap. Its reward is the optimum count on the preceding
run plus one. Both cycle length in gaps and reward are integrable,
since the former is geometric and dominates the latter. The renewal
reward theorem, or the strong law for the resampled cycles followed by
bounded convergence, gives $q=\mathbb E[\text{reward}]/\mathbb E[\text{cycle length}]$.
The incomplete end run contributes $O_z(1)$ in expectation. This proves
an averaged limit, without assuming ergodicity of the original phase. $\square$

## 3. The large endpoint is explicit

**Proposition 2.** For the model with a uniform tilt,
$$
q(z)=\begin{cases}
1-e^{-2}(1-z),&1/2<z<1,\\
1,& z\ge1 .
\end{cases}
$$

*Proof.* For $z>1$ every return is forced. For $1/2<z\le1$ the only
possible skipped return lies between two unit gaps, since any other
split has $uv\ge2$. For these two gaps the preferred real increments
are $x$ and $x-z$. A merged edge with even increment $2m$ has exactly
the same cost as two increments $m,m$. A merged edge with odd increment
$2m+1$ costs strictly more than splitting into $m+1,m$, by $z-1/2$.
Consequently the all-singleton partition is optimal, and merging can
save a count exactly when the nearest integers to $x$ and $x-z$ agree.
Rounding ties have probability zero. Three consecutive equal rounded
values are impossible when $2z>1$, so these savings never overlap.
The probability of the gap pair is $p_1^2=e^{-2}$ and the phase fraction
is $1-z$. Divide the expected savings by $M$ and take the limit. $\square$

The distinction between minimal and maximal counts matters even with
continuous random phase. In this range the maximal count is $M$.
**There is a jump for the least count in the auxiliary model.** At
$z=1/2$ a skipped return with $uv\ge2$ can be inserted at no increase
of cost. On pairs of unit gaps the odd case ties too, and the two
nearest increments differ by zero or one, so merging always preserves
the optimal singleton cost. Hence the singleton solution is optimal
and any disjoint matching of successive unit gaps can be merged.
Greedily pair the gaps in each run of ones. The savings per gap tend
to $(1-p_1)\sum_{j\ge1}p_1^{2j}=p_1^2/(1+p_1)$. Thus
$$
q(1/2)\le1-\frac{e^{-2}}{1+e^{-1}}<1-\frac{e^{-2}}2=q(1/2+).
$$
This contradicts continuity for this candidate, a condition in the
original conjecture. Small higher-order terms in the physical objective may decide resonant
ties. Extrapolation to exact rational thresholds needs special care.

## 4. The small endpoint

**Proposition 3.** For $0<z\le1$ there are absolute constants with
$$
c z^{1/4}\le q(z)\le C z^{1/6}.
$$

*Proof.* An edge cannot contain two gaps longer than $z^{-1/2}$, by
splitting between them. Their frequency is of order $z^{1/4}$ by
Stirling's formula. Conversely let adjacent selected edges have lengths
$u,v$ and increments $m_1,m_2$. Set $d=m_2/v-m_1/u$. Subtracting
the merged cost at the same total increment from their cost gives
$uv\,d(d+z(u+v))/(u+v)$. This must be strictly negative by least-count
optimality. Hence $1/(uv)\le |d|<z(u+v)$, so $u+v>H=(4/z)^{1/3}$.
Pair disjoint successive edges. Each pair uses at least $H$ of the
truncated length $\sum\min(K_i,H)$. Thus
$D_M\le1+2\sum_{i\le M}\min(K_i,H)/H$. Now
$\mathbb E\min(K,H)=O(\sqrt H)$. $\square$

The [subsequent renewal proof](renewal-fifth.md) sharpens both bounds to
$q(z)\asymp z^{1/5}$ without taking a Brownian limit.
In particular the small endpoint is zero. To get the candidate
**exponent** $1/5$ we can go further locally.

## 5. A finite-window limit at small z

Put $H=z^{-2/5}$. Time scales by $H$, height by $H^{-1/2}$ and cost by
$H^{-2}$ since $zH^2=H^{-1/2}$. Write $t=i/H$, $y=\sqrt H Y_i$.
Then $H^2 C$ is exactly
$$
(\Delta t)^3/12+(\Delta y)^2/\Delta t.
$$
The number of available renewal contacts in time $H$ is of order
$\sqrt H$. The following argument explains why the same limiting
point process occurs as in [ratio one, section 2](ratio-one.md).

**Proposition 4 (draft).** For Lebesgue almost every fixed tilt $U$, as
$H\to\infty$, the point process
$$
\sum_{i>0\ \mathrm{return}}\sum_{m\in\mathbb Z}
 \delta_{(i/H,\,\sqrt H(m-Ui)+(i/H)^2/2)}
$$
converges in distribution on bounded boxes to a Poisson process
conditional on Brownian local time at zero, of intensity $dL_t^0\,dy$.
The implicit anchor at zero is excluded.

*Argument.* First omit the parabola. Use the standard metric discrepancy
bound for irrational rotations. For almost every $U$, the number of
$1\le i\le N$ with $\{iU\}$ in any interval differs from $N$ times
its length by $O_U(\log^3(2N))$, uniformly also in shifted intervals.
Indeed continued fraction digits $a_j$ exceed $j^2$ only finitely often
by the Gauss invariant measure and Borel–Cantelli. The Ostrowski
decomposition uses at most $O_U(\log^3(2N))$ denominator blocks,
each with bounded interval discrepancy by Denjoy–Koksma.

Consequently the deterministic candidate measure, **before** testing
for a return and divided by $\sqrt H$, tends to $dt\,dy$ on rectangles.
For ordered distinct times $0=i_0<i_1<\dots<i_r$ the joint return
probability is exactly $\prod_j u_{i_j-i_{j-1}}$. Away from adjacent
time diagonals and zero, multiplying the product measure by these
probabilities gives limiting ordered factorial moment densities
$$
\prod_{j=1}^r (2\pi(t_j-t_{j-1}))^{-1/2}\,dt_j\,dy_j,
\qquad t_0=0 .
$$
Here $u_h\sim(2\pi h)^{-1/2}$ and compact height sets contain at most
one mark per time for large $H$.

For clarity, fix $|y|\le B$. Two candidates at distance $h$ must satisfy
$\|hU\|_{\mathbb Z}\le2B/\sqrt H$, also for the first candidate relative
to the anchor. The single-step bound on possible short gaps is
$$
\sum_{h\le\eta H}u_h\,1_{\{\|hU\|_{\mathbb Z}\le2B/\sqrt H\}}
\le C_B\sqrt\eta+o_U(1).
$$
Indeed for almost every $U$ one has $\|hU\|_{\mathbb Z}\ge c_U h^{-2}$
by Borel–Cantelli, so $h\gtrsim H^{1/4}$ is necessary. On dyadic
$h\asymp D$ the bound is $O_{B,U}(\sqrt{D/H}+D^{-1/2}\log^3(2D))$
by discrepancy. Sum over scales. The same bound with fixed box duration
in place of $\eta$ is bounded uniformly in $H$. Iterating over successive
gaps makes the contribution of any short gap negligible at fixed $r$.
It also bounds the factorial moments of the box count by $r! C^r$,
so they determine the law, including joint counts by the same bound.

The displayed densities are exactly those of the claimed random
intensity process, by the Brownian transition density at zero and the
occupation-density formula for local time (equivalently approximate
each local time by a shrinking symmetric interval and use the same
integrable product bound). The deterministic parabola translates height
at each time, leaving this conditional law unchanged. $\square$

**What follows for optimization.** On a fixed deterministic time
interval $[0,A]$ add an artificial terminal point of free real height
at $A$, starting at $(0,0)$. The direct edge costs $A^3/12$. Every
competitive path obeys $|y|\le\sqrt{A\cdot A^3/12}$ by Cauchy–Schwarz,
so a bounded box suffices. The limiting box has finitely many points,
distinct times, and no cost ties almost surely (condition on times and
vary a mark belonging to just one path). Hence the minimizing count
converges in distribution and mean by the continuous mapping theorem
and the factorial moment bound. This artificial end differs from the
terminal return in section 2.

In local-time coordinates this limiting environment consists of
unit-intensity Poisson marks on $(\ell,y)$ and the independent inverse
Brownian local time $\tau_\ell$ with Laplace exponent $\sqrt{2s}$.
A unit of scaled local time represents $\sqrt H$ returns, as follows
from the Borel tail or the renewal mass. Thus the predicted fraction
is $H^{-1/2}=z^{1/5}$ times the limiting optimal count per unit local
time, if the limits commute. This gives the candidate identity
$$
c_*\stackrel{?}=\kappa\lim_{z\downarrow0}q(z)z^{-1/5}.
$$
**Missing:** localization uniform in $z$ for selected counts, removal
of artificial boundaries and the price-zero limit for the long chain.
In particular the forcing threshold $1/z$ grows faster than $H$.
Convergence on bounded boxes does not justify any of these exchanges.
The infinite mean cost obstruction of [ratio one](ratio-one.md) remains.

## 6. Numerical check and consequences

Run `bash renewal.sh` in [sim/transition](../sim/transition/renewal.sh).
The [solver](../sim/transition/renewal.cpp) samples complete cycles,
minimizes (2), and subtracts the sum of the individual cubic costs for
numerical stability. The forcing test prunes a candidate and every
earlier start because the same interior split remains available.
It agreed with the unpruned recursion on 800 short random runs.
[Results](../sim/transition/renewal.csv) use the ratio of total rewards
to total gaps, with delta-method standard errors from 60 independent
batches per resolution. Dyadic inputs include exact arithmetic ties.
Floating point comparisons use absolute tolerance $10^{-14}$.

| $z$ | $q$ estimate | $q/z^{1/5}$ |
|---|---:|---:|
| 1 | 1.0000 | 1.000 |
| 1/2 | 0.9016 | 1.036 |
| 1/16 | 0.6938 | 1.208 |
| 1/256 | 0.4292 | 1.301 |
| 1/4096 | 0.2548 | 1.345 |
| 1/65536 | 0.1492 | 1.371 |
| 1/1048576 | 0.0866 | 1.386 |

The last factor of 16 gives log-log slope 0.1961. With the simulated
$\kappa\approx0.52$ from [local model](local-model.md) the last row
gives about 0.72 for the product, versus 0.93–0.95 in earlier Gaussian
lattice simulations. No extrapolation or statistical interval for the
limiting constant is justified here. This is a real unresolved mismatch.

The next discriminating test is a comparison near $z=1/2$ and $1$,
varying the grid just to either side and recording both extreme counts.
The most important missing mathematical step is the law of the phase
and the supply of contacts **under optimization**. Even though a fixed
level gives Borel spacings, a selected level and a boundary tilt need
not give the phase average in (2). Moreover a tie in the leading cost
may be resolved by the next term. The model's jump is a warning against
assuming continuity of the physical answer without checking those terms.

### Check around the thresholds

The [additional runs](../sim/transition/threshold.csv) evaluate the same
recursion at non-dyadic resolutions, with about 1.2 million elementary
gaps per row. For $z=0.501,0.75,0.99,1.01$ the fractions are respectively
0.93254, 0.96605, 0.99869 and 1.00000. All agree with Proposition 2
within two estimated standard errors. At 0.499 the estimate is 0.90507,
compared with 0.90156 at exactly 0.5 and 0.93254 at 0.501. The elementary
matching bound at 0.5 is 0.90106, about two standard errors below that
Monte Carlo estimate. The deterministic bound takes precedence.
These are simulations of the auxiliary problem only.

See [the fixed-end phase argument](grid-phase.md) for a proposed justification
of phase averaging at irrational resolutions and a transfer to positive
linear densities when $G/n^2$ tends to a fixed positive constant. The
draft includes a secondary tie rule and a rational counterexample.
