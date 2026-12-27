# Testing the optimal penalty with a loss perturbation

[PressureCriterion.optimal](lean/Penalised/FastPressureCriterion.lean)
is a **conditional theorem**. Write $R_n$ for scaled expected loss,
$m_n=\inf_{\lambda\ge0}R_n(\lambda)$ and
$$
 P=L+\tfrac{11}{3}\log L,\quad c=T_\gamma/3,\quad A=A_\gamma,\quad
 s_*=2\log(A/(2c)),\quad q=P+s_* .
$$
Under the inputs below, for every eventually nonnegative deterministic price sequence,
$$
 L(R_n(p)-m_n)\to0 \quad\Longleftrightarrow\quad p-P\to s_* .
$$
The [first-order theorem](PENALISED-ATTAINED-LEAN.md) already holds
unconditionally under the [model assumptions](PENALISED-MARKED-LEAN.md#model-and-notation).
Use at least one slope, arbitrary fixed fitting and evaluation powers
$\alpha,\gamma\ge0$ and any family of observable one-unit near-maximisers.
Use the raw heights for positive evaluation powers and the $1/n$ uniform
mixture for twice forward KL.

## What is still open?

The same homogeneous cost $F$ must work in all three rows.

| Input | What a proof for the histogram must supply |
|---|---|
| [Finite experiment at two amplitudes](lean/Penalised/FastPressureScale.lean) | Construct a compact pool of attainable Brownian statistics. For the two grid winners, prove the approximation and wider-spacing estimates below. |
| [Gaussian score correlation](PENALISED-REFRESH-LEAN.md) | Verify the local count, cut and retention estimates for the proposed grid, or prove uniform $o(1)$ directly. |
| [Empirical pressure increments](lean/Penalised/FastPressureComparison.lean) | Compare the change of the empirical optimum with the integrated change in the homogeneous cost, for the price ranges and signs below. |

The first two inputs imply the [shape hypothesis](lean/Penalised/FastPressureSlope.lean).
Any other proof of that hypothesis works in [PressurePrice](lean/Penalised/FastPressurePrice.lean).
The last input can equivalently be proved by constructing comparison partitions.

## Empirical comparison

Let $h=(L/n)^{1/3}$, $s=p-P$ and $D(s)=1+|s-s_*|+A e^{-s/2}$.
Use the empirical doubled criterion $S_p$. For each feasible partition $\pi$
let $J(\pi)$ be $h^{-2}$ times its realised loss summed over all bins
wider than $h/L^6$. Set
$$
 V_p(v)=\mathbb E\sup_\pi \{h S_p(\pi)-v J(\pi)\},\qquad
 \Delta V_p(v)=V_p(v)-V_p(0).
$$
The [supremum](lean/Penalised/FastPressureValue.lean) ranges over partitions
with arbitrary real cuts and the original minimum width. It is measurable
up to null sets and integrable for all sufficiently large rows. For the
actual estimator at zero tilt, [PressureSupport.support](lean/Penalised/FastPressureSupport.lean)
gives $0\le\Delta V_p(v)+vH_n(p)+h$, where $H_n$ denotes scaled expected long loss.

**Choice of charge.** This version includes flats and junctions and has no cap.
It avoids the discarded-loss estimate (1) of the [capped draft](notes/price-loss-tilt.md).
It also changes the comparison one must prove. A negative tilt rewards
large losses. An upper bound on the capped supremum at negative tilt
does not by itself bound the uncapped one.

Put $k=f^\gamma/f^\alpha$ and define
$$
 \Phi(L,p,x)=L(p/L)^{2/3}(1+x/L)^{1/3}
 F\!\left((p(1+x/L))^{-1/2}\right),\qquad
 M_p(v)=\int_{\rm slopes}\frac{f^\alpha}{r}
 [\Phi(L,p,vk)-\Phi(L,p,0)] .
$$
The required one-sided estimate at a fixed tilt is
$$
 \limsup_n \frac{L(\Delta V_p(v)+M_p(v))}{D(s)}\le0 .
$$

| Result | Positive tilt $v=a$ | Negative tilt $v=-a$ |
|---|---|---|
| Optimality of $q$ and necessity of $p-P\to s_*$ | Throughout the first-order optimal region | Only at $q$ |
| Also sufficiency of $p-P\to s_*$ | Same | Along every sequence with $p-P\to s_*$ |

Here $0<a\le1$ is fixed before sending $n$ to infinity.
The first-order optimal region means $p/L\to1$ and $p-L-\tfrac53\log L\to+\infty$.

### Equivalent formulation by repair

[PressureSelection.select](lean/Penalised/FastPressureSelection.lean)
proves measurable choice almost everywhere for a Borel relation on
standard Borel spaces under an s-finite source measure, with nonempty
target and almost surely nonempty sections. This handles the strict
long-bin test. [PressureFit](lean/Penalised/FastPressureFit.lean) constructs
observable tilted near-maximisers for every positive tolerance.
[PressureTransfer.compare_iff](lean/Penalised/FastPressureTransfer.lean)
allows replacing both suprema by arbitrary such fits with tolerance $h$.

[PressureRepair.repair_iff](lean/Penalised/FastPressureRepair.lean)
gives another equivalent condition. For every $\varepsilon>0$, eventually
for every tilted fit $\pi_v$ with tolerance $h$, one may use any coupling
with the correct sample law. Find an integrable random variable $Z$
such that almost surely there exists a valid $\pi'$ with
$$
 h S_p(\pi_v)-vJ(\pi_v) \le h S_p(\pi')+Z,\qquad
 L(\mathbb E Z+M_p(v))\le\varepsilon D(s).
$$
Only the first inequality is sample dependent. The competitor can
depend on the full coupling, with no measurability requirement.
The reverse construction uses the original sample space and an
observable zero-tilt fit. The slack $hL$ vanishes.

## Why the signs suffice

Write $j(p)$ for a bounded supporting slope of $F$ at $p^{-1/2}$ for
$p\ge1$. Assume it is nondecreasing with
$\sqrt p[j(p+1)-j(p)]\to0$, $F$ continuous and $F(0)=3/2$.
For $p/L,q/L\to1$, uniformly in bounded signed $x$,
[PressureUniform.uniform](lean/Penalised/FastPressureUniform.lean) gives
$$
 L[\Phi(L,p,x)-\Phi(L,p,0)]
 \ge x[C_n(q)+(p-q)/3]-x^2/6-o(1+|p-q|),
$$
where $C_n(q)=L(q/L)^{2/3}[F(q^{-1/2})/3-j(q)/(2\sqrt q)]$.
The proof uses a support at the shifted amplitude. It works at corners.
[Integrating](lean/Penalised/FastPressureIntegral.lean) and adding the
two comparisons at $(p,v)$ and $(q,-v)$ cancels $C_n(q)$ exactly.
For $K\ge\sup k$ as supplied by the density bounds, the result is
$$
 L[\Delta V_p(v)+\Delta V_q(-v)]+vc(p-q)
 \le v^2 K^2 T_\alpha/3 + o(D(s)).
$$
[PressurePair.sandwich](lean/Penalised/FastPressurePair.lean) bounds the
same expression below by $-v[L(H_n(p)-H_n(q))-c(p-q)]-2hL$.
Choosing a sufficiently small fixed tilt of either sign gives the
corresponding [one-sided risk estimate](lean/Penalised/FastAttainedLower.lean).

## From a finite Gaussian count to supporting slopes

The [tuple model](lean/Penalised/FastPressureTuple.lean) takes a compact
pool of $(B,N,X,Q)$ per unit length and minimises $B+N-tX-t^2Q$ to
define $F(t)$. The minimum of $B+N$ is $3/2$, and $|B|,|X|,Q$ are bounded
by $K\ge1$ with $Q\ge0$. An active tuple gives a supporting slope
$-X-2tQ$. Here $K$ is a bound on the pool, independent of the earlier
density-ratio bound.

Use the [finite menu](lean/Penalised/FastPressureGrid.lean) at central
price $p$ with mesh $\delta$ and $m$ increments. It selects a maximiser of
$\sum_I[(\Delta_I Y)^2/|I|-1]$ with a measurable tie rule, for
$Y(x)=\sqrt6\,x^2/2+\sqrt\delta\sum_{(i+1)\delta\le x}z_i$.
The tie rule takes the fewest bins among score maximisers. The
menu is a parameter. The intended choice is the admissible grid
partitions in [the finite experiment](notes/response-tubes.md#the-finite-experiment).
Write $G_p(z)$ for the winning count divided by $m\delta$ and
$C_p(t)=\mathbb E G_p(tZ)$ for iid standard normals $Z$.

[PressureScore.identity](lean/Penalised/FastPressureScore.lean) proves,
for **any bounded measurable statistic** and $t>0$,
$$
 t C'_p(t)=\mathbb E\left[G_p(tZ)\sum_i(Z_i^2-1)\right].
$$
The proof differentiates the [joint density](lean/Penalised/FastPressureGaussian.lean)
and [dominates its derivative](lean/Penalised/FastPressureDominated.lean)
locally by a multiple of a wider Gaussian density. Dimension and
the statistic's bound may vary with $p$.

Take $a=(p+2)^{-1/2}$ and $d=(p-1)^{-1/2}$. A uniform $o(1)$ bound
on the absolute right side over $[a,d]$ implies $p|C_p(d)-C_p(a)|\to0$.
At each endpoint $t$ assume a tuple in the pool with count $C_p(t)$,
cost at most $F(t)+e^2$ for $e=p^{-2}$, and dilated cost at least
$F(t)-e^2$ for both dilations by $(1\pm e)^2$. Dilation by $u$
maps the tuple to $(u^2B,N/u,\sqrt u X,Q/u)$.
[PressureDilation.Trial.count](lean/Penalised/FastPressureDilation.lean)
then bounds $|N-(2F(t)/3-t(-X-2tQ)/2)|$ by $13Ke$.
[PressureCount.jump](lean/Penalised/FastPressureCount.lean) proves for $p\ge4$
$$
 0\le\sqrt p[j(p+1)-j(p)]\le4p|C_p(d)-C_p(a)|+184K/\sqrt p .
$$
This is the finite-to-limiting step. The [refresh argument](PENALISED-REFRESH-LEAN.md)
now proves the small correlation from local estimates. The estimates
for the proposed grid and the tuple comparisons for the Brownian model
remain to be proved.

## Verification

From the repository root run

    lake build Penalised
    lake env lean oracle/lean/PenalisedPressureAudit.lean

All 111 audited theorems use only propext, Classical.choice and Quot.sound.
The audit includes conditional implications. Their inputs remain hypotheses.
