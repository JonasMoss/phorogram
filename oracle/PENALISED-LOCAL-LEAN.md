# Brownian partition limits and critical prices in Lean

See [common cuts](PENALISED-CUT-LEAN.md) for finite-horizon differentiation and the proof of the limiting derivative.

The [finite-sample rate](entries/width-and-price.md) concerns the actual histogram.
Here two local calculations prepare for sharper results. The Brownian **mean optimum**
has a limit throughout the tilt strip. Identifying the **mean loss** uses a derivative.
The faster-width price calculation is deterministic.

## Brownian mean optimum

Work in OracleCount.Penalised.Local. Write $W$ for Brownian motion, $Y(x)=W(x)+\theta x^2/2$,
and fit the height $\Delta Y/h$ on each interval $[a,b]$ of length $h=b-a$.
The tilings of $[0,n]$ have real cuts and $h\ge1$. Set

$$
B=\theta^2 h^3/12,\quad N=(\Delta W)^2/h,\quad
X=\theta\left(h(W(a)+W(b))/2-\int_a^b W(x)\,dx\right).
$$

Let $M_n(\theta,p,q)$ be the minimum sum of $(1+q)B-(1-q)N+2X+p$.
The tilt coefficient $B+N$ is exactly the integrated squared loss against $\theta x$.
At zero tilt the minimum corresponds to maximising the penalised fitted score.

**mean_limit.** For every real slope, $p\ge0$ and $|q|\le1/2$,

$$
\lim_{n\to\infty}\frac{\mathbb E M_n(\theta,p,q)}n
= H(\theta,p,q)=\inf_{n\ge1}\frac{\mathbb E M_n(\theta,p,q)}n.
$$

The horizon runs over integers. The limit is finite and jointly concave in price and tilt.

* [Local](lean/Penalised/Local.lean) and [Identity](lean/Penalised/Identity.lean) give the pathwise formulas.
  [Minimum](lean/Penalised/Minimum.lean) proves attainment by compactness.
  [Value](lean/Penalised/Value.lean) proves measurability through open strict sublevel sets.
* [Envelope](lean/Penalised/Envelope.lean) and [Coercive](lean/Penalised/Coercive.lean)
  bound the total cost below by a quarter of total loss minus an oscillation bound.
  Charging bins to unit windows gives a linear expected error using only a second moment.
* [Wiener](lean/Penalised/Wiener.lean) supplies a concrete law, shift stationarity and the moment.
  [Join](lean/Penalised/Join.lean) and [Mean](lean/Penalised/Mean.lean) give subadditivity
  and the limit. No independence between the two minima is needed.

## Loss and the limiting derivative

[Surrogate](lean/Penalised/Surrogate.lean) and [Tilt](lean/Penalised/Tilt.lean)
compare the tilted limit with $J(q)=(1-q)H(\theta/(1-q),p/(1-q),0)$.
For $|q|\le1/4$, suppressing the first two arguments of $H$, **J_bounds** gives

$$
0\le J(q)-H(q)\le 8q^2\big(H(q)-H(-1/2)\big).
$$

Thus **H_deriv** transfers a derivative of $J$ at zero to $H$.
For $\theta=p=0$, **flat_free_deriv** proves $H'(0)=-H(0)$ directly.

**[mean_loss_limit](lean/Penalised/Loss.lean).** Suppose $H'(0)=c$.
For each horizon take any almost surely feasible tiling with almost surely
measurable realised integrated loss $L_n$ and untilted cost at most $M_n+d_n$,
where $d_n/n\to0$ is deterministic. Then $\mathbb E L_n/n\to c$.
A negative tilt proves integrability, and [secants](lean/Penalised/Secant.lean)
squeeze the mean loss from both sides. This allows ties and approximate fits.

[brownian_deriv](lean/Penalised/BrownianPeak.lean) proves that the derivative
exists for every real slope and nonnegative price. Exact fits automatically
give a.e. measurable losses, even with ties. The empirical localisation
needed for an exact $H^1$ risk constant remains separate.

## Faster widths

[Price](lean/Penalised/Price.lean) works in OracleCount.Penalised.Price.
For $A,v>0$, minimise $A/u^2+p(u+y)-v\min(y,(u+y)/2)$ over $u>0,y\ge0$.
The variables are continuous long and short bin counts in the rescaled cell problem.

| Price | Minimising long count | Short count or failure |
|---|---|---|
| $p>v$ | $(2A/p)^{1/3}$ | $0$ |
| $p=v$ | $(2A/v)^{1/3}$ | every $y\in[0,u]$ |
| $v/2<p<v$ | $(2A/(2p-v))^{1/3}$ | $u$ |
| $p=v/2$ | none | infimum zero, unattained |
| $p<v/2$ | none | unbounded below |

See **optimal_iff**, **exists_optimal_iff**, **half** and **below_half**.
The three ratio theorems evaluate $(A/u^2+vy)/(v(2A/v)^{1/3}/2)$
at every optimum. The stochastic reduction to this objective and flat cells
with $A=0$ are outside this calculation.

## Reproduce

From the repository root with the pinned Lean toolchain and mathlib dependencies installed, run

    lake build Penalised
    lake env lean oracle/lean/PenalisedLocalCheck.lean
    lake env lean oracle/lean/PenalisedCheck.lean

The [local audit](lean/PenalisedLocalCheck.lean) displays hypotheses and axiom dependencies.
