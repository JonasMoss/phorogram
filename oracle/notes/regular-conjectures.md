# Regular histograms at second order: the cleanest statements

Status: both conjectures and the first question now have proofs, [here](regular-formula.md) (in Lean on $[0,1]$) and [here](regular-exact.md) (in Lean on $[0,1]$, without a rate). Both also hold on the line and half-line, [formula](regular-formula-line.md) and [exact choice](regular-exact-line.md), and are in Lean there. Section 3 is open. Notation as in [regular-second-order.md](regular-second-order.md). $\Omega=[0,1]$, $f\in H^1$ is a nonuniform density, $M(m)$ is the risk and $L(m)$ the loss with $m$ equal bins.

## 1. One formula for all of $H^1$

Let $N_n(t)=\#\{m:M(m)\le\inf M+t\gamma_n\}$.

**Conjecture 1 ([proved on paper](regular-formula.md)).** For every nonuniform $f\in H^1[0,1]$
$$\frac{\Gamma_n}{\gamma_n}=\sup_{t\ge0}\Big[\sqrt{\frac43\,\frac{\log^+N_n(t)}{\log m_0}}-t\Big]+o(1).$$

Hindsight is worth what is won by drawing the best of $N$ nearly independent noises, minus the price $t$ of admitting that many grids. The known results are special cases:
- under (S) $N_n(t)=m_0^{3/4+o(1)}$ for each $t>0$, so the value is $1$;
- always $N_n(t)\le m_0^{1+o(1)}$, so the value is at most $2/\sqrt3$;
- in the counterexample P6 one grid lies far below the rest, so the value is $0$.

*Idea.* On $m=m_0(1+o(1))$ the noise is a common part $o_p(\gamma_n)$ plus $\tilde D$ with variance $\sim\frac V3$ and covariances $o(V)$ for $|m-m'|\to\infty$. Neither uses (S). Upper bound: split the grids by the value of $M$ and use the union bound on each level. Lower bound: Lemma 1 of [regular-ranking.md](regular-ranking.md) on a thinned level set.

**Every value occurs.** There is one density $f\in H^1[0,1]$ for which the limit points of $\Gamma_n/\gamma_n$ are exactly $[0,2/\sqrt3]$ ([Theorem 2](regular-formula.md)). So $2/\sqrt3$ is sharp. In $H^s$, $1<s\le\frac32$, the upper bound is $\sqrt{\frac23(3-s)}$, and it is open whether it is attained for $s<\frac32$.

## 2. The hindsight choice itself can be found

**Conjecture 2 ([proved on paper](regular-exact.md), with no strengthening of (S)).** Under (S) there is a rule $\hat m$, computed from the sample and not depending on $f$, with
$$P\big(\hat m=\arg\min_mL(m)\big)\to1.$$
The candidate is the minimizer of $\|\hat f_m-g\|^2$ with $g$ the least squares linear spline with $\asymp n^{1/4}$ equal cells.

*Why.* The best and second best loss should differ by about $\sqrt V/\sqrt{\log n}\asymp n^{-5/6}/\sqrt{\log n}$, the spacing of the extremes of nearly independent normals. Only differences between grids in the window matter for the error of the criterion. If $f'$ has bounded variation, their random part is heuristically $O(n^{-23/24})$ up to logs and the rest about $n^{-7/8}$, both smaller. Under (S) alone the crude bound for the bias is $n^{-5/6}$, too large by $\sqrt{\log n}$. The proof shows that it is much smaller except on about $m_0^{1/2}$ grids, too few to contain the minimizer.

*Numerically* ([exact.py](../sim/regular/exact/exact.py), counts from a Brownian bridge). Share of samples in which the rule picks exactly the number of bins with least loss, and mean extra loss over $\gamma_n$ (100 to 400 samples):

| density | $m_0$ | spline, $\frac12n^{1/4}$ cells | spline, $n^{1/4}$ cells | biased cross-validation |
|---|---|---|---|---|
| Beta(2,2) | 100 | 0.83, 0.007 | 0.79, 0.014 | 0.45, 0.110 |
| Beta(2,2) | 300 | 0.90, 0.003 | 0.81, 0.007 | 0.41, 0.095 |
| Beta(2,2) | 1000 | 0.93, 0.001 | 0.87, 0.003 | 0.50, 0.068 |
| tent, kink at 0.37 | 300 | 0.54, 0.064 | 0.62, 0.034 | 0.44, 0.087 |

For a rule with share $\rho<1$ the probability tends to $0$. For the spline rule (S) is sharp: with modulus $\delta^{1/2}\log\frac1\delta$ it can fail completely.

## 3. Below $3/2$

**Question.** Is there a rule with $L(\hat m)-\inf L=o_p(\gamma_n)$ for every $f\in H^1$? Probably not. Waves with frequency near $m$ change $M(m)$. To see them one needs a linear functional whose noise is of the order of the noise in the loss. In $H^1$ there is room for about $m_0^{3/4}$ such waves of critical size, under (S) there is not.

## 4. Beyond $[0,1]$

Proved since: [formula](regular-formula-line.md) and [exact choice](regular-exact-line.md), both in Lean. On the integer menu the leave-one-out rule needs no tail condition, and the plain rule has a weak one.
