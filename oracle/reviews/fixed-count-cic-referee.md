# Referee report: AIC corrections for a fixed number of fitted bins

*Written by an AI agent acting as referee. No human has read it. Commit reviewed: aaf04983.*

E is the [entry](../entries/bin-number.md), N is the [proof note](../notes/count-optimism.md), and B is the [literature check](../../literature/bins-and-penalties.md).

## Verdict

Theorem 1 (factor four) is correct, in expectation and not only in law, for least squares and for the mixed likelihood. The entry should add $w>0$ and say which minimizer is meant for likelihood.
The tie result (probability about $0.25$, cost about $0.45$) is correct as a limit.
The factor $2p$ is correct for Brownian noise, but its application to "a cut at a true jump" is **wrong for a jump of fixed size**. The factor two and Ninomiya's 6 belong to jumps that shrink as $n$ grows.
The worked example has the right leading terms, but the true values at $n=1000$ are noticeably larger, and the entry should say so.
Both exclusions of the largest count, for $c\le\frac1{25}$ and $c\le\frac1{12}$, are correct given the refereed results they use.

## Statements

| Statement | Verdict |
|:--|:--|
| E Theorem 1, least squares | Correct after small repairs to the hypotheses |
| E Theorem 1, likelihood with $\frac1n$ mixture | Correct after the same repairs |
| Factor $2p$ for $\sigma W(u)-a\lvert u\rvert^p$, $p>\frac12$, $W$ Brownian | Correct |
| "A cut at a true jump has $p=1$ and factor two" | Wrong for a fixed jump, correct for shrinking jumps |
| "Why four and six agree" in B | Arithmetic correct, needs the shrinking-jump condition |
| N, "What perfect CIC selects": fixed against fitted cut | Correct, numbers reproduced |
| N, same section: uniform density, one bin against two | Correct |
| E section 1, example at $n=1000$ | Correct as leading terms, unclear as a statement about $n=1000$ |
| N, $c\le\frac1{25}$ | Correct |
| N, $c\le\frac1{12}$ (computer-assisted) | Correct |

## Findings

### 1. The factor two fails at a fixed jump (E section 1, "One rule for all cases"; B, "Why four and six agree", and item 2 of "What to cite")

The argument needs $W(\lambda u)\overset d=\sqrt\lambda\,W(u)$. This holds for Brownian motion, not for the "two-sided random walk" in E's text.

Near a jump of fixed size in a density, the cut is found to within order $\frac1n$. Only finitely many observations lie in that window, so the local process is a compensated Poisson process and does not scale. I simulated it, with heights $c_1,c_2$ on the two sides. Here $M$ is the mean gain in training score and $L$ the mean extra loss, both from moving the cut only.

| $c_1,c_2$ | $(M+L)/L$, least squares | $(M+L)/L$, likelihood |
|:--|--:|--:|
| 0.95, 1.05 | 1.99 | 2.01 |
| 0.8, 1.2 | 1.94 | 1.94 |
| 0.5, 1.5 | 1.83 | 1.82 |
| 0.2, 1.8 | 1.69 | 1.59 |

Standard errors are at most $0.03$ in the first row and $0.01$ below. The factor tends to two only as the jump shrinks. A Gaussian walk behaves the same way. If its increments are $N(-\frac{a\delta^2}2,\delta^2)$ and $m(\delta)$ is the mean maximum at $a=1$, then $M(a)=\frac1a m(a\delta)$. The factor is
$\frac{2m-\delta m'}{m-\delta m'}$, which is below two whenever $m'<0$.

The cited paper says the same. In [Nakajima and Ninomiya](https://arxiv.org/abs/2506.08760), Theorem 4 treats jumps of fixed size and gives a bias that depends on the law of the walk. Theorem 5, which gives 3 per change point and hence 6, adds their Assumption 2: the change in the parameters tends to zero as $n$ grows. B cites Theorem 5 without this condition.

More generally, a drift $\lvert u\rvert^p$ puts the cut within order $n^{-1/(2p-1)}$. The number of observations in that window tends to infinity only if $p>1$. So for a fixed density the Brownian argument covers $p>1$, and $p=1$ is exactly where it stops.

**Repair.** In E replace "random walk" by "Brownian motion" and end with: "For a fixed density this applies when $p>1$. A smooth density has $p=2$ and factor four. The case $p=1$ describes a jump that shrinks as $n$ grows, slowly enough that many observations remain in the window. Its factor is two, as in Ninomiya's AIC, which charges 6 per change point. At a jump of fixed size the factor depends on the jump, and was below two in a simulation." Make the same change in B, and in its item 2.

### 2. Theorem 1: the hypotheses in E are not quite those of the proof

* **$w>0$.** N has $0<w<\frac1k$, E only $w<\frac1k$. At $w=0$ the least squares score is unbounded below, so the condition is needed.
* **Likelihood.** "The same holds" hides three changes. The population loss, its minimizer and its second derivative are those of $\mathrm{KL}$, so $t^*$, $L_k^*$ and $m$ differ. For $f=\frac12+x$ and $k=2$ the best cut is $0.457$, not $\frac12$, and $m=0.214$, not $0.418$. The fit must be nearly optimal for the *raw* likelihood. The mixture enters both the training and the test score.
* **Tolerance.** N requires a *deterministic* $o(n^{-2/3})$. E does not say so. A bound in probability is not enough for the means.
* **A redundant condition.** With empirical masses, "neighbouring heights that differ" follows from the other conditions. For least squares $\partial_jM=(c_{j+1}-c_j)(2f(t_j)-c_j-c_{j+1})$. If $c_j=c_{j+1}=c$, then $\partial_{jj}M=-2(f(t_j)-c)^2(\ell_j^{-1}+\ell_{j+1}^{-1})\le0$, so the second derivative is not positive definite. The likelihood case is the same up to a positive factor. The condition may stay for clarity.

The hypotheses can be met for every $k$: for $f=1+a(2x-1)$, $0<a<1$, and least squares the loss is $\frac{a^2}3\sum\ell_j^3$, and equal bins are the unique minimizer with positive definite second derivative.

### 3. The example gives leading terms, not values at $n=1000$ (E section 1)

The formulas are right. $\mathbb E\max(W(u)-\frac{u^2}4)=1.2551$ from the Airy integral, so the constants are $0.4184$ and $1.6735$. The fixed-cut correction $\frac{15}8n^{-1}$ is exact. I simulated the actual quantities at $n=1000$ with 200,000 samples:

| | Entry | Simulated |
|:--|--:|--:|
| Extra loss | 0.0042 | 0.0055 |
| Perfect correction | 0.0167 | 0.0187 |
| Ratio | 4 | 3.4 |

The missing part of the extra loss is mostly the error of the fitted heights, which is $\frac{15}{16}n^{-1}\approx0.0009$ at the fixed cut. The ratio is $3.8$ at $n=8000$ and $3.9$ at $n=64000$. For likelihood I found $3.4$, $3.8$ and $3.9$, and the scaled extra loss falls from $0.273$ to $0.222$, towards $0.214$.

**Repair.** Label the column "Leading term at $n=1000$" and add the simulated values. "Too small by a factor of 9" becomes "9 to 10".

### 4. "Fixed $k$ gives $n^{-2/3}$" needs its condition (E, "The answer", first bullet)

As written it covers every density. For uniform $f$ the gap has order $\frac1n$ and factor two, as N itself shows at the end of "What perfect CIC selects". **Repair.** Add "for a smooth density whose best cuts are unique and well determined", with a link to Theorem 1.

### 5. The cost of ties is smaller at moderate $n$ (E section 2)

Rerunning the committed program gives the same output: $0.2493$ and $0.1879/0.4185=0.449$. With the exact correction at finite $n$ I get:

| $n$ | Probability of the fitted cut | Regret divided by extra loss from fitting |
|--:|--:|--:|
| 1,000 | 0.23 | 0.35 |
| 8,000 | 0.25 | 0.39 |
| 64,000 | 0.25 | 0.41 |

The text says these are limits, which is correct. "In the limit" should stand next to the numbers.

### 6. Status line in N

The introduction of N calls sections 2 to 4 "unrefereed drafts". This report covers section 2. From sections 3 and 4 it covers only the formulas for the linear density.

## What I checked in the proofs

**Theorem 1.** I rederived the steps below and found no gap.

* The secant argument gives both limits from the convergence of $F_n(q)$ at each fixed $q$, with no limit for the location of the fit. So ties between near-optimal cuts do no harm.
* The first variation in the masses vanishes at the population heights and also at the empirical heights. Mixing with weight $\frac1n$ also changes both scores only to second order, because $\sum_jp_j(1-g_j)/g_j=0$. This is why the remainder is $O((e_n+\frac1n)^2)$, which is $O(n^{-1/3})$ after scaling.
* Bad samples: the contrasts are $O(1+\log n)$ always, and the event that $e_n$ exceeds a constant has exponentially small probability. So they vanish in mean after multiplication by $n^{2/3}$. This also covers empty bins.
* Tails: on the shell from $R$ to $2R$ the expected gain is $O(R^{m/2-2(m-1)})=O(R^{2-3m/2})$, which sums for $m\ge2$. The terms of size $Rn^{-1/6}$ are $O(\sqrt R)$, because $R\lesssim n^{1/3}$. The global bound $\Delta\ge cr^2$ uses compactness, and hence $w>0$.
* The noise coefficients $2\lvert c_{j+1}-c_j\rvert\sqrt{f(t_j^*)}$ and $\lvert\log(c_{j+1}/c_j)\rvert\sqrt{f(t_j^*)}$ are right.

**Fixed against fitted cut.** The covariance of $W(u)$ with $Z=\frac12(W(1)+W(-1))$ gives the coefficient $\min(\lvert u\rvert,1)$. So a positive maximum has no atom, and an exact tie has limiting probability zero. The derivative of $\mathbb E[((1+q)^{-1/3}M-\tau)_+]$ at $0$ is $-\frac13\mathbb E[M\mathbf 1_{\{M>\tau\}}]$, and testing the selected fit at both signs of $q$ is valid.

**Exclusions.** For $c\le\frac1{25}$ I get $b+\nu\le0.8104<0.82$. For $c\le\frac1{12}$ I rederived these steps:

* the count of large increments, including the variable clock;
* the bound $x\le16c+\frac{x^3}{432}+8-16c$ for long bins;
* the trial's bias factor $\frac{19}{16}$, its gain and its covariance bound;
* the scaling of the mixed term.

With these inputs the largest value of $b+\nu$ over a grid of $c$ is $0.970$, using $V=0.98904$ in place of the bound $V\ge0.98$. The margin to $0.99$ is small but real. The constant is $\frac43\cdot0.996193=1.32826<1.329$. A direct simulation of the area to the convex minorant agrees with it within its discretization error.

## Dependencies

| Input | Status |
|:--|:--|
| Secant step, [`cube_root_correction`](../lean/HistogramAIC/Calibration.lean) | Lean, conditional on $F_n(q)\to-C(1+q)^{-1/3}$. Section 2 of N proves this on paper |
| Two bins, $f=\frac12+x$, $w=\frac1{10}$, [`linear_cic`](../lean/HistogramAIC/Linear.lean) | Lean, least squares only. I did not build it |
| [Bridge coupling and DKW](../../vendor/kmt/README.md) | Lean, vendored. I read the README, not the statements |
| Curve limit (1), bounds (3) and (4), count localisation in N section 6 | Paper, [AI-refereed](perfect-cic-referee.md) |
| Bound (3) of [homogeneous-gap](../notes/homogeneous-gap.md#the-area-left-after-cancelling-the-noise) | Paper, AI-refereed according to the note. I reread the proof and found no error |
| Airy constant | Literature formula plus the [rational check](../sim/homogeneous/check-bin-response.py), which I ran. My floating-point integral agrees |
| Last step of both exclusions, [`CountRange`](../lean/HistogramAIC/CountRange.lean) | Lean, conditional. The hypotheses match the inputs in N. I did not build it |

No unrefereed note is used beyond the sections reviewed here.

## Not checked

* I did not build Lean or compare the Lean definitions with the text in detail.
* I did not simulate Theorem 1 for $k\ge3$, or with prescribed masses. The proof covers both.
* I checked measurable selection only for plausibility.
* I did not read Ninomiya (2005, 2015), Hjort (2007) or the MSc thesis. For Nakajima and Ninomiya I read the text around Theorems 4 and 5, not the proofs.
* I did not review the abstract definitions and the logical table in N section 1, the recursion in N section 4, or the rest of N section 6.
* My simulations are not committed. They support the proofs and do not replace them.
