# A slope fit with at most $\lambda n^{1/3}$ bins attains the budget curve

*By an AI agent. Theorems 1, 2 and 3 and the guard are proved in Lean, in [SlopeBudget](../lean/SlopeBudget.lean). The text is a paper version of the same proof and is not refereed. This is the theory target of [issue 10](https://github.com/JonasMoss/phorogram/issues/10).*

**Answer.** Yes, for every density $f\in H^1[0,1]$ and every fixed $\lambda>0$, with zeros and flat stretches.

| Rule | Excess over the budget oracle | Status |
|---|---|---|
| String slope, cosine slope by cross-validation, or their mean. No guard | $o(n^{-2/3})$ in probability | Theorem 1, Lean |
| The same three slopes. No guard | $o(n^{-2/3})$ in mean | Theorem 3, Lean |
| Any slope that is consistent in probability, with a guard | $o(n^{-2/3})$ in mean | Theorem 2, Lean |

The bins need a bound on their length as well as on their number (section 6). The bound used here is *not* a fixed multiple of $n^{-1/3}$ in the limit, although it is one for all real $n$.

## 1. Rule and result

$T=n^{1/3}$, $K=\max(1,\lfloor\lambda T\rfloor)$, $J=\int f'^2$, $M=\lfloor T\rfloor$, $m=\lfloor\sqrt M\rfloor$, $\|\cdot\|$ is the norm of $L^2[0,1]$. $L(H)=\|H-f\|^2$, where $H$ has empirical heights. Empty bins count. $L_K^*$ is the least loss with at most $K$ bins, without a grid. $G_f(\lambda)$ is the curve of [bin-budget.md](bin-budget.md). In Lean (`budget_tendsto`), $T^2L_K^*\to G_f(\lambda)$ in mean and in probability.

As in [knot-density-slope.md](knot-density-slope.md), $G_H(x)=F_n(x)-\int_0^xH$ and $K_s(H)=\int H^2-2\int G_Hs$. $\hat s_m$ is the slope of the cosine series estimate with $m$ frequencies, and
$$
A=\|\hat s-\hat s_m\|^2+\Big(\sum_{m<k\le M}(\pi k)^2u_k\Big)_++T^{-1/2},\qquad\hat\beta=\max\{2^j:j=0\text{ or }2^j\le A^{-1/8}\}.
$$

**The rule.** Fix $a\ge1$. Let $\mathcal G$ be the grid $\{i/G\}$, $G$ a power of two with $G\ge K$ and $G/T\to\infty$. Put
$$\hat w=\max\{a\hat\beta/T,\ 2/K\}.$$
$\widehat H$ minimizes $K_{\hat s}$ over the class $\mathcal C$ of histograms with edges in $\mathcal G$, **at most $K$ bins**, and bins of length at most $\hat w$, up to a deterministic $\tau_n=o(T^{-2})$.

*The class is never empty.* Let $b$ be the largest power of two with $b\le K$. The histogram $R$ with $b$ equal bins has its edges in $\mathcal G$, and $1/b<2/K$. So $R\in\mathcal C$ on every sample. Without the term $2/K$ this can fail: $K$ bins of length at most $n^{-1/3}$ do not cover $[0,1]$ if $\lambda<1$, nor if $\lambda=1$ and $n$ is not a cube.

> **Theorem 1 (in probability).** If $\|\hat s-f'\|\to0$ in probability, then $T^2L(\widehat H)\to G_f(\lambda)$ and $T^2(L(\widehat H)-L_K^*)\to0$ in probability.

> **Theorem 2 (in mean).** If $\mathbb E\|\hat s-f'\|^2\to0$ and $L(\widehat H)$ is measurable, then $T^2\,\mathbb EL(\widehat H)\to G_f(\lambda)$ and $T^2\,\mathbb E[L(\widehat H)-L_K^*]\to0$.

> **Theorem 3 (in mean, no guard).** Let $\hat s$ be the string slope, the cosine slope with the number of terms from cross-validation, or the mean of the two. If $G\le n$ for large $n$ and $L(\widehat H)$ is measurable, the conclusions of Theorem 2 hold.

In Theorems 1 and 2 the slope can be any function of the same sample, and no rate is needed. Theorem 3 uses more about the slope (section 5).

## 2. One sample

$\hat s$ enters through three numbers. Let $P_Mf$ be the partial cosine sum of $f$, and
$$\rho=\|f-P_Mf\|,\qquad q=\hat s-(P_Mf)',\qquad S=\sup\{\|G_H\|:H\text{ has bins of length at most }\hat w\}.$$

**Lemma 1.** For every $h\in\mathcal C$, with $x=\|\widehat H-f\|$ and $y=\|h-f\|$,
$$x^2\le y^2+2(x+y)\rho+4S\|q\|+\tau_n ,\tag{1}$$
$$x^2\le4y^2+6\rho^2+8S\|q\|+2\tau_n .\tag{2}$$

*Proof.* The slope identity is $L(H)=K_{\hat s}(H)+2\int G_H(\hat s-f')$ plus a term without $H$. Since $\widehat H$ nearly minimizes,
$$L(\widehat H)\le L(h)+2\int(G_{\widehat H}-G_h)(\hat s-f')+\tau_n,\qquad\hat s-f'=q+(P_Mf-f)'.$$
The part with $q$ is at most $4S\|q\|$. For the other part, $G_{\widehat H}-G_h$ is zero at $0$ and $1$ and has the derivative $h-\widehat H$. Integration by parts gives $2\int(\widehat H-h)(P_Mf-f)\le2(x+y)\rho$. This is (1). Use $2x\rho\le\frac12x^2+2\rho^2$ and $2y\rho\le y^2+\rho^2$ for (2). $\square$

The count cap has played no role: (1) holds for any class of partitions with short bins, since the error bound is uniform over all of them. The cap matters only for the choice of $h$.

## 3. The error terms vanish

**Lemma 2.** *(a)* $T\rho\to0$. *(b)* If $\|\hat s-f'\|\to0$ in probability, then $T^2S\|q\|\to0$ and $\hat\beta\to\infty$ in probability. *(c)* If $\mathbb E\|\hat s-f'\|^2\to0$, then $\mathbb E\,T^2S\|q\|\to0$.

*Proof.* (a) With $c_k$ the cosine coefficients of $f$, $\rho^2=\sum_{k>M}c_k^2\le(\pi M)^{-2}\sum_{k>M}(\pi kc_k)^2=o(T^{-2})$, since $\sum(\pi kc_k)^2=J$.

*Size of $S$.* Let $\Gamma=F_n-F$, let $D_w(x)$ be the largest $|\Gamma(v)-\Gamma(u)|$ over $u,v\in[x-w,x+w]\cap[0,1]$, and $V_w=\int D_w^2$. On each bin $G_H$ is $\Gamma$ minus its linear interpolation plus the same for $F$. So $\|G_H\|^2\le8V_w+2w^4J$ if all bins have length at most $w$, and $\mathbb EV_w\le C_fw/n$ (Doob's inequality).

For $T\ge2/\lambda$ we have $K\ge\lambda T/2$. So $\hat w\le c\hat\beta/T$ with $c=\max(a,4/\lambda)$. $V_w$ is nondecreasing in $w$ and $\hat\beta$ is a power of two. Hence, with $V_j$ the value of $V_w$ at $w=c2^j/T$,
$$T^4S^2\le\hat\beta^4Z^2,\qquad Z^2=8\sum_{j\ge0}2^{-4j}\,T^4V_j+2c^4J .\tag{3}$$
Since $\mathbb EV_j\le C_fc2^jT^{-4}$, $\mathbb EZ^2\le16C_fc+2c^4J$. This bound holds although $\hat\beta$ depends on the sample.

*Size of $\hat\beta^4\|q\|^2$.* Put
$$A_1=\|\hat s-\hat s_m\|^2,\quad A_2=\Big(\sum_{m<k\le M}(\pi k)^2u_k\Big)_+,\quad N=\|\hat s_m-(P_mf)'\|^2,\quad\omega^2=\sum_{m<k\le M}(\pi kc_k)^2 ,$$
and $\Delta=\sum_{m<k\le M}(\pi k)^2u_k-\omega^2$. Then $\|q\|^2\le3(A_1+N+\omega^2)$ and $\omega^2\le A_2+|\Delta|$. Known bounds are $\mathbb EN\le20/T$ and $\mathbb E\Delta^2\le C/T$ (`midEnergy_error`), and $\omega\to0$. By definition $\hat\beta=1$ or $\hat\beta^4\le A^{-1/2}$, and $A\ge\max(A_1,A_2,T^{-1/2})$. So $\hat\beta^4\le1+T^{1/4}$, and
$$\hat\beta^4A_1\le A_1+A_1^{1/2},\qquad\hat\beta^4A_2\le A_2+A_2^{1/2},$$
$$\hat\beta^4\|q\|^2\le3\big(A_1+A_1^{1/2}+A_2+A_2^{1/2}+(1+T^{1/4})(N+|\Delta|)\big).\tag{4}$$
The last product has mean $O(T^{1/4}T^{-1/2})$. Also $A_2\le\omega^2+|\Delta|$ has a mean that tends to zero. Finally $A_1\le2\|\hat s-f'\|^2+2\|\hat s_m-f'\|^2$, and $\mathbb E\|\hat s_m-f'\|^2=\mathbb EN+\sum_{k>m}(\pi kc_k)^2\to0$.

(b) Under the assumption all terms of (4) tend to zero in probability, and $Z$ is bounded in probability. By (3), $T^2S\|q\|\le Z\hat\beta^2\|q\|\to0$. Also $A=A_1+A_2+T^{-1/2}\to0$ in probability, so $\hat\beta\to\infty$.

(c) Now $\mathbb EA_1\to0$, and $\mathbb EA_i^{1/2}\le(\mathbb EA_i)^{1/2}$. So the mean of (4) tends to zero. By Cauchy and Schwarz $\mathbb E\,T^2S\|q\|\le(\mathbb EZ^2)^{1/2}(\mathbb E\hat\beta^4\|q\|^2)^{1/2}\to0$. $\square$

## 4. A competitor with short bins inside the budget

**Lemma 3.** For every $\varepsilon>0$ there is $\ell<\infty$ such that, for large $n$, with probability at least $1-\varepsilon$ there is a histogram $h$ with edges in $\mathcal G$, at most $K$ bins, bins of length at most $\ell/T$, and $T^2L(h)\le G_f(\lambda)+\varepsilon$.

No cuts have to be added to the optimal histogram. The construction for the priced upper bound has short bins from the start, and the price accounts for all of them.

*Proof if $f=1$.* Then $G_f(\lambda)=0$. Let $h$ have $N$ equal bins, $N$ the largest power of two below $\theta T$, $\theta\le\lambda$. For large $n$ its edges are in $\mathcal G$, its bins have length at most $2/(\theta T)$, and $T^2\,\mathbb EL(h)\le T^2N/n\le\theta$. Take $\theta$ small and use Markov's inequality.

*Proof if $f\ne1$.* Let $G^*$ be the priced limit of bin-budget.md. The curve $G_f$ is continuous, so choose $\mu<\lambda$ with $G_f(\mu)\le G_f(\lambda)+\varepsilon/2$. Let $t$ maximize $G^*(t)-\mu t$. Then $t>0$: since $f\ne1$, $\{f>0,f'\ne0\}$ has positive measure, and $P(s)-P(0)\ge cs^{5/6}$ makes the slope of $G^*$ at $0$ infinite. $G^*$ is differentiable at $t$, so $G^{*\prime}(t)=\mu$.

*The menu.* For each $\delta>0$ the upper bound in section 3 of bin-budget.md has $N\sim T/\ell_0$ equal blocks with $m_0$ possible cells each, where $\ell_0,m_0$ do not depend on $n$. Edges are moved down to $\mathcal G$, which changes the scaled mean cost by $o(1)$ because $G/T\to\infty$ ([intrinsic-budget.md](intrinsic-budget.md), section 1). Every block end is an edge, so all bins have length at most $1/N+1/G\le\ell/T$. Let $h$ minimize $nL+t\,|h|$ over this menu ($|h|$ is the number of bins) and let $Y=(nL(h)+t|h|)/T$. Then $\limsup\mathbb EY\le G^*(t)+\delta$.

*From the mean to one sample.* By the priced limit (`priced_tendsto`), for fixed $u\ge0$ and $\delta'>0$, with probability tending to one *every* histogram satisfies
$$nL(H)+u|H|\ge(G^*(u)-\delta')T.\tag{5}$$
So $Y\ge G^*(t)-\delta'$ on an event whose complement has probability $o(1)$, and $Y\ge0$ always. Hence $\mathbb E(Y-G^*(t)+\delta')_+\le\delta+\delta'+o(1)$. By Markov's inequality, for any $\zeta>0$,
$$\Pr\big(Y>G^*(t)+\zeta\big)\le(\delta+\delta'+o(1))/\zeta .$$

*The number of bins.* Let $0<\eta<t$. Use (5) for $h$ at $u=t\pm\eta$ with $\delta'=\zeta$, and $Y\le G^*(t)+\zeta$. Subtraction gives
$$\frac{G^*(t+\eta)-G^*(t)-2\zeta}{\eta}\le\frac{|h|}T\le\frac{G^*(t)-G^*(t-\eta)+2\zeta}{\eta}.$$
Choose $\eta$ small, then $\zeta$ small against $\eta$. Then $|h|/T$ is as close to $\mu$ as we like. In particular $|h|\le K$ for large $n$, as $\mu<\lambda$. And
$$T^2L(h)=\frac{nL(h)}T=Y-t\frac{|h|}T\le G^*(t)-\mu t+\frac\varepsilon2=G_f(\mu)+\frac\varepsilon2\le G_f(\lambda)+\varepsilon .$$
Last choose $\delta,\delta'$ small against $\varepsilon\zeta$. This fixes $\ell_0,m_0$ and $\ell$. $\square$

## 5. Proof of the theorems

**Theorem 1.** Fix $\varepsilon$ and take $\ell$, $h$ from Lemma 3. By Lemma 2(b), $\hat w\ge a\hat\beta/T\ge\ell/T$ with probability tending to one. Then $h\in\mathcal C$. Multiply (1) by $T^2$. Here $Ty$ is bounded, $T\rho\to0$ and $T^2(4S\|q\|+\tau_n)\to0$ in probability. So $Tx$ is bounded in probability, and
$$T^2L(\widehat H)\le T^2L(h)+o_P(1)\le G_f(\lambda)+\varepsilon+o_P(1)$$
outside an event of probability at most $\varepsilon+o(1)$. On the other side $\widehat H$ has at most $K$ bins, so $L(\widehat H)\ge L_K^*$ on every sample, and $T^2L_K^*\to G_f(\lambda)$ in probability. Let $\varepsilon\to0$. $\square$

**Theorem 2.** The assumption implies that of Theorem 1. It remains to show that $T^2L(\widehat H)$ is uniformly integrable. Use (2) with $h=R$, the regular histogram, which is always in $\mathcal C$:
$$T^2L(\widehat H)\le4T^2L(R)+6T^2\rho^2+8T^2S\|q\|+2T^2\tau_n .$$
$R$ has a fixed partition with $b\ge K/2$ bins, so $T^2L(R)$ has a bounded second moment (Poincaré's inequality for the bias, fourth moments of the counts for the noise). The other terms tend to zero in $L^1$ by Lemma 2(a), (c). So the convergence in Theorem 1 is also in mean. With `budget_tendsto` the second claim follows. $\square$

*Measurability.* For a slope that is measurable in $(X,x)$, $K_{\hat s}(H)$ is measurable for each of the finitely many partitions with edges in $\mathcal G$. Take the first minimizer in a fixed list. If the slope is only bounded by measurable errors, the bound above still holds for the outer mean.

### The slopes of issue 10

| Slope | Consistent in probability |
|---|---|
| String, $r=\frac12$, $z=1$, $k=\operatorname{round}(n^{1/6})$ | in Lean, [`string_slope_consistent`](../lean/StringSlope.lean) |
| Cosine, number of terms by cross-validation | in Lean, [`level_consistent`](../lean/SlopeRule/Level.lean) |
| Their mean, or anything between them | in Lean, [`between_consistent`](../lean/StringSlope/Mix.lean) |

So **Theorem 1 covers the pure and the mixed slope without a guard**, with the exact string of the sample, the count cap, and $\hat w$ as above.

### A guard for the mean

Fix any $\kappa>0$ and put
$$\tilde s=\hat s\ \text{ if }\ \|\hat s-\hat s_m\|^2\le\kappa(1+\|\hat s_m\|^2),\qquad\tilde s=\hat s_m\ \text{ otherwise.}$$

> **Corollary.** If $\hat s\to f'$ in probability, then $\mathbb E\|\tilde s-f'\|^2\to0$. So the rule with $\tilde s$ in place of $\hat s$, also in $\hat w$, satisfies Theorem 2.

*Proof.* Let $e_m=\|\hat s_m-f'\|^2$, so $\mathbb Ee_m\to0$. There are $\eta_n\to0$ with $\Pr(\|\hat s-f'\|^2>\eta_n)\le\eta_n$. Off this event $\|\tilde s-f'\|^2\le\eta_n+e_m$. On it, if $\tilde s=\hat s$,
$$\|\tilde s-f'\|^2\le2\kappa(1+\|\hat s_m\|^2)+2e_m\le2\kappa(1+2J)+(4\kappa+2)e_m ,$$
and otherwise it is $e_m$. So $\mathbb E\|\tilde s-f'\|^2\le\eta_n+2\kappa(1+2J)\eta_n+(4\kappa+3)\mathbb Ee_m\to0$. $\square$

* The guard is active with probability tending to zero, so asymptotically it does not change the rule.
* **At real $n$ it may.** The earlier guard has the fixed threshold 1 and was active in every sample at $n=10^4$ for seven of ten densities ([simulations](../sim/slope/duel/README.md#the-bound-on-the-bins-and-the-guard)). The threshold here grows with the size of the slope, and $\kappa$ can be any constant. A large $\kappa$ should make the guard rare, but this has not been simulated.
* A benchmark without the guard is evidence about the rules of Theorems 1 and 3, not that of the corollary.

### Without the guard

Consistency in probability says nothing about rare samples with a huge slope. Two facts deal with them.

**Lemma 4.** Let $X_i\in(0,1)$ and let the bins of $H$ have length at least $1/n$. Then $L(H)\le2n+2\|f\|^2$.

*Proof.* The masses $p_e$ of the bins have $\sum p_e=1$. So $\|H\|^2=\sum p_e^2/|e|\le n\sum p_e=n$. $\square$

**Lemma 5.** Suppose there are events $\Omega_n$ with $\Pr(\Omega_n^c)=O(n^{-2})$ and variables $E_n\ge0$ with $\mathbb EE_n\to0$ and $\|\hat s-f'\|^2\le E_n$ on $\Omega_n$. If $G\le n$ for large $n$, the conclusions of Theorem 2 hold.

*Proof.* Let $\check s=\hat s$ on $\Omega_n$ and $\check s=f'$ off it. $\mathbb E\|\check s-f'\|^2\to0$, so the bound in the proof of Theorem 2 holds for $\check s$. The two rules agree on $\Omega_n$. Off $\Omega_n$ use Lemma 4. This adds at most $T^2(2n+2\|f\|^2)\Pr(\Omega_n^c)=O(1/T)$. $\square$

*Proof of Theorem 3.* It is enough to check the condition of Lemma 5.

* **String slope.** The proof of consistency has an event $\Omega_n$ on which $\|\hat s-f'\|^2\le\eta_n$ for a deterministic $\eta_n\to0$ ([string-slope.md](string-slope.md)). Its complement is a union of polynomially many events, each with a small power of $1/n$ as its bound: Bernstein's inequality with thresholds of order $\log n$, and long runs of faces. With slightly larger constants $\Pr(\Omega_n^c)=O(n^{-2})$. Only the proof changes, not the slope.
* **Cosine slope.** Here $\Omega_n$ is almost sure. Let $e_k=\hat c_k-c_k$ be the error of the empirical coefficient and $N_M=\sum_{k\le M}(\pi k)^2e_k^2$, $M=\lfloor T\rfloor$. Since $\hat m\le M$,
  $$\|\hat s-f'\|^2\le2N_M+2D,\qquad D=\sup_m\|(P_mf)'-f'\|^2<\infty .$$
  $\mathbb Ee_k^4\le C/n^2$, so by Cauchy and Schwarz $\mathbb EN_M^2\le M\sum_{k\le M}(\pi k)^4\,\mathbb Ee_k^4\le C'M^6/n^2\le C'$. There are $\eta_n\to0$ with $\Pr(\|\hat s-f'\|^2>\eta_n)\le\eta_n$. On this event use $N_M\le\eta_n^{1/2}N_M^2+\eta_n^{-1/2}$. In all
  $$\mathbb E\|\hat s-f'\|^2\le\eta_n+2\eta_n^{1/2}C'+2\eta_n^{1/2}+2D\eta_n\to0 .$$
  So the cosine slope itself is consistent in mean, and $G\le n$ is not needed for it.
* **The mean of the two.** Its squared error is at most the sum of the two. $\square$

* The grid of the program has $32\sqrt n\le G<64\sqrt n+2$, so $G\le n$ for $n\ge5000$ (`gridExp_le`).
* Without the cap on the number of bins the same holds with the oracle's limit in place of $G_f(\lambda)$ (`oracle_free`).
* For an arbitrary slope that is consistent in probability only, a guard or a condition like that of Lemma 5 is still needed in this proof.

## 6. Which conditions are needed

* **The count cap does not replace the bound on the length.** Take $f(x)=2x$ and the consistent slope $\hat s=0$ on $[0,\eta_n]$, $\hat s=2$ elsewhere, $\eta_n=n^{-1/9}$. The argument for `cap_needed` in [knot-density-slope.md](knot-density-slope.md) merges bins, so it stays inside any count cap. Without a bound on the length every minimizer has $T^2L\ge T^2\eta_n^3/48\to\infty$.
* **The proof needs $\hat\beta\to\infty$.** With $\hat w=c/T$ for a fixed $c$ it only compares with the best loss among at most $K$ bins of length at most $c/T$. That can be larger: where $f$ is flat the budget oracle can use long bins and spend its budget on the steep parts. The size of this effect at fixed $c$ is not computed here.
* **For real $n$ it does not grow.** $\hat\beta=1$ for $n<2^{48}$ (`dataWidth_small`). There the rule has $\hat w=\max\{a\,n^{-1/3},2/K\}$. The theorem gives no bound on the excess at these $n$.
* **The grid** needs $G\ge K$ and $G/T\to\infty$. The program's $G\ge32\sqrt n$ is enough. The oracle $L_K^*$ has no grid, so the loss from the grid is included in the $o(T^{-2})$. A grid with $G/T$ bounded is not covered.
* **The tolerance** can be any deterministic $\tau_n=o(n^{-2/3})$.
* **Small $\lambda$.** All constants depend on $\lambda$ through $c=\max(a,4/\lambda)$. Nothing here is uniform as $\lambda\to0$ or in $f$.

At $\lambda=1$ the two terms of $\hat w$ with $a=1$ are:

| $n$ | $K$ | $n^{-1/3}$ | $2/K$ |
|---|---|---|---|
| 100 | 4 | 0.215 | 0.500 |
| 500 | 7 | 0.126 | 0.286 |
| 2000 | 12 | 0.079 | 0.167 |

So for $a=1$ the term $2/K$ decides at the sample sizes of the benchmark.

## 7. The Lean proof

Check with `lake build SlopeBudget` and `lake env lean oracle/lean/SlopeBudgetCheck.lean`. The check file states the theorems with the definitions written out. Only the three standard axioms are used.

| Here | In Lean |
|---|---|
| Theorem 1 | `budget_prob` (excess), `budget_limit` (limit) |
| Theorem 2 | `budget_mean` |
| Theorem 3 | `slopes_free` on the grid of the program, `budget_free` on any grid |
| Lemma 4, Lemma 5 | `crude_loss`, `fit_mean_to` |
| The condition of Lemma 5 | `string_mean`, `cosine_mean`, `average_mean` |
| Corollary, the guard with $\kappa(1+\|\hat s_m\|^2)$ | `guardBy_consistent`, `budget_guarded` |
| String slope, and its mean with the cosine slope | `string_budget`, `mean_budget`, in mean `string_budget_mean`, `mean_budget_mean` |
| Lemma 3 | `access`, `reach` |
| $\mathcal C$ is not empty, exact minimizers exist | `capped_nonempty`, `exists_budgetFit` |

* **The rule is that of section 1**, with the term $2/K$, any $a\ge1$ and any grid of $2^{b_n}$ cells with $2^{b_n}/T\to\infty$. $K=\lfloor\lambda T\rfloor$, which is positive for large $n$. The class is then nonempty on every sample.
* **Lemma 3 has another proof there.** `access` shows that for every $w_n$ with $Tw_n\to\infty$ the partitions on the grid with bins of length at most $w_n$ reach every price. `PriceAccess.capped` then gives at most $K$ bins. If no fixed $\ell$ worked, there would be $w_n$ with $Tw_n\to\infty$ too slowly for this, a contradiction. So $\ell$ is not explicit.
* **The comparison** is the one of `SlopeRule`, now for any limit and any bound on the bins between $\hat\beta/T$ and a multiple of it (`RichTo`, `WidthOk`, `fits_to`, `fit_prob_to`). The theorems without a cap are special cases.
* **Assumed, not proved:** in mean, that $L(\widehat H)$ is measurable. In probability nothing is assumed about it, and the probabilities are outer ones.
* **Not in Lean:** section 6.
