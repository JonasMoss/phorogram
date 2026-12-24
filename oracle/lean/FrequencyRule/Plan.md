# A penalized histogram with the oracle's constant: plan

*Plan by an AI agent.* Definitions: [Basic.lean](Basic.lean). The paper proof is [penalized-sharp.md](../../notes/penalized-sharp.md). This plan replaces its choice of $m$ by one that needs second moments only.

**Rule.** $\hat m$ is the power of two up to $T=n^{1/3}$ with the smallest cross-validation score of the cosine series. Put $\hat\beta=T/\hat m\ge1$. Among the histograms $h$ with bins of length at most $w=\hat\beta^{1/4}/T$ minimize
$$\int h^2-2\int h\,dF_n+\Lambda\,\|h-P_{\hat m}h\|^2,\qquad \Lambda\ge4\hat\beta .$$

## Targets

**(A) `freq_fits`.** Let `H1Density f`, `∀ n, FreqSelect n (s n)`, `4 * ratio n (2^(s n X)) ≤ Λ n X`, `0 ≤ τ n` and $n^{2/3}\tau_n\to0$. For every $\eta>0$ there is $U_n\ge0$, eventually integrable, with $n^{2/3}\,\mathbb EU_n\le$ `limitRisk f` $+\eta$ eventually, and for large $n$ almost surely `histLoss f X B ≤ U n X` for **every** `B` with `PenFit X (2^(s n X)) (Λ n X) (τ n) B`.

**(B) `low_fits`.** The same for `LowFit`, the penalty alone.

**(C) `penalized_sharp`.** Let $\tau_n>0$ with $n^{2/3}\tau_n\to0$. There is **one** rule `s, B`, not depending on $f$, with `FreqSelect n (s n)` and `PenFit X (2^(s n X)) (4 * ratio n (2^(s n X))) (τ n) (B n X)` for all $n\ge1$ and all $X$, such that for every `H1Density f` the loss is measurable, eventually integrable, and
$$n^{2/3}\,\mathbb E\,\texttt{histLoss f X (B n X)}\to\texttt{limitRisk f}.$$
The lower bound is `oracle_tendsto`. Models for existence and measurability: `line_cv_rule` in `KernelCv/Rule.lean`, `any_knots_data` in `SharpRisk/KnotPilot.lean`.

## Proof

$\Gamma=F_n-F$, $\varepsilon=1/T$, $r=h-f$, $b_m=\|f-P_mf\|$, $C$ depends on $f$.

**1. Choice of $m$ (`Choice.lean`).** `cosKer m` is a `GoodKernel 1 (1+2m)`, and $1+2m\le3n$. `linPilot (cosKer m) X` is $P_mdF_n$. Its risk is $M(m)=b_m^2+\frac1n\sum_{k\le m}\operatorname{Var}\phi_k(X_1)$ with $\phi_k=\sqrt2\cos\pi kx$. Bias: $m^2b_m^2\to0$, since $\sum(\pi k)^2c_k(f)^2\le\|f'\|^2<\infty$ (integrate by parts, Bessel for the sines suffices). Variance: $\operatorname{Var}\phi_k(X_1)=1+c_{2k}(f)/\sqrt2-c_k(f)^2$, so the sum is at most $2m$ and at least $m-C\sqrt m$. Apply `cv_risk_table` with $k$ the power of two in $(T/(2A),T/A]$ and let $n\to\infty$, then $A\to\infty$:
$$n^{2/3}\,\mathbb E\|P_{\hat m}dF_n-f\|^2\to0,\qquad n^{2/3}\,\mathbb E M(\hat m)\to0 .$$
So also $n^{2/3}\,\mathbb Eb_{\hat m}^2\to0$ and $\mathbb E\hat m/T\to0$, hence $P(\hat\beta\le\beta_0)\to0$ for every $\beta_0$.

**2. Low frequencies (`Low.lean`, deterministic).** Let $h$ be a histogram with bins of length at most $w$ and $G=F_n-\int_0h$. $G=0$ at the ends of the bins. On a bin, $|G|$ is at most $2D_w(x)$ plus the same quantity for $F$, so $\|G\|^2\le8\int D_w^2+2w^4\|f'\|^2$, with $D_w(x)=\sup|\Gamma(J)|$ over intervals $J\subset[x-w,x+w]\cap[0,1]$. Integration by parts and Bessel for the sines: $\|P_mh-P_mdF_n\|\le\pi m\|G\|$. So $\big|\,\|h-P_mh\|-\|r\|\,\big|\le\rho$ with $\rho=\pi m\|G\|+\|P_mdF_n-f\|$.

**3. Least squares term (`Low.lean`, deterministic).** $\gamma_n(h)=-\int h^2$, and
$$-\|r\|^2-2q\le\gamma_n(h)+\|f\|^2+2\int f\,d\Gamma\le\|r\|^2+2q,\qquad q=2\int|f'|D_w .$$

**4. Comparison (`Low.lean`, deterministic).** For two short partitions, $\hat h$ a fit and $h$ any competitor, $\delta=1/\Lambda\le\frac14$, $0<t\le\frac14$:
$$(1-t-\delta)\|\hat r\|^2\le(1+t+\delta)\|h-f\|^2+\frac3t\rho^2+4\delta q+\tau .$$

**5. Window bound (`Window.lean`).** From `window_pairs`: for each $w\in[1/n,1]$ a measurable $V_w$ with $\int D_w^2\le V_w$ almost surely and $\mathbb EV_w^2\le C(w/n)^2$, and $q\le C\sqrt{V_w}$, so $\mathbb Eq^4\le C(w/n)^2$. (Use a finite cover by windows of length of order $w$.)

**6. Competitors (`Compare.lean`).** (a) For every $\eta>0$ there is $T_0$ and $U_n$ with $n^{2/3}\,\mathbb EU_n\le$ `limitRisk f` $+\eta$ eventually and, for every sample, a partition with bins of length at most `1 / blocks T₀ n` and loss at most $U_n$. This is in the proof of `dens_upper` (`blocks_patch`, `mesh_limit`). (b) The regular partition with $\lceil T\rceil$ bins, which is always short: its loss has second moment at most $C\varepsilon^4$.

**7. End (`Main.lean`).** Let $\beta_0=T_0^4$. On $\hat\beta\ge\beta_0$ compare with 6(a), else with 6(b). Errors:

* $\hat m^2\cdot2w^4\|f'\|^2=C\varepsilon^2/\hat\beta=C\varepsilon^2\hat m/T$, with mean $o(\varepsilon^2)$.
* $\hat m^2V_w$ with $\hat m=2^j$, $w=w_j$, $\beta_j=T/2^j$: $\mathbb E[\hat m^2V_w;\hat m=2^j]\le C\varepsilon^2\beta_j^{-7/4}P(\hat m=2^j)^{1/2}$. The sum over $\beta_j\ge B$ is at most $C\varepsilon^2B^{-7/4}$, and the other terms, a bounded number, are $o(\varepsilon^2)$ by step 1.
* $\delta q\le q/(4\hat\beta)$: $\mathbb E[q/\hat\beta;\hat m=2^j]\le C\varepsilon^2\beta_j^{-7/8}P(\hat m=2^j)^{3/4}$. The same.
* On $\hat\beta<\beta_0$ the loss of 6(b) costs $C\varepsilon^2P(\hat\beta<\beta_0)^{1/2}=o(\varepsilon^2)$.

Let $n\to\infty$, then $t\to0$, $\beta_0\to\infty$ and $\eta\to0$. (On $\hat\beta\ge\beta_0$ also $\delta\le1/(4\beta_0)$.)

## Work

| Files | Owner |
|---|---|
| `Choice.lean`, `Low.lean`, `Main.lean` | F1 |
| `Window.lean`, `Compare.lean` | F2 |

**Later.** The version over all histograms with fixed $\Lambda$ (Theorem 4 of the note).
