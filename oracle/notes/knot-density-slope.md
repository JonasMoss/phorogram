# The histogram needs the slope, and the knot density is the slope

*By an AI agent. The identity, Theorem 1 with its corollary, the counterexample to it without a cap, Theorem 2 and Proposition 3 (for increasing $f$) are verified in [Lean](../lean/SlopeRule.lean), and the versions of both theorems on the whole line in [LineSlope](../lean/LineSlope.lean). The constants of section 3 are not part of what is verified. Numbers are simulations ([sim/slope](../sim/slope/README.md)).*

**Question.** Can the knot density $a=(f'^2/(6f))^{1/3}$ help a rule without a pilot to reach the oracle's constant $C\approx0.22$?

**Answer.** Not as a place to put the knots. That gives $3/(2\cdot6^{1/3})\approx0.83$, which is $3.8\,C$. But the search for the best histogram uses $f$ through $f'$ only, and $f'=\pm\sqrt{6fa^3}$. So the knot density with a sign is what the search needs to know, and a consistent estimate is enough if long bins are excluded. No rate is needed.

Notation: $\varepsilon=n^{-1/3}$, $\Gamma=F_n-F$, $L(H)=\int(H-f)^2$, $H$ has heights $N_I/(n|I|)$, $f\in H^1[0,1]$ is a density. $G_H(x)=F_n(x)-\int_0^xH$, which is zero at the edges.

## 1. The identity

For a function $s$ let
$$
K_s(H)=\int H^2-2\int G_H\,s=\sum_I\Big\{\frac{N_I^2}{n^2|I|}+\frac2n\sum_{X_i\in I}s_I\,(X_i-\operatorname{mid}I)\Big\},
$$
the second form if $s=s_I$ is constant on each bin. Integration by parts gives $\int Hf=\int f\,dF_n+\int G_Hf'$, so
$$
L(H)=K_{f'}(H)+\int f^2-2\int f\,dF_n .\tag{1}
$$
The last two terms do not depend on $H$. For any $s$ and $e=s-f'$, up to the same constant,
$$
L(H)=K_s(H)+2\int G_H\,e .\tag{2}
$$
$K_s$ is additive over bins, so a shortest path finds its minimum. The [intrinsic histogram](intrinsic-histogram.md) minimizes over $H$ and one slope per block together. That a constant may be added to the pilot is in [general-pilots.md](general-pilots.md).

## 2. A consistent slope is enough

> **Theorem 1.** Let $\hat s$ be computed from the same sample, with $\mathbb E\|\hat s-f'\|_2^2\to0$. Let $\widehat H_\beta$ minimize $K_{\hat s}$ over the histograms with bins of length at most $\beta\varepsilon$, up to $o(\varepsilon^2)$. Then
> $$\lim_{\beta\to\infty}\limsup_{n\to\infty}n^{2/3}\,\mathbb EL(\widehat H_\beta)=C\int(f|f'|)^{2/3}.$$

*Proof.* Let $h$ be a histogram with such bins. By (2) and the choice of $\widehat H_\beta$, $L(\widehat H_\beta)\le L(h)+2\int(G_{\widehat H_\beta}-G_h)e+o(\varepsilon^2)$. For bins of length at most $w=\beta\varepsilon$, on each bin $G_H$ is $\Gamma$ minus its linear interpolation plus the same for $F$. So $\|G_H\|^2\le8\int D_w^2+2w^4\|f'\|^2$, where $D_w(x)$ is the largest $|\Gamma|$ of an interval in $[x-w,x+w]$, and $\mathbb ED_w^2\le C_fw/n$. Hence $\mathbb E\sup_H\|G_H\|^2\le C_f\beta^4\varepsilon^4$ for $\beta\ge1$, and the error has mean at most $C_f\beta^2\varepsilon^2(\mathbb E\|e\|^2)^{1/2}=o(\varepsilon^2)$. Let $h$ be the best histogram whose edges include the ends of $\lceil1/(\beta\varepsilon)\rceil$ equal blocks. Its limit tends to the oracle's as $\beta\to\infty$ by the upper bound for the oracle ([paper](../note/histograms.tex), appendix). The lower bound is the oracle's. $\square$

**In Lean.** `slope_sharp` is Theorem 1 in the form: for every $\eta>0$ there is $\beta_0$ so that for each $\beta\ge\beta_0$ the scaled risk is within $\eta$ of the limit for large $n$. `spline_sharp` applies it to the slope of the least squares linear spline with $J_n$ equal cells, for any $J_n\to\infty$ with $J_n^3/n\to0$. The proof is as above, except that the oracle's upper bound is taken from `short_competitor` and the window bound from `exists_window`, both in [FrequencyRule](../lean/FrequencyRule.lean).

> **Corollary (growing cap).** If $\beta_n\to\infty$ and $\beta_n^4\,\mathbb E\|\hat s-f'\|_2^2\to0$, then for bins of length at most $\beta_n\varepsilon$
> $$n^{2/3}\,\mathbb EL(\widehat H_{\beta_n})\to C\int(f|f'|)^{2/3}.$$

The error in the proof is at most $C_f\beta_n^2\varepsilon^2(\mathbb E\|e\|^2)^{1/2}$. A cap above $n^{1/3}$ is no cap, so $\beta_n$ needs no upper bound of its own. In Lean this is `slope_sharp_grow`, and Theorem 1 is the same theorem (`slope_sharp_cap`) for constant $\beta$. For every consistent slope there is such a $\beta_n$ (`exists_grow`), for example $\beta_n=(\mathbb E\|e\|^2+1/n)^{-1/8}$, but it depends on how fast the slope converges, hence on $f$. One sequence serves all $f$ whose slope error has a common known rate. Theorem 2 computes the cap from the data and serves all of $H^1[0,1]$ at once.

**Remarks.**

* *Compare with the condition $\|g-f\|=o(n^{-1/3})$ on a pilot $g$.* Here $g=\int\hat s$ may be much worse. The two conditions do not imply each other.
* *Some bound on the bins is needed.* Let $f'=\alpha\ne0$ on a stretch of length $\eta_n\to0$, let $\hat s=0$ there and $\hat s=f'$ elsewhere. Then $\|\hat s-f'\|^2=\alpha^2\eta_n\to0$. By Jensen $K_{\hat s}$ does not grow when two bins inside the stretch are merged. So there is a minimizer with at most two edges inside, and one of its bins covers a third of the stretch. The loss is at least of order $\alpha^2\eta_n^3$, which is not $O(n^{-2/3})$ if $\eta_n\gg n^{-2/9}$.
  In Lean (`cap_needed`) this is shown for $f(x)=2x$, $\hat s=0$ on $[0,\eta_n]$, $\hat s=2$ elsewhere, and for *every* near minimizer: on every sample in $[0,1)$, $K_{\hat s}(H)\le\inf K_{\hat s}+\tau$ gives $L(H)\ge\eta_n^3/48-\tau$ (`flat_loss`). To see this, merge all bins left of the one that contains $\eta_n$. The new $H'$ has a bin of length at least $\eta_n/2$, so $L(H')\ge\eta_n^3/24$, and $K_{\hat s}(H)=K_{\hat s}(H')+\|H-H'\|^2$. With $\eta_n=n^{-1/9}$ the scaled loss tends to infinity, though $\|\hat s-f'\|^2=4\eta_n\to0$.
* *In terms of the knot density.* If $\hat q$, $\hat f$ and a sign $\hat\sigma$ are such that $\hat\sigma(6\hat f\hat q^3)^{1/2}\to f'$ in $L^2$, the theorem applies.

**On the whole line.** Let $f\in H^1(\mathbb R)$ be a density. $H$ has finitely many bins that contain all observations and is zero elsewhere, so stretches without observations need no bin. $G_H=F_n-\int_{-\infty}^\cdot H$ is zero at the edges and outside the bins. So (1) and (2) hold with integrals over $\mathbb R$, without a boundary term (`lineLoss_slope`).

> **Theorem 1 on the line.** There is a universal $A$ such that for $n\ge2$ and $3w(\int f^2+1)\le\frac14$ the following holds. There is a random variable $S\ge0$ with $\mathbb ES\le A/n$ so that almost surely, for all $\hat s\in L^2(\mathbb R)$ and every $\widehat H$ that minimizes $K_{\hat s}$ up to $\tau$ over the histograms with bins of length at most $w$,
> $$L(\widehat H)\le L_*+\frac{4S}w+\tau+4\big(8wS+8w^4\|f'\|^2\big)^{1/2}\|\hat s-f'\|,$$
> where $L_*$ is the oracle's loss, without a bound on the bins. So Theorem 1 and its corollary hold for every density in $H^1(\mathbb R)$, if also $\beta_n\varepsilon\to0$.

*Proof.* Divide the line into cells of length $w$. In each window of three cells the squared count errors of all intervals are at most $Z_i$, with $\mathbb EZ_i\le A'p_i/n$ where $p_i$ is the mass of the window. There is no extra term $1/n$, so $S=\sum_iZ_i$ has mean at most $3A'/n$ although there are infinitely many cells. As before this gives $\|G_H\|^2\le8wS+8w^4\|f'\|^2$ for all allowed $H$ at once.

*The competitor.* Take any histogram and cut each bin longer than $w$ into equal pieces of length in $(w/2,w]$. The squared bias does not grow, and the count errors of the pieces cost at most $4S/w$ together. So near every histogram there is one with short bins that is worse by at most $4S/w$, which has mean $O(n^{-2/3}/\beta)$ for $w=\beta\varepsilon$ (`refine_loss`). No partition into blocks and no treatment of the tails is needed. $\square$

In Lean this is `line_slope_oracle`, with `line_slope_sharp` for large $\beta$ and `line_slope_sharp_grow` for $\beta_n\to\infty$. `gauss_slope_sharp` is a complete rule. The slope is the derivative of a normal kernel estimate with bandwidth $b_n\to0$, $nb_n^3\to\infty$, for example $n^{-1/6}$. It needs no correction at a boundary, and its risk is at most $\rho_f(b)+c/(nb^3)$ with $\rho_f(b)\to0$. A measurable minimizer exists for every measurable slope (`exists_slope_rule`). As in the corollary, the growth of $\beta_n$ may depend on $f$. The cap from the data below removes this. The number of bins is not controlled, only the loss.

**The cap from the data.** $\phi_k=\sqrt2\cos\pi kx$, $c_k=\int f\phi_k$, and $u_k$ is the U-statistic for $c_k^2$. Let $T=n^{1/3}$, $M=\lfloor T\rfloor$, $m=\lfloor\sqrt M\rfloor$, and let $\hat s_m=(P_mdF_n)'$ be the slope of the cosine series estimate with $m$ frequencies. For any slope $\hat s$ from the same sample put
$$
A=\|\hat s-\hat s_m\|^2+\Big(\sum_{m<k\le M}(\pi k)^2u_k\Big)_++T^{-1/2},\qquad\hat\beta=\max\{2^j:j=0\text{ or }2^j\le A^{-1/8}\}.
$$

> **Theorem 2.** Let $\hat s$ be computed from the sample, with $\mathbb E\|\hat s-f'\|^2\to0$ at any rate. Let $\widehat H$ minimize $K_{\hat s}$ over the histograms with bins of length at most $\hat\beta\varepsilon$, up to a deterministic $o(\varepsilon^2)$. Then $n^{2/3}\,\mathbb EL(\widehat H)\to C\int(f|f'|)^{2/3}$ for every density $f\in H^1[0,1]$.

The cap does not use $f$ or the rate of $\hat s$. With $\hat s=\hat s_m$ this is one rule for all of $H^1[0,1]$ (`adaptive_sharp`). $P_mdF_n$ itself is a bad density estimate: for a density with kinks its squared error is of order $m^{-3}=n^{-1/2}$, far above the oracle's $n^{-2/3}$.

*Proof.* Let $J=\|f'\|^2$, let $N=\|\hat s_m-(P_mf)'\|^2$ be the noise of the pilot, $\omega^2=\sum_{m<k\le M}(\pi kc_k)^2$, and $\Delta$ the error of $\sum(\pi k)^2u_k$ as an estimate of $\omega^2$. Then $\mathbb EN\le20m^3/n\le20/T$ and $\omega\to0$. $\Delta$ has a linear part with variance at most $CM^2/n$ and a degenerate part with variance at most $CM^5/n^2$, so $\mathbb E\Delta^2\le C/T$ (`midEnergy_error`).

*One sample* (`slope_compare_low`). Let $h$ be a histogram that is allowed. In (2) split $e=\hat s-f'$ into $\hat s-(P_Mf)'$ and $(P_Mf-f)'$. By parts the second gives $\int(\widehat H-h)(P_Mf-f)$, at most $(\sqrt{L(\widehat H)}+\sqrt{L(h)})\|f-P_Mf\|$. So for every $\kappa>0$
$$
(1-\kappa)L(\widehat H)\le(1+\kappa)L(h)+\tfrac2\kappa\|f-P_Mf\|^2+4\,(8V+8\hat\beta^4\varepsilon^4J)^{1/2}\,\|\hat s-(P_Mf)'\|+o(\varepsilon^2),
$$
where $V=\int D_w^2$ at $w=\hat\beta\varepsilon$ as in Theorem 1, and $\|f-P_Mf\|^2=o(\varepsilon^2)$.

*The cap against the error.* By Young's inequality with weight $\delta\hat\beta^{-4}$ the third term is at most $\varepsilon^2$ times
$$8\delta\hat\beta^{-5}T^8V^2+8\delta+16\delta J+\tfrac2\delta\,\hat\beta^4\|\hat s-(P_Mf)'\|^2.$$
Sum the first term over all $2^j\le T$ in place of $\hat\beta$. Since $\mathbb EV^2\le C(w/n)^2$, the sum has mean at most $C\delta$. For the last term, $\|\hat s-(P_Mf)'\|^2\le2\|\hat s-\hat s_m\|^2+2N+2\omega^2$. Either $\hat\beta=1$ or $\hat\beta^8A\le1$, and $2\hat\beta^4\le\kappa'\hat\beta^8+1/\kappa'$. Since $\|\hat s-\hat s_m\|^2\le A$ and $\omega^2\le A+|\Delta|$, both
$$\hat\beta^4\|\hat s-\hat s_m\|^2\le\kappa'+(1+\tfrac1{\kappa'})\|\hat s-\hat s_m\|^2,\qquad\hat\beta^4\omega^2\le\kappa'(1+\sqrt T|\Delta|)+(1+\tfrac1{\kappa'})\omega^2 ,$$
and $\hat\beta^4N\le(1+\sqrt T)N$. As $\mathbb E\sqrt T|\Delta|\le C$, the last term has a mean of at most $C\kappa'/\delta+o(1)$.

*The competitor.* Fix $T_0$. If $\hat\beta\ge T_0$, let $h$ be the best histogram that contains the ends of $\lceil T/T_0\rceil$ equal blocks. If not, then $A\ge c(T_0)$, and $h$ has $\lceil T\rceil$ equal bins. There $T^2L(h)\le\kappa T^4L(h)^2+A/(\kappa c)$, with $\mathbb ET^4L(h)^2\le C$ and $\mathbb EA\to0$.

Let $n\to\infty$, then $\kappa'\to0$, $\delta\to0$, $\kappa\to0$ and $T_0\to\infty$. The lower bound is the oracle's. $\square$

**In Lean.** `data_cap` is Theorem 2, `spline_data_cap` the case of the linear spline with $J_n\to\infty$, $J_n^3/n\to0$. `adaptive_sharp` says that a measurable rule of this kind exists for $\hat s=\hat s_m$ that does not depend on $f$. The definitions are written out in [SlopeRuleCheck](../lean/SlopeRuleCheck.lean).

**The cap from the data on the line.** There is no cosine basis on $\mathbb R$, so two bandwidths of the normal kernel $\varphi_b$ take the place of $m$ and $M$. Let $p=T^{-1/2}=n^{-1/6}$ and $\varepsilon=T^{-1}=n^{-1/3}$, let $\hat s_p=\varphi_p'*dF_n$ be the slope of the kernel estimate, and let
$$
q=\frac1{n(n-1)}\sum_{i\ne j}\int(\varphi_p'-\varphi_\varepsilon')(x-X_i)\,(\varphi_p'-\varphi_\varepsilon')(x-X_j)\,dx,
$$
$$
A=\|\hat s-\hat s_p\|^2+q_++T^{-1/2},\qquad\hat\beta=\max\{2^j:j=0\text{ or }2^j\le A^{-1/8}\}.
$$

> **Theorem 2 on the line.** Theorem 2 holds with this $\hat\beta$ for every density $f\in H^1(\mathbb R)$, also with $a\hat\beta\varepsilon$ in place of $\hat\beta\varepsilon$ for a constant $a\ge1$.

*Proof.* As for Theorem 2, with four changes. $q$ is unbiased for $\omega^2=\|(\varphi_p-\varphi_\varepsilon)*f'\|^2\to0$, with $\mathbb E(q-\omega^2)^2\le C(n^{-2}\varepsilon^{-5}+n^{-1}\varepsilon^{-2})=2C/T$ (`energy_error`). The noise of $\hat s_p$ is at most $c/(np^3)=cT^{-3/2}$. $\varphi_\varepsilon*f$ takes the place of $P_Mf$, and $\|\varphi_\varepsilon*f-f\|^2=o(\varepsilon^2)$. The count errors come from the variables $S$ of Theorem 1 on the line at $w_j=a2^j\varepsilon$, summed over $j$ with weights $2^{-j}$. Only first moments are needed. The competitor is a near-oracle histogram cut into bins of length at most $w$ if $\hat\beta\ge2^{T_0}$. If not, it is the equal bins of a grid of width about $\varepsilon$ that contain observations, with $\mathbb ET^4L^2\le C$ (`grid_second`). $\square$

In Lean this is `line_data_cap`. `line_rule` says that one measurable rule, chosen before $f$, has the oracle's constant for every density in $H^1(\mathbb R)$. Its slope is the derivative of a normal kernel estimate with bandwidth $b_n\to0$, $nb_n^3\to\infty$. The definitions are written out in [LineSlopeCheck](../lean/LineSlopeCheck.lean). The result is asymptotic. Since $A\ge n^{-1/6}$, $\hat\beta\le n^{1/48}$, so $\hat\beta=1$ until $n\ge2^{48}$ and in practice the cap is the constant $a$. In [simulations](../sim/slope/line/README.md) the bandwidth decides: $n^{-1/6}$ without a scale fails on densities with narrow parts, and a cross-validated bandwidth with $a=12$ has 2.25, 1.59 and 1.32 times the oracle's loss at $n=10^3,10^4,10^5$ (geometric mean over ten normal mixtures).

**A bandwidth from the data.** Let $0<l_n\le h_n\to0$ and $nl_n^3\to\infty$.

> **Theorem 3.** Let $k$ be the least integer such that at least half of the pairs of observations are within $2^k$ of each other ($k=0$ if this holds for all $k$), and $Y=2^{-k}X$. Let $\hat b$ be any measurable function of $Y$, moved into $[l_n,h_n]$. Apply the rule on the line to $Y$ with the slope of the normal kernel estimate with bandwidth $\hat b$, and multiply the bins by $2^k$. This has the oracle's constant for every density $f\in H^1(\mathbb R)$.

*Proof.* (1) *Bandwidth.* Normal kernels are a semigroup, $\hat f_b=\varphi_{\sqrt{b^2-l^2}}*\hat f_l$ for $b\ge l$, and convolution with a density is a contraction. So the noise $\|\hat f_b'-\varphi_b*f'\|$ is at most its value at $b=l_n$, for all $b\ge l_n$ at once, and its mean square is $O(1/(nl_n^3))$. The bias is at most $\sup_{b\le h_n}\|\varphi_b*f'-f'\|\to0$. The slope is consistent for every choice in the window, and Theorem 2 applies (`any_band_sharp`).
(2) *Scale.* With $\sigma=2^j$ fixed, the loss of the bins $\sigma C$ for $f$ is $\sigma^{-1}$ times the loss of $C$ for $f_\sigma(y)=\sigma f(\sigma y)$, and the same holds for the oracle. So the rule with fixed $j$ is sharp for $f$, because (1) holds for $f_\sigma$. For $|k|\le J$ the excess loss is at most the sum of the $2J+1$ excess losses, each $o(n^{-2/3})$ in mean. For $|k|>J$ the loss is at most $C2^{-k}n+C$, since $\|H-\hat f_{\hat b}\|$ is within $\tau$ of its value at the equal bins (`scale_transfer`).
(3) *Tails of $k$.* If $2^k$ is small, one of the windows of length $4\cdot2^k$ on a grid has half of the observations. If $2^k$ is large, a quarter of them is outside $[-2^{k-2},2^{k-2}]$. Both have exponentially small probability, and the first also after multiplication by $2^{-k}$ and summation over $k$ (`median_tight`). $\square$

In Lean this is `any_rule`. $\hat b$ can be cross-validation. That the chosen function is measurable is a hypothesis. A change of units by a power of 2 changes the bins by the same factor. The window $[(n+1)^{-3/10}/10,(n+1)^{-1/10}]$ is allowed (`wide_window`). Theorem 3 says nothing about which $\hat b$ is best: all of them have the same constant, and they differ for real $n$.

**A constant in the cap.** The theorem holds with bins of length at most $c\hat\beta n^{-1/3}$ for every fixed $c\ge1$. In the proof $\hat\beta$ becomes $c\hat\beta$ in the bounds and the terms with $\hat\beta^4\|\cdot\|^2$ get a factor $c^4$, which $\kappa'$ absorbs. For large $n$, $c\hat\beta n^{-1/3}\le1$. All Lean theorems about the cap have this constant (`a` in `dataWidth a X s`).

**For real $n$ this cap is $c\,n^{-1/3}$.** Since $A\ge n^{-1/6}$, $\hat\beta\le n^{1/48}$, and $\hat\beta=1$ for all $n<2^{48}$ (`dataWidth_small`). So with $c=12$ it is the bound of the simulations. A larger $c$ is not better: in [simulations](../sim/slope/duel/README.md#the-bound-on-the-bins-and-the-guard) $c=1$ protects the string slope where a density has flat and steep parts.

**The number of terms by cross-validation.** The simulated cosine pilot takes the $\hat m\le n^{1/3}$ that minimizes $\sum_{k\le m}(\frac1n-u_k)$, with $u_k$ the mean of $\varphi_k(X_i)\varphi_k(X_j)$ over the pairs $i\ne j$. Its slope is consistent in probability for every $f\in H^1[0,1]$ (`level_consistent`), so the rule has the oracle's loss up to $o(n^{-2/3})$ in probability (`level_program`). *Proof.* Let $c_k$ be the coefficients of $f$ and $m_0=\lceil\varepsilon n^{1/3}\rceil$. If $\hat m<m_0$, the criterion at $m_0$ gives $\sum_{\hat m<k\le m_0}c_k^2\le C\varepsilon n^{-2/3}$ in mean, so at most $C\varepsilon$ of the energy of $f'$ is lost there, and $o(1)$ above $m_0$. If $\hat m\ge m_0$, then $(\hat m-m_0)/n\le\sum_{m_0<k\le\hat m}u_k$. Here $\sum_{k>m_0}c_k^2=o(n^{-2/3})$, and the partial sums of the degenerate parts are $O(n^{-3/4})$ uniformly, from $s_{k+1}^2\le(1+\frac1l)s_k^2+(1+l)v_{k+1}^2$ with $l=n^{1/6}$. So $\hat m\le\kappa n^{1/3}$ with probability tending to one for every $\kappa>0$, and the noise of the slope is at most $20\kappa^3$ in mean. $\square$

An earlier version of the rule had $\hat s=(P_mdF_n)'$ with $m=\lfloor n^{1/9}\rfloor$ and $\hat\beta=\max\{1,((\sum_{m<k\le M}(\pi k)^2u_k)_++n^{-1/32})^{-1/8}\}$, $M=\lfloor n^{3/8}\rfloor$. It is bad for real $n$. On [eight densities](../sim/slope/duel/README.md) its loss is 1.1 to 14 times the oracle's at $n=10^5$, about four times on average, no better than the taut string. Choosing the pilot by the error of its slope, or making its slope 15% steeper, does not help on average either. An ordinary cross-validated spline or cosine pilot gives 1.26 on average.

## 3. A wrong slope, and why the taut string loses a factor 3

Let $\hat s=\sigma f'$ and let $H_\sigma$ minimize $K_{\sigma f'}$ over a fixed finite set of partitions.

> **Proposition 3.** On every sample $L(H_\sigma)$ is nonincreasing in $\sigma$ for $\sigma\le1$ and nondecreasing for $\sigma\ge1$. If $f'>0$ and the set contains the partition of the greatest convex minorant of $F_n$ and has edges at points of the graph of $F_n$, then for large $\sigma$ the minimizer $H_\sigma$ is the slope of that minorant, the Grenander estimator.

*Proof.* By (2) $K_{\sigma f'}=L-2(\sigma-1)\int G_Hf'$ up to a constant. Add the two optimality inequalities for $1\le\sigma<\sigma'$: $\int G_Hf'$ is not smaller at $\sigma'$. Put this into the one at $\sigma$: $L$ is not smaller at $\sigma'$. For $\sigma\le1$ the same. For large $\sigma$ the largest $\int G_Hf'$ decides, that is the least $\int F_Hf'$ with $F_H=\int_0^\cdot H$. $F_H$ is a polygon with vertices on the graph of $F_n$, so it is nowhere below the minorant. $\square$

**In Lean.** `slope_steep` and `slope_flat` are the first sentence. `steep_limit` is the second, for the histograms with edges in any finite set that contains $0$, $1$ and the sample: a histogram whose integral is the greatest convex minorant exists, every minimizer equals it for $\sigma\ge\sigma_0$, and for $\sigma\ge1$ no minimizer has a larger loss than it. $f'>0$ is needed almost everywhere only. $\sigma_0$ depends on the sample. Bins are closed on the left, so for decreasing $f$ and the concave majorant one has to reflect the interval. That case is not in Lean.

So on a monotone stretch **the taut string is this rule with the right sign and an infinite slope**, and its constant is $G\approx0.664$ ([Kulikov and Lopuhaä](https://arxiv.org/pdf/math/0602244)). What it lacks to be sharp is the size of the slope, that is the knot density.

In the Brownian model a bin of length $w$ has the bias term $(2\sigma-1)w^3/12$ in $K_\sigma$ in place of $w^3/12$. For $\sigma\le\frac12$ nothing stops long bins. Loss divided by that for $\sigma=1$ on the same paths, mesh $1/64$, bins at most $10$ units:

| $\sigma$ | 0.45 | 0.55 | 0.65 | 0.75 | 1 | 1.5 | 3 | 10 | 1000 |
|---|---|---|---|---|---|---|---|---|---|
| ratio | 23 | 12 | 4.4 | 2.2 | 1 | 1.7 | 2.5 | 2.7 | 2.7 |

The first two entries depend on the largest bin allowed. The last ones tend to $G/C\approx3.0$ for finer meshes and longer paths: the minorant itself has loss $0.663$ to $0.665$ (standard error up to $0.003$) away from the ends of the path. So **too steep costs at most a factor of about 3, too flat has no bound.** For small errors the excess is about $2.5(\sigma-1)^2$ in units where the oracle has $0.22$.

## 4. How long a stretch the slope needs

The unit of length is $\ell=(f/(nf'^2))^{1/3}$. A nominal knot spacing is $6^{1/3}\ell\approx1.8\,\ell$. A line fitted to a stretch of $A$ units has slope error $\sqrt{12/A^3}$ relative to $f'$. With section 3 this predicts an excess of $30/A^3$, again in units where the oracle has $0.22$. Same model, mesh $1/48$, relative excess over the oracle:

| Stretch $A$ | 6 | 8 | 12 | 16 | 24 |
|---|---|---|---|---|---|
| Slope only | 55% | 20% | 6.6% | 2.8% | 1.0% |
| Line with its level, as target | 57% | 31% | 14% | 7.3% | 3.4% |

The jumps between neighbouring lines cost about $5/A^2$, more than the slopes do. In this model the slope is constant and they can simply be left out. If $f$ is curved this can hurt, and a continuous spline is better (section 5). So about 7 nominal knots per fitted slope are enough for 7 percent, if $f$ is straight there.

**A rule that did not work well.** At each $x$ widen a window until its slope is $z$ standard errors from zero. That is a fixed number of nominal knots per window. Ratio of mean loss to the oracle's, standard errors in brackets:

| Density | $n$ | Cosine pilot, $m$ from the data | $z=4$ | $z=6$ | $z=8$ |
|---|---|---|---|---|---|
| cosine | $10^3$ | 1.27 (0.05) | 1.67 (0.03) | 1.47 (0.02) | 1.48 (0.02) |
| cosine | $10^4$ | 1.17 (0.08) | 1.70 (0.05) | 1.44 (0.03) | 1.40 (0.03) |
| kinks | $10^3$ | 2.04 (0.04) | 2.98 (0.15) | 4.25 (0.22) | 4.32 (0.23) |
| kinks | $10^4$ | 1.84 (0.04) | 2.08 (0.05) | 2.91 (0.13) | 3.86 (0.18) |

It is worse than the cosine pilot in every row. A likely reason is that windows across a kink or a mode give a slope that is too flat, the expensive direction. The cosine density also favours the cosine pilot. For fixed $z$ the rule is not sharp either.

## 5. Relation to the other rules without a density pilot

* **[Residual to the histogram's own lines](relaxed-cuts.md)** ($\|(I-P)H\|^2$, $P$ on broken lines). The same cap on the bins. The slope is that of the candidate $H$, not of the sample.
* **Penalty on high frequencies** (`penalized-sharp.md` on the branch `claude/optimistic-brown-l8xkws`, one version in Lean). It uses the same integration by parts to show that $P_mH$ is close to $P_mdF_n$. Its condition is on the level, $\|f-P_mf\|=o(n^{-1/3})$, and it does not say that only the slope counts.
* **[Taut string as an added penalty](penalized-intrinsic.md)**. There the string smooths each candidate, and its weight tends to zero. Section 3 is about the string of the sample.

**The wave.** [wave.md](../sim/penalized/wave.md) finds that broken lines distort the fit at the ends of the blocks. Here the same samples and menus are used with three targets: the candidate's own broken line, the broken line fitted to the sample, and the continuous linear spline fitted to the sample. Mean scaled loss, 100 samples, bins of at most 6 cells. In brackets the slope of the fitted histogram on the blocks relative to that of $f$ (1 is right).

| $n$ | Blocks | Own line | Line of the sample | Spline of the sample |
|---|---|---|---|---|
| 4,096 | 4 | 4.49 (0.96) | 4.40 (0.96) | 4.36 (0.96) |
| 4,096 | 8 | 6.68 (0.63) | 4.86 (0.82) | 4.43 (1.02) |
| 4,096 | 16 | 5.12 (0.00) | 4.90 (0.79) | 4.42 (1.05) |
| 32,768 | 4 | 4.79 (0.99) | 4.77 (0.99) | 4.75 (0.99) |
| 32,768 | 8 | 5.37 (0.93) | 5.16 (0.94) | 4.77 (1.01) |
| 32,768 | 16 | 5.63 (0.72) | 4.58 (0.91) | 4.33 (1.02) |

Paired standard errors of the differences from the first column are at most $0.08$. So there are two effects. A histogram that is too flat has a flat line of its own, and the score does not see it. This is the expensive direction of section 3. And the jumps between blocks cost something as well. The number of blocks is given here, not chosen. The spline is a pilot, but a crude one: 4 to 16 pieces. Code: [sample_target.py](../sim/penalized/sample_target.py).

## 6. Open

1. *A taut string with finite slope.* The string gives the signs. The size is the least squares slope of the sample over $2k+1$ pieces of the string, $k=\operatorname{round}(n^{1/6})$, plus one standard error. Then $K_{\hat s}$ is minimized. In [simulations](../sim/slope/duel/README.md#a-taut-string-with-a-finite-slope) this brings the string from 3.0 to 1.27 times the oracle's loss at $n=10^5$, on average over eight densities, level with the cosine pilot (1.25) and with a smaller worst case (1.48 against 1.59). The slope is [consistent](string-slope.md) for every $f\in H^1[0,1]$ (verified in [Lean](../lean/StringSlope.lean)), so with the bound of Theorem 2 and a guard the rule is sharp. Without the guard it is sharp in probability (`string_program`). The mean of this slope and the cosine pilot's is also consistent, and better than both in [simulations](../sim/slope/duel/README.md#the-two-slopes-combined).
2. *Is a slope estimate necessary?* In this sense yes: a sharp histogram is nearly the best one for the slope $f'$ and for no other slowly varying slope, up to sets where $f'=0$. For slopes in compact sets of $L^2$ this is verified in [Lean](../lean/SlopeNeeded.lean). See [slope-necessary.md](slope-necessary.md) for the conditions that this needs.
3. *Excess risk.* If the quadratic law holds in the sample, a slope with relative error $r_n$ costs $r_n^2$. For smooth $f$ away from modes that is $n^{-2/5}$, against the bound $n^{-1/15}$ from the triangle inequality with a pilot of risk $n^{-4/5}$. Heuristic.
