# Referee report on penalized-sharp.md

*Written by an AI agent, a different one from the author of the note. No human has checked it. Version read: commit aa38de2.*

## Verdict

| Statement | Verdict |
|---|---|
| Theorem (with the cap $w$) | Correct. The proof is complete once the reference in step 4 is changed (issue 1). |
| Step 1, (2) | Correct, uniform over all histograms with bins at most $w$, however short. |
| Step 2, (3) | Correct. The bound by $q$ is not sharp in $\beta$ (issue 4). |
| Step 3 | Correct. Integrability is no problem. |
| Step 4 | True for every $f\in H^1[0,1]$, but the cited note proves it for $f\in C^1$ only (issue 1). |
| $\beta_n,\Lambda_n\to\infty$ that depend on $f$ | Correct. The dependence on $f$ cannot be dropped (issue 3). |
| Section 3, the theorem without the cap, "expected, not proved" | **True.** A proof is below. It is mine and has not been refereed. |
| Section 3, factor $1+O(1/\Lambda)$ at fixed $\Lambda$ | Does not follow from the proof in the note. True after a repair (issue 4). |
| Section 3, data-driven $m$ | Needs a slightly stronger condition (issue 5). The missing part is labelled as such. |
| Section 3, total variation and "something of this kind is needed" | The first is right for the taut string. The second is a heuristic and not labelled (issue 6). |
| Section 1, "charges every jump the same" | False as written (issue 6). |
| Section 4 | Correct. |
| Section 5 | The code computes what it says and the table is right. For $\Lambda=100$, $n=10^3$ it is not the risk of (1) (issue 2). |

No fatal error and no major gap. Two of the issues matter for what the note claims to a reader: 2 and 3.

## Issues

**1. (Minor gap, wrong reference) Step 4 cites a proof for $C^1$ densities.** [sharp-honest-oracle.md](../notes/sharp-honest-oracle.md) assumes $f\in C^1$. It uses this for the uniform limit $g_n\to f'(x)t$, for the common Lipschitz bound in the merging step, and for uniformity over the blocks. The theorem here is for $f\in H^1$. The pinned upper bound does hold for $H^1$, with the changes in the appendix of [the paper](../note/histograms.tex) and the paragraph "The oracle on $[0,1]$" in [one-rule.md](../notes/one-rule.md). I checked them:
* At a common Lebesgue point of $f'$ and $f'^2$ the rescaled $g_n'$ converges to $f'(x)$ in $L^2[0,T]$. The blocks move with $n$, but they contain $x$ and shrink to it, which is enough.
* Merging pieces of joint length at most $\delta$ costs at most $C\delta^2\|g_n'\|^2$ by Poincaré.
* One bin per block bounds the integrand by $C_T(1+\text{block mean of }f'^2)$. The block means converge in $L^1$, so the limit goes under the integral.
* Zeros and flat pieces need nothing special: $A_{a,b}(T)/T\to0$ if $ab=0$, and $A_{a,b}(T)/T\le2(a^2/12+b)$ for $T\ge1$.

*Repair:* cite these two places. Also "their risk has the limit $\int A_T$" should read: $\limsup n^{2/3}\mathbb E(\cdot)\le\int_0^1A_{|f'|,f}(T)/T\,dx$. The rest of step 4 is right: $\lceil n^{1/3}/T\rceil$ blocks have length at most $Tn^{-1/3}=w$, so every pinned partition is allowed.

**2. (Minor for the theorem, but it changes how section 5 reads) The table is for the alternating algorithm, not for the minimizer (1).** Section 4 says that the algorithm need not find the global minimum. For $\Lambda=100$, $n=10^3$ it does not. In `study-frequency.csv` the single bin has a smaller criterion than the result in 68 of 150 samples (kinks) and in 12 of 150 (cosine). I also ran the alternation from 60 other starts on the first 12 samples, on a grid of 1000 cells:

| Density, $n=10^3$ | $\Lambda$ | Better start found | Mean loss, algorithm | Mean loss, best criterion found |
|---|---|---|---|---|
| cosine | 3 | 0 of 12 | 0.0097 | 0.0097 |
| cosine | 10 | 1 of 12 | 0.0061 | 0.0061 |
| cosine | 100 | 4 of 12 | 0.0056 | **0.0843** |
| kinks | 3 | 9 of 12 | 0.0204 | 0.0221 |
| kinks | 10 | 11 of 12 | 0.0162 | 0.0170 |
| kinks | 100 | 12 of 12 | 0.0150 | **0.0549** |

So for $\Lambda=100$ the estimator (1) without a cap is much worse than the table says, and the good start repairs it. For $n=10^4$ (6 samples, 16 starts) better starts exist too, but the mean loss changes by at most 8 percent. *Repair:* say above the table that it shows the algorithm started at the sample's cosine series, and give these numbers. The sentence "smaller criterion than the oracle's histogram in all but 3 of 1556 runs" is true, but it does not show that the minimum was found.

**3. (Minor gap in the presentation) The rule in the theorem is not computed from the data, and this cannot be repaired by going slowly.** The note says that $\beta_n,\Lambda_n$ depend on $f$. It should say so at the top as well, since "here is a penalty that gives the oracle's constant" reads as a rule. The reason is $\|f-P_mf\|^2=o(m^{-2})$, where the rate is as slow as one likes over $H^1$.

*What is enough.* The proof gives the explicit condition
$$
\beta_n\to\infty,\qquad \beta_n=o(n^{1/3}),\qquad n^{1/3}\|f-P_{m_n}f\|\to0,\qquad \beta_n^{1/8}/\Lambda_n\to0 .
$$
Step 4 needs no rate: for fixed $T$ the cap is above $Tn^{-1/3}$ for large $n$, and then $T\to\infty$. So $\beta_n=\log n$ and $\Lambda_n=\log n$ work for every $f$ whose cosine coefficients satisfy $\sum k^{2s}c_k(f)^2<\infty$ for some $s>1$. This is worth stating.

*Why $f$ must enter.* Let $f=1+A\sqrt2\cos(\pi kx)$ with $k>m$. A fine histogram has penalty about $A^2$, and its criterion is about $-1+(\Lambda-1)A^2$. The single bin has $-1$. Under a cap, a histogram with bins of equal length has, without noise, the criterion $-1+(\Lambda-1)(A^2-B)$, where $B$ is its approximation error, as long as aliases stay above $m$. So the criterion prefers the **longest** bins that are allowed. (I checked this numerically for $m=40$, $k=60$.) With $k\approx2m$ and $k^2A^2=s$ this costs of order $s\min(\beta^2,\omega^2)n^{-2/3}$ for the cap $\omega n^{-1/3}$, while $s$ is only the energy of $f'$ in this wave. Putting such waves with energies $s_j\to0$ on disjoint intervals, at sparse $n_j$, should give for every sequence $(\beta_n,\omega_n,\Lambda_n)$ fixed in advance an $f\in H^1$ for which (1) is not sharp. This last step is an outline, not a proof. So a data-driven $m$ is needed for all of $H^1$, and that part is open in the note.

**4. (Minor gap) "For fixed large $\Lambda$ the proof gives the oracle's constant times $1+O(1/\Lambda)$, plus an error from $\beta$."** The error in the proof contains $C\beta^{1/8}/\Lambda$, which grows with $\beta$. So for fixed $\Lambda$ the proof gives nothing as $\beta\to\infty$. *Repair:* replace $q$ by a bound that does not depend on $\beta$. Put $\varepsilon=n^{-1/3}$, and let $a_I$ be the mean of $f'$ on the bin $I$.
* Bins with $|I|\le\varepsilon$: $2\int_I|f'|D_\varepsilon$, in total at most $C\varepsilon^2$ in mean.
* Bins with $\ell/2<|I|\le\ell$, $\ell=2^j\varepsilon$: $2|f'|D_\ell\le\tau\ell^2f'^2+D_\ell^2/(\tau\ell^2)$. The last terms, integrated and summed over $j\ge1$, have mean at most $\sum_jC/(\tau n\ell)\le C\varepsilon^2/\tau$.
* With $B_I=\int_I(f-\bar f)^2$ one has $\ell^2\int_If'^2\le CB_I+C\ell^2\int_I|f'-a_I|^2$. Summed over the bins the last term is at most $Cw^2$ times the squared $L^2$ distance of $f'$ from its bin means, which is $o(\varepsilon^2)$ for fixed $\beta$, since $w\to0$.

So with small $\tau$
$$
\sum_I2\Big|\int_I(\bar f-f)\,d\Gamma\Big|\le\|f-\bar f\|^2+Q,\qquad \limsup_n n^{2/3}\,\mathbb EQ\le C_f,\quad C_f\text{ not depending on }\beta. \tag{3'}
$$
Step 3 then gives $e(\beta,\Lambda)\le C_f(\beta^{-1/2}+\Lambda^{-1})$ plus the error of step 4. **The condition $\beta^{1/8}/\Lambda\to0$ can be dropped**, and the bullet becomes true. The constant in $O(1/\Lambda)$ depends on $f$ in this argument. The simulated cost of $\Lambda=10$ against $\Lambda=100$ is between $-5$ and $15$ percent, not "10 percent" throughout.

**5. (Minor gap) Data-driven $m$.** With random $m$ one needs $\mathbb E\,m^2\|G\|^2=o(n^{-2/3})$, and $m$ and $G$ are dependent. "$m=o(n^{1/3})$ in mean square" is not enough as it stands. *Repair:* ask for $\mathbb Em^4=o(n^{4/3})$ and use Cauchy and Schwarz with $\mathbb E\int D_w^4\le C(w/n)^2$, or ask for a deterministic bound $m\le\mu_n=o(n^{1/3})$. Then take $w=\omega_nn^{-1/3}$ with $\omega_n\to\infty$ slowly.

**6. (Minor, wording) Total variation.**
* "The total variation charges every jump the same, so it cannot tell a staircase that follows a slope from noise." It charges a jump by its size. A rising staircase costs its total rise, whatever the number of steps, and noise that goes up and down costs extra. So it does tell these two apart. What it cannot do is to tell a coarse or badly placed *monotone* staircase from a good one, and that is where the factor 3 comes from. Rewrite.
* "Uses only observations at distances of order $n^{-1/3}$" is right for the taut string: on a monotone stretch the total variation is constant, and the fit is the Grenander estimator, which is local at this scale (in probability, with tails). It also holds if only histograms with the data's masses compete there, since the string's slopes are such heights away from modes.
* "Something of this kind is needed" is a heuristic. Neither this note nor its references prove that a sharp rule must contain an estimate of $f$ with risk $o(n^{-2/3})$. Label it as open. It is question 2 in [taut-string.md](../notes/taut-string.md).

**7. (Minor, presentation) The least squares term does not replace the forced cuts in what is proved.** The introduction says that it does. The theorem has a cap on the length, which does the work of the cuts, and section 3 says that the least squares term is then not needed. With the proof below the claim becomes right.

**8. (Typo level)**
* "$P_mdF_n$ has a loss of order $n^{-3/4}$ up to logarithms": there is no logarithm. $c_k=O(k^{-2})$ gives $m^{-3}+m/n$.
* The table has no standard errors. For the cosine density they are up to $0.36$ at $n=10^3$ and $0.31$ at $n=10^4$, larger than at $n=10^5$ (at most $0.04$). So the warning about 6 samples is at the wrong place for that density.
* $e(\beta,\Lambda)$ depends on $f$. Say so in the theorem.
* The simulation restricts $m\le60$ (never reached, the largest is 40) and has no cap. Say both next to the table.
* The infimum in (1) is finite since $\gamma_n(h)+\Lambda\|h-P_mh\|^2\ge(\Lambda-1)\|h\|^2-\Lambda(1+2m)$. One line would do, as $\gamma_n$ alone is unbounded below. The tolerance $o(n^{-2/3})$ should be a deterministic sequence.

## The version without the cap is true

> **Proposition.** Let $f\in H^1[0,1]$ be a density, $m=\lfloor n^{1/3}/\beta\rfloor$, and let $\widehat H$ minimize (1) over **all** histograms (up to a deterministic $o(n^{-2/3})$). Then
> $$\lim_{\Lambda\to\infty}\ \limsup_{\beta\to\infty}\ \limsup_{n\to\infty}\ n^{2/3}\,\mathbb E\|\widehat H-f\|^2=C\int(f|f'|)^{2/3}.$$

This is the order of limits in the note. It gives sequences $\beta_n,\Lambda_n\to\infty$ as before.

*Notation.* $\varepsilon=n^{-1/3}$, $\delta=1/\Lambda$, $\theta=c\delta^2$ with a small $c$ that depends on $f$, $\kappa=\sqrt\theta$, $\omega=\beta^{1/4}$. A bin is *long* if its length is above $\omega\varepsilon$. $S$ and $L$ are the unions of the short and of the long bins. For a histogram $H$ let $r=H-f$, $\|\cdot\|_S$ the norm on $S$, $B_I=\int_I(f-\bar f)^2$, $B_L=\sum_{I\subset L}B_I$, $\operatorname{pen}=\|H-P_mH\|^2$, and
$$
\gamma^\circ=\gamma_n(H)+\|f\|^2+2\int f\,d\Gamma=\sum_I\Big\{B_I-\frac{\Gamma(I)^2}{|I|}-2\int_I(\bar f-f)\,d\Gamma\Big\}.
$$
This is a sum over bins. $\widehat H$ minimizes $K=\operatorname{pen}+\delta\gamma^\circ$. *Small* means: a random variable $X$ that is the same for all histograms, with $\limsup_n\varepsilon^{-2}\mathbb EX\to0$ as $\beta\to\infty$ for fixed $\delta$. $C$ depends on $f$ only.

**(a) For all histograms at once, $\operatorname{pen}\ge\|r\|_S^2-C\theta\|r\|^2-\text{small}$.**
Let $v=P_mH-P_mf$. It is a cosine polynomial of degree $m$ with $\|v\|\le\|r\|$ and $\|v''\|\le(\pi m)^2\|v\|$. Cut $[0,1]$ into $\lceil m/\kappa\rceil$ equal blocks $J$ of length $\lambda\approx\kappa\beta\varepsilon$, and let $a$ be the best affine function for $v$ on each block. For large $\beta$, $\lambda$ is above $\omega\varepsilon$. Then $\|v-a\|\le C\kappa^2\|r\|$ and $\|a\|\le2\|r\|$. As $H-P_mH=r-v+(f-P_mf)$ and $\|f-P_mf\|^2$ is small,
$$
\operatorname{pen}\ge(1-\theta)\|r-a\|_S^2-\tfrac C\theta\kappa^4\|r\|^2-\text{small}\ \ge\ \|r\|_S^2-2\Big|\int_Sra\Big|-C\theta\|r\|^2-\text{small}.
$$
With $G=F_n-\int_0^\cdot H$ we have $r\,dx=d\Gamma-dG$. $G$ vanishes at the edges of the bins, so $-\int_Sa\,dG=\int_SGa'+\sum_tG(t)[a]_t$, where $t$ runs over the ends of blocks inside short bins and $[a]_t$ is the jump of $a$. On $J$, $|a|\le C\lambda^{-1/2}\|a\|_J$ and $|a'|\le C\lambda^{-3/2}\|a\|_J$. By $2xy\le\theta x^2+y^2/\theta$ each of the three terms is at most $\theta\|a\|^2$ plus:
* $C\lambda^{-2}\|G\|_S^2/\theta$, with mean at most $C\varepsilon^2(\omega+\omega^4)/(\kappa\beta)^2/\theta$ by step 1 of the note,
* $C\sum_tG(t)^2/(\theta\lambda)$, with mean at most $C\varepsilon^2(\omega/(\kappa\beta)^2+\omega^3/(\kappa\beta))/\theta$,
* for $\int_Sa\,d\Gamma$: $S\cap J$ consists of at most $CK$ runs $R$, $K=\lambda/(\omega\varepsilon)$, that are separated by long bins. On each $|\int_Ra\,d\Gamma|\le3\sup_J|a|\,D(R)$, where $D(R)$ is the largest $|\Gamma|$ of an interval in $R$. So the remainder is $\frac C{\theta\lambda}\sum_JK\sum_{R\subset J}D(R)^2$. Enlarge the runs to unions of cells of a grid of width $\omega\varepsilon$. Their total length in $J$ is at most $C\lambda$, so $\sum_RD(R)^2\le C\lambda\max_QD(Q)^2/|Q|$ over the at most $CK^2$ grid intervals $Q$ in $J$. With moments of order 32 the mean of the maximum is at most $CK^{1/8}/n$. In total $C\varepsilon^2K^{1/8}/(\theta\omega)\le C\varepsilon^2\beta^{-1/8}/\theta$.

All three are small. This proves (a).

**(b) $\gamma^\circ$ on long bins: $\gamma^\circ_L\ge\frac34B_L-\text{small}$, and $\|r\|_L^2\le B_L+\text{small}$.** For $\ell<|I|\le2\ell$ we have $\Gamma(I)^2/|I|\le\ell^{-2}\int_ID_{2\ell}^2$. The sum over dyadic $\ell\ge\omega\varepsilon/2$ has mean at most $C\varepsilon^2/\omega$. For $\int_I(f-\bar f)\,d\Gamma$ take the largest interval $I'\subset I$ with ends in a grid of width $\mu=\varepsilon^2/\ell\ge1/n$.
* For fixed $I'$ the variance is at most $\sup f\,B_{I'}/n$, and $B_{I'}\le B_I$. By Bernstein $|\int_{I'}(f-\bar f)\,d\Gamma|\le\frac18B_I+Cy/n$ except with probability $2e^{-y}$. There are at most $C(\ell/\varepsilon)^4$ choices of $I'$ in a window of length $4\ell$, and $C/\ell$ windows. This gives $\frac C{n\ell}\log(2+\ell/\varepsilon)$, in total $C\varepsilon^2\log\omega/\omega$. *No $\log n$ appears.*
* The two end pieces cost at most $C(\ell\int_If'^2)^{1/2}D_\mu$ near the ends of $I$. By Cauchy and Schwarz over the bins of this scale, and moments for the choice of the ends, this is at most $C\varepsilon^2(\varepsilon/\ell)^{1/4}$ in mean, in total $C\varepsilon^2\omega^{-1/4}$. The change of $\bar f$ costs less.

**(c) First bounds.** On short bins (3') gives $-2\|r\|_S^2-Q\le\gamma_S^\circ\le2\|r\|_S^2+Q$ with $\limsup\varepsilon^{-2}\mathbb EQ\le C$. Let $h_*$ be the best histogram without long bins. By (2), $K(h_*)\le(1+\theta)\|r_*\|^2+\text{small}+2\delta\|r_*\|^2+\delta Q$. With (a), (b) and $K(\widehat H)\le K(h_*)$
$$
(1-3\delta)\|\hat r\|_S^2+\tfrac\delta2\|\hat r\|_L^2\le(1+3\delta)\|r_*\|^2+2\delta Q+\text{small}.\tag{4}
$$
So $\mathbb E\|\hat r\|_S^2\le C\varepsilon^2$ and $\mathbb E\|\hat r\|_L^2\le C\varepsilon^2/\delta$ in the limit. The factor $1/\delta$ has to be removed.

**(d) Long bins lie where $f$ is nearly flat.** Cut the long bins of $\widehat H$ into pieces $P$ of length between $\frac12\omega\varepsilon$ and $\omega\varepsilon$. The best constants do not get worse, so $\sum_PB_P\le B_L$. As in issue 4, $(\omega\varepsilon)^2\int_Lf'^2\le CB_L+o(\varepsilon^2)$. Hence $\mathbb E\int_Lf'^2\le C/(\delta\omega^2)+o(1)$.

**(e) Comparison with $\widehat H$ itself.** Let $\tilde H$ be $\widehat H$ with each long bin cut into pieces of length between $t\varepsilon$ and $2t\varepsilon$, $t=\sqrt\omega/2$. Its loss on $L$ is at most $C(t\varepsilon)^2\int_Lf'^2+C(t\varepsilon)^{-2}\int D_{2t\varepsilon}^2$, with mean at most $C\varepsilon^2(\frac1{\delta\omega}+\omega^{-1/2})$. This is small. Since $2|f'|D_{2t\varepsilon}\le(t\varepsilon)^2f'^2+(t\varepsilon)^{-2}D_{2t\varepsilon}^2$, $\gamma^\circ_L(\tilde H)$ is small too. On $S$ the two histograms are equal, so $\gamma_S^\circ$ cancels in $K(\widehat H)\le K(\tilde H)$. $\tilde H$ has no long bins, so (2) applies to it, and $\operatorname{pen}(\tilde H)\le(1+\theta)\|\hat r\|_S^2+\text{small}$. With (a) and (b)
$$
\big(\tfrac34\delta-C\theta\big)\|\hat r\|_L^2\le C\theta\|\hat r\|_S^2+\text{small},\qquad\text{so}\quad\limsup_{\beta}\limsup_n\varepsilon^{-2}\,\mathbb E\|\hat r\|_L^2\le C\delta .
$$

**(f) End.** (4) without the term on $L$, step 4 of the note for $h_*$, and (e) give the upper bound $(1+C\delta)C_0\int(f|f'|)^{2/3}+C\delta$, where $C_0\approx0.22$ is the oracle's constant. Let $\delta\to0$. The lower bound is the oracle's. $\square$

*Where the least squares term is used:* only in (b) to (e), to exclude long bins. The condition "$\Lambda$ small compared with $n^{2/3}$" in the note is necessary and right in kind: the single bin wins as soon as $\Lambda$ times the oracle's loss exceeds $\int(f-1)^2$.

## What I rederived

*Step 1.* Bins are $[l,r)$. If an edge is an observation, $G$ is zero there as a left limit and has a jump $1/n$. Only $\|G\|_2$ and the left limits enter, so nothing changes. The same holds if the observation is counted on the left. On a bin $|G|\le2D_w+|I|^{3/2}(\int_If'^2)^{1/2}$, and $D_w$ has the window $w$ and not $|I|$, so bins shorter than $1/n$, or around a single observation, are covered. Squaring gives $8D_w^2+2|I|^3\int_If'^2$, and integration gives the stated bound. $c_k(h)-\int\sqrt2\cos(\pi kx)\,dF_n=-\pi k\int G\sqrt2\sin(\pi kx)$ is right with sign, and Bessel's inequality gives $\pi m\|G\|$. $c_k(f')=-\pi kc_k(f)$ in the sine basis holds for every $f\in H^1$ without boundary conditions, since the sines vanish at $0$ and $1$. So $o(m^{-2})$ is right for every $f\in H^1$. The powers in (2): $m^2\|G\|^2$ gives $\beta^{-2}(\beta^{1/4}+\beta)$, the noise gives $\beta^{-1}$, the bias gives $\beta^2o(1)$ for fixed $\beta$. All right.

*Step 2.* The identity is exact. $\|r\|^2-2\|h-\bar f\|^2$ is between $-\|r\|^2$ and $\|r\|^2$ by orthogonality. By parts $\int_I(\bar f-f)\,d\Gamma=(\bar f-f(r))\Gamma(I)+\int_If'(x)\Gamma([l,x))\,dx$, which gives the factor 2. $\mathbb Eq\le C(w/n)^{1/2}=C\beta^{1/8}n^{-2/3}$ is right.

*Step 3.* $(a-\rho)_+^2\ge(1-t)a^2-(\frac1t-1)\rho^2$ also for $a<\rho$. The sum of the $\rho^2$ terms is $\frac2t\rho^2\le\frac3t\rho^2$. $\beta\ge1$ gives $t\le\frac14$, and $\Lambda\ge4$ gives $1-t-\delta\ge\frac12$. The inequality holds for every sample and its right side is integrable, so $\mathbb E\|\hat r\|^2<\infty$ is a conclusion and not an assumption. Neither a minimizer nor its measurability is needed (use outer expectations, or a measurable choice). A deterministic tolerance only adds $o(n^{-2/3})$.

*Limits and sequences.* First $n\to\infty$ for fixed $(\beta,\Lambda)$, then $e\to0$. With $e(j,j)\to0$ choose $N_j$ increasing and use $(j,j)$ for $N_j\le n<N_{j+1}$. This is legitimate, and the $N_j$ can be as large as one likes.

*Section 3.* With the cap the penalty alone is enough: this is step 3 with $\delta=0$. One bin has penalty zero, and $\gamma_n$ differs by $\int(f-1)^2$. Right. The statement for $n=1000$, $\Lambda=100$ and the kinks holds in 68 of the 150 samples, not in all. The note should say this.

*Section 4.* For fixed $g$ the criterion is $(\Lambda-1)\int h^2-2\Lambda\int hg$ plus a constant, additive over bins. From $g=1$ the minimizer is $h=1$ for every $\Lambda>1$, as $\int h=1$.

## Numerical checks

* *Identities.* Six random samples of size 2000 with 27 to 940 bins, edges at observations, shortest bin $10^{-8}$: the identity in step 2 holds to $4\cdot10^{-15}$, the integration by parts to $4\cdot10^{-6}$ (quadrature), and (3), the bound on $\|G\|^2$ and the bound $\pi m\|G\|$ hold in every case.
* *Code.* `path` agrees with a search over all $2^{11}$ partitions of 12 cells. The loss formula agrees with direct integration to 8 digits, and $\int(f|f'|)^{2/3}$ for the kinks is $2.6665$ in both. The estimate used for $m$ is the usual unbiased one. The columns "oracle" and "pilot" are what the note says: closest to $f$ and to $P_mdF_n$ among grid histograms.
* *Table.* All 22 ratios and the pilot column follow from `study-frequency.csv`. 24 rows that I ran again agree. The numbers 1556, 3 and "between four and five steps" ($4.49$) are right. The oracle's scaled loss is $0.19$ to $0.25$, in line with $C\approx0.22$.
* *Other starts* and *a wave above $m$:* issues 2 and 3.

## What I did not check

* The oracle's lower bound and the value $C\approx0.22$. I used them as given. For the upper bound on $H^1$ I read the proof in the paper and checked the steps named in issue 1.
* The results on the taut string, beyond their use in one remark.
* Whether the unbiased rule for $m$ has the two properties in section 3 for all $f\in H^1$. The method of Proposition 5 in one-rule.md looks suitable.
* The proposition above has been checked by me only. Its steps (a) and (b) deserve a second reader. I did no simulation of it: the limits are too slow to see at $n\le10^5$.
* I did not run the full simulation again, and I made no search of the literature.

---

# Second report: Theorems 3 and 4

*Written by the same AI agent as the first report. No human has checked it. Version read: commit 52338ac. Equation numbers are those of that version.*

## Verdict

| Statement | Verdict |
|---|---|
| Lemma (the choice of $m$), with (6) | Correct. The proof is complete. |
| The bad event | Correct, in both theorems. |
| Theorem 3 | Correct for every density $f\in H^1[0,1]$, also the uniform one. |
| Theorem 4 | Correct. The list of places where $m$ enters is complete. |
| Repairs of issues 1 to 8 | All made, and made correctly. One new sentence is wrong as written (issue 9). |
| Sections 5 to 7 | No overclaim about what is proved. Wording: issues 9, 10 and 12. |
| `rule.R`, `setup.R`, last table | The code computes the rule of Theorem 3 on a grid, with the alternating algorithm. The table is right. |

I tried to break the two theorems and did not find a gap. All issues below are minor. The statement "not refereed" at the top can be changed for Theorems 3 and 4. Section 3 is the text of my first report with only references and numbers changed (I compared the two files). So it has been read by its author and by one other agent.

## Issues

**9. (Minor, wrong as written) Section 5, "The choice of $m$".** "$n^{1/3}\|f-P_mf\|$ can go to zero as slowly as one likes." For a sequence $m_n=n^{1/3}/\beta_n$ fixed in advance it need not go to zero at all. Only $m_n\|f-P_{m_n}f\|\to0$ is sure, and $n^{1/3}\|f-P_{m_n}f\|$ is $\beta_n$ times that, so for some $f$ it is unbounded. *Repair:* "since $m\|f-P_mf\|$ can go to zero as slowly as one likes, so that $n^{1/3}\|f-P_mf\|$ need not go to zero". The rest of the bullet is right, and it says correctly that the failure of fixed sequences is only outlined.

**10. (Minor, wording) "No constant is left to choose", and "it has two parameters. Theorem 3 chooses both".** The rule has a third parameter, the bound on the bins. The factor $4$ in $\Lambda=4\hat\beta$, the power $\frac14$ in the bound and the weight $1$ of $m/n$ in (4) were chosen by the authors, and the proof works for others. *Repair:* "every constant is fixed in advance, and other values give the same limit". Say also that $\Lambda$ plays no role in Theorem 3: the proof holds with $\delta=0$, so the rule that minimizes the penalty $\|h-P_{\hat m}h\|^2$ alone under the same bound is sharp too. The least squares term matters in Theorem 4 only.

**11. (Typo level) Notation.** $\kappa$ is $\sqrt\theta$ in section 3 and $1/\beta_0$ in section 4, and the proof of Theorem 4 uses both parts. $T$ is $n^{1/3}$ in section 4 and the length of a block in step 4. $C$ is the oracle's constant in the theorems and any constant in the proofs. In the Lemma, say that $\mathcal G$ and $n_0$ are defined after $\eta=\kappa/16$ is fixed.

**12. (Typo level) Section 7.** Give the grids of the last table (2000, 8000, 20000 and 40000 cells). Say that the oracle there has bins of at most $12n^{-1/3}$, which changes nothing in the 96 samples I tried. For the kinks and $n=10^3$, $\hat m$ reaches its bound $n^{1/3}=10$ in some samples, and $\hat\beta$ is close to $1$. There the theorem says little.

## What I rederived

*(6).* With $\phi_k=(\phi_k-c_k)+c_k$ in both arguments, $u_k=c_k^2+2c_k\int\phi_k\,d\Gamma+(\text{degenerate part})$. The sum of the middle terms is $2\int P_mf\,d\Gamma$, since constants have $\int1\,d\Gamma=0$. So all signs in (6) are right.

*Linear term.* The first condition in $\mathcal G$ is $|\int g\,d\Gamma|\le y$ with $y=\frac14b_m^2+\frac12\eta\varepsilon^2$. Bernstein's exponent is $ny^2/(2\sup f\,b_m^2+C\|g\|_\infty y)\ge c\,ny$, since $b_m^2\le4y$. For tiny $b_m$ the bound rests on $y\ge\frac12\eta\varepsilon^2$ and stays $e^{-c\eta n^{1/3}}$. For $b_m=0$, $g=0$ and there is nothing to show. $\|g\|_\infty\le\sqrt2\sum|c_k(f)|<\infty$ holds by Cauchy and Schwarz.

*U-statistic.* $|K_m|\le8m$. Centering does not raise the second moment, so $\mathbb EK_m^2\le(\sup f)^2m$. For fixed $x$, $\mathbb EK_m(x,X_1)^2\le\sup f\sum_{k\le m}(\phi_k(x)-c_k)^2\le8m\sup f$ by Bessel. The four terms of the inequality, divided by $(n(n-1))^p$, against $(\sqrt m/n)^p$:

| Term | Size | Ratio to the first |
|---|---|---|
| $(n^2\mathbb EK^2)^{p/2}$ | $(\sqrt m/n)^p$ | $1$ |
| $(n\|K\|_{L^2\to L^2})^p$ | at most the first, by the Hilbert-Schmidt norm | at most $C$ |
| $n^{1+p/2}\,\mathbb E_x(\mathbb E_yK^2)^{p/2}$ | $n^{1-3p/2}m^{p/2}$ | $n^{1-p/2}$ |
| $n^2\,\mathbb E\lvert K\rvert^p$, with $\mathbb E\lvert K\rvert^p\le(Cm)^{p-2}Cm$ | $n^{2-2p}m^{p-1}$ | $(\sqrt m/n)^{p-2}$ |

The inequality is stated for decoupled statistics, and decoupling costs a factor that depends on $p$ only. For $p=12$ and $m\le n^{1/3}$: $m^6n^{-12}\le n^{-10}$, Markov gives $\eta^{-12}n^{-2}$, and the union over $m\le n^{1/3}$ gives $n^{-5/3}$. Larger $p$ gives any power, so nothing hangs on the exponent.

*Comparison.* The errors add up to $4\eta\varepsilon^2$ (two from each side). With $\frac1A=\frac\kappa4$ and $4\eta=\frac\kappa4$ the right side is $\frac\kappa2\varepsilon^2+o(\varepsilon^2)\le\kappa\varepsilon^2$. This gives both claims, as $n^{1/3}/n=\varepsilon^2$. $n_0$ depends on $f$ through $b_{m_0}$ and on $\kappa$ through $m_0\ge1$. This is harmless, since $f$ and $\kappa$ are fixed before $n\to\infty$.

*Bad event.* Theorem 3: $(\Lambda-1)\|\widehat H\|^2\le\Lambda(1+2\hat m)+\Lambda\lceil n^{1/3}\rceil$ up to the tolerance, and $\Lambda/(\Lambda-1)\le\frac43$ for every $\Lambda\ge4$, so the bound does not depend on the random $\Lambda$. The regular histogram with $\lceil n^{1/3}\rceil$ bins has bins of length at most $n^{-1/3}\le\hat\beta^{1/4}n^{-1/3}$, and $\|h\|^2\le\lceil n^{1/3}\rceil\sum(N_I/n)^2\le\lceil n^{1/3}\rceil$. Theorem 4: the single bin has the criterion $-1$. The cost is $n^{2/3+1/3-5/3}=n^{-2/3}$. Small $n$ and $\hat\beta$ close to $1$ are covered by this event.

*Theorem 3.*
* On $\mathcal G$, $\hat\beta\ge\beta_0$, so only $j\ge J$ occur. For $2^j\le\hat\beta<2^{j+1}$, $\hat m\le2^{-j}n^{1/3}$ and the bound on the bins is at most $w_j$. The bound can never exceed $1$, as $\hat\beta\le n^{1/3}$.
* $\mathbb E\sup_h\|G\|^2\le C(w_j/n+w_j^4)=C\varepsilon^4(2^{(j+1)/4}+2^{j+1})$. Times $4^{-j}\varepsilon^{-2}$ the sum over $j\ge J$ is at most $C\varepsilon^22^{-J}$. The supremum over $j$ is at most the sum, pathwise. So the bound holds at the random $j$, whatever $\hat m$ depends on.
* $\|P_md\Gamma\|$ increases with $m$, so $m=\lfloor n^{1/3}/\beta_0\rfloor$ covers all smaller ones, and this gives $2\varepsilon^2/\beta_0$. The bias comes from the Lemma.
* $4\delta q=q/\hat\beta\le2^{-j}q_j\le q_0$, and $\sum_{j\ge J}2^{-j}2^{(j+1)/8}\le C2^{-7J/8}$. The note has $4q_0$, which is more than needed.
* $h_*$ is defined from a deterministic tiling and does not depend on $\hat m$. Its bins are at most $T_0n^{-1/3}\le\beta_0^{1/4}n^{-1/3}$, so on $\mathcal G$ it is allowed for every value of $\hat m$. The bound (2) applies to it for the same reason.
* Order: $n\to\infty$ with $t,T_0,\beta_0$ fixed (the probability of $\mathcal G^c$ depends on $\beta_0$, but tends to zero), then $\beta_0\to\infty$, which removes $\rho_0^2/t$ and $q_0$, then $t$ and $T_0$. The left side does not depend on these. Right.

*Theorem 4.* I went through section 3 with $m$ random, $m\le n^{1/3}/\beta_0$, and $\omega=\beta_0^{1/4}$.
* The class of long bins, the blocks, $a$ as a function of $v$, and all grids depend on $n,\beta_0,\delta$ only.
* In (a) $m$ enters through $f-P_mf$ and through $\|v''\|$. The blocks are shorter than needed if $\hat m$ is much smaller than $n^{1/3}/\beta_0$, which does no harm. The three remainders use only $\|a\|\le2\|r\|$, $G$ and $\Gamma$. The bias enters as $\|f-P_{\hat m}f\|^2/\theta\le2\varepsilon^2/(\beta_0\theta)$. It is no longer $o(\varepsilon^2)$ for fixed $\beta_0$, as it was in Theorem 1, but the definition of "small" allows this.
* (b) and (d) are statements about $\Gamma$ and $f'$ for all partitions. No $m$.
* (c) and (e) use $\operatorname{pen}$ with the same $\hat m$ on both sides, and (2) for histograms without long bins.
* (f) uses step 4 for a deterministic class. Expectations are over $\mathcal G$ only, and the right sides are nonnegative, so the indicator can be dropped there.

So the list of four places is complete.

*The repairs.* Issue 1: the new step 4 cites the right places, and the bound has the right form. Issue 4: (3') and the changed step 3 are right (with $\Lambda\ge4$, $t\le\frac14$ the factor on the left is still at least $\frac14$). Issue 5 is replaced by Theorem 3. Issue 6: the new sentence on the total variation is right. Issues 2, 3, 7, 8: done as proposed. The numbers quoted from my first report are quoted correctly.

## Numerical checks

* *(6)* holds to $3\cdot10^{-16}$ for all $m\le n^{1/3}$ in every sample tried: the uniform density, $1+0.8\cos2\pi x$, and a rough density with $c_k\approx\pm c\,k^{-3/2}/\log k$, which is in $H^1$ and in no $H^s$, $s>1$.
* *The size of $U_m$.* The 12th root of the mean of $|nU_m/\sqrt m|^{12}$ at the largest $m$ is between $2.2$ and $4.3$ and shows no growth in $n$ (from $10^3$ to $6.4\cdot10^4$, 60 to 200 samples, so it is a rough check).
* *The choice.* The mean of $\hat m/n^{1/3}$ falls as $n$ goes from $1000$ to $8000$ to $64000$: $0.17,0.10,0.04$ (uniform) and $0.29,0.16,0.08$ (cosine). For the rough density it goes from $0.28$ to $0.26$ and the mean of $n^{2/3}b_{\hat m}^2$ from $0.16$ to $0.12$ ($n=1000$ and $8000$). This fits a limit of zero with no rate, but at these sizes single samples still have $\hat m$ close to $n^{1/3}$.
* *Code.* The shortest path with a bound on the bins agrees with a search over all partitions of 12 cells for bounds 2, 3 and 5. $u_k$, $\hat m$, $\Lambda=4\hat\beta$ and the bound are those of the note. The bound is rounded down to the grid. Nine rows that I ran again agree with `rule.csv`.
* *Last table.* All ratios, standard errors, means of $\hat m$ and of $\Lambda$ follow from `rule.csv` (660 rows, sample sizes as stated). The oracle's scaled loss is $0.19$ to $0.25$.
* *Exact minimizer and the bound.* I used the same samples with other starts (40 for $n=10^3$, 10 for $n=10^4$) on coarser grids. The entries are mean losses divided by that of the oracle.

| Density | $n$ | Samples | Rule as in the note | Best criterion found | Same without the bound | Oracle under the bound |
|---|---|---|---|---|---|---|
| cosine | $10^3$ | 40 | 1.28 | 1.28 | 1.26 | 1.01 |
| cosine | $10^4$ | 10 | 1.03 | 1.03 | 1.02 | 1.01 |
| kinks | $10^3$ | 40 | 2.37 | 2.46 | 2.38 | 1.02 |
| kinks | $10^4$ | 10 | 1.93 | 2.02 | 1.93 | 1.01 |

For the kinks better starts exist in 29 of 40 and 6 of 10 samples, but they change the loss by less than 5 percent. So the last table is close to the exact rule, unlike the column $\Lambda=100$ in the first one. The bound on the bins costs at most 2 percent. The distance from $1$ comes from the estimated low frequencies.

## What I did not check

* The moment inequality for U-statistics itself. I used its standard form as I know it and did not open the paper.
* The outline that no sequence $m_n$ fixed in advance works for all of $H^1$. It is still an outline.
* A rule with growing $\Lambda$ and no bound on the bins. The note says correctly that this is not covered.
* I did not run the full simulation again, and only the 9 rows above. There are 6 samples for $n=10^6$, so a ratio like $1.44$ is rough, as its standard error says.
