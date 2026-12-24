# A penalized histogram with the oracle's constant

*Proof by AI agents. A [second agent](../reviews/penalized-sharp-referee.md) refereed the version with a bound on the bins (Theorem 2), found it correct and wrote the proof without the bound (Theorem 1). The author of this note then read that proof line by line and found it correct. In a second report the same referee checked the repairs and Theorems 3 and 4, on the choice of $m$ from the data, and found them correct. The last small changes were not reread. **Theorem 5 is verified in [Lean](../lean/FrequencyRule/Rule.lean).** No human has checked the other proofs.*

The taut string histogram is a penalized least squares fit, and its risk has three times the oracle's constant ([taut-string.md](taut-string.md)). Here is a penalty that gives the oracle's constant. It has two parameters and, in most of the proofs, a bound on the length of the bins. Theorem 3 chooses all three from the same sample, and the rule has the oracle's constant for every density in $H^1[0,1]$. The idea to score a histogram by its distance to its own smooth part is from [intrinsic-histogram.md](intrinsic-histogram.md). New here are the form as a penalized fit, where the least squares term takes the place of the forced cuts, and a short proof.

## 1. The estimator

$f\in H^1[0,1]$ is a density and $F_n$ the empirical distribution function. Histograms have the heights $N_I/(n|I|)$. For a function $h$ let $c_k(h)=\int_0^1h(x)\sqrt2\cos(\pi kx)\,dx$, $k\ge1$. The least squares criterion is
$$
\gamma_n(h)=\int h^2-2\int h\,dF_n .
$$
**The penalty is the energy of the histogram at high frequencies:**
$$
\widehat H=\arg\min_h\Big\{\gamma_n(h)+\Lambda\sum_{k>m}c_k(h)^2\Big\},\tag{1}
$$
where $h$ runs over **all** histograms and $\Lambda>1$. (If there is no minimizer, take any histogram within a deterministic $o(n^{-2/3})$ of the infimum. The infimum is finite, since the criterion is at least $(\Lambda-1)\|h\|^2-\Lambda(1+2m)$.)

Let $P_mh=1+\sum_{k\le m}c_k(h)\sqrt2\cos(\pi kx)$ be the smooth part. The penalty is $\Lambda\|h-P_mh\|^2$. On a stretch where $h$ is monotone the total variation is the total rise, whatever the steps are. So it cannot tell a badly placed staircase from a good one. The new penalty can: it measures the distance from the staircase to the slope that it follows.

For histograms $\int h\,dF_n=\int h^2$, so $\gamma_n(h)=-\int h^2$, and (1) says: *much energy at low frequencies, little at high ones.*

> **Theorem 1.** Let $f\in H^1[0,1]$ be a density and $m=\lfloor n^{1/3}/\beta\rfloor$. Then
> $$
> \lim_{\Lambda\to\infty}\ \limsup_{\beta\to\infty}\ \limsup_{n\to\infty}\ n^{2/3}\,\mathbb E\|\widehat H-f\|^2=C\int(f|f'|)^{2/3},
> $$
> where $C\approx0.22$ is the oracle's constant.

So there are $\beta_n\to\infty$ and $\Lambda_n\to\infty$, that depend on $f$, for which $\widehat H$ has exactly the oracle's limit. (The lower bound holds for every histogram.)

> **Theorem 2.** Let $\widehat H$ minimize (1) over the histograms with bins of length at most $w=\beta^{1/4}n^{-1/3}$, with $\beta\ge1$ and $\Lambda\ge4$. Then
> $$
> \limsup_{n\to\infty}\,n^{2/3}\,\mathbb E\|\widehat H-f\|^2\le C\int(f|f'|)^{2/3}+e_f(\beta,\Lambda),\qquad e_f(\beta,\Lambda)\to0\ \text{ as }\beta,\Lambda\to\infty .
> $$

**Explicit parameters.** In Theorem 2 one may take $\beta_n=\Lambda_n=\log n$ for every $f$ with $\sum k^{2s}c_k(f)^2<\infty$ for some $s>1$. The proof needs $\beta_n\to\infty$, $\beta_n=o(n^{1/3})$, $\Lambda_n\to\infty$ with $\beta_n^{1/8}/\Lambda_n\to0$, and $n^{1/3}\|f-P_mf\|\to0$.

**Both parameters from the data.** Let $u_k=\frac1{n(n-1)}\sum_{i\ne j}2\cos(\pi kX_i)\cos(\pi kX_j)$, the unbiased estimate of $c_k(f)^2$, and
$$
\hat m=\arg\min_{1\le m\le n^{1/3}}\Big\{\frac mn-\sum_{k\le m}u_k\Big\},\qquad\hat\beta=\frac{n^{1/3}}{\hat m}\ge1 .\tag{4}
$$

> **Theorem 3.** Let $\widehat H$ minimize (1) with $m=\hat m$ and $\Lambda=4\hat\beta$ over the histograms with bins of length at most $\hat\beta^{1/4}n^{-1/3}$. Then for **every** density $f\in H^1[0,1]$
> $$
> n^{2/3}\,\mathbb E\|\widehat H-f\|^2\to C\int(f|f'|)^{2/3},
> $$
> the limit of the oracle. The rule uses the sample only.

The numbers $4$ and $\frac14$ and the weight of $m/n$ in (4) are fixed in advance. They are not tuned, and the same proof works for others. $\Lambda$ plays no role in Theorem 3: under the bound on the bins the penalty alone, that is $\Lambda=\infty$, has the same limit. So the shortest version of the rule is: *among the histograms with bins of length at most $\hat\beta^{1/4}n^{-1/3}$ take the one that is closest to its own first $\hat m$ frequencies.*

> **Theorem 4.** Let $\widehat H$ minimize (1) with $m=\hat m$ and a fixed $\Lambda$ over **all** histograms. Then for every density $f\in H^1[0,1]$ the limit superior of $n^{2/3}\,\mathbb E\|\widehat H-f\|^2$ tends to $C\int(f|f'|)^{2/3}$ as $\Lambda\to\infty$.

**The version verified in Lean.** It has a simpler choice of $m$. Let $\hat m$ be the power of two up to $n^{1/3}$ for which the cosine series $P_mdF_n$ has the smallest least squares cross-validation score, and $\hat\beta=n^{1/3}/\hat m$.

> **Theorem 5 (Lean, `penalized_sharp`).** Let $\tau_n>0$ with $n^{2/3}\tau_n\to0$. There is one rule computed from the sample that minimizes (1), up to $\tau_n$, with this $\hat m$ and $\Lambda=4\hat\beta$ over the histograms with bins of length at most $\hat\beta^{1/4}n^{-1/3}$. For every density $f\in H^1[0,1]$ its risk satisfies
> $$
> n^{2/3}\,\mathbb E\|\widehat H-f\|^2\to C\int(f|f'|)^{2/3}.
> $$

The upper bound holds for all approximate minimizers at once, for every $\Lambda\ge4\hat\beta$ (`freq_fits`), and for the penalty alone (`low_fits`).

*Why the choice is easier.* Let $M(m)$ be the risk of $P_mdF_n$. It is at least $\|f-P_mf\|^2+(m-C\sqrt m)/n$. The cross-validation bound for a fixed number of candidates $J$ is
$$
\mathbb E\|P_{\hat m}dF_n-f\|^2+\mathbb EM(\hat m)\le4\min_mM(m)+\frac{CJ}n .
$$
With powers of two $J=O(\log n)$, and $\min_mM(m)=o(n^{-2/3})$ since $m\|f-P_mf\|\to0$. So $\mathbb E\|P_{\hat m}dF_n-f\|^2=o(n^{-2/3})$ and $\mathbb E\hat m=o(n^{1/3})$. Only second moments are used. The rest is as in the proof of Theorem 3. The plan is in [Plan.md](../lean/FrequencyRule/Plan.md).

## 2. Proof of Theorem 2

$\Gamma=F_n-F$, $\|\cdot\|$ is the norm of $L^2[0,1]$, and $C$ in this section is any constant that depends on $f$ only. For $x\in[0,1]$ let $D_w(x)$ be the supremum of $|\Gamma(J)|$ over intervals $J\subset[x-w,x+w]\cap[0,1]$. For $w\ge1/n$, $\mathbb ED_w(x)^2\le Cw/n$. Let $h$ be a histogram with bins of length at most $w$, and $r=h-f$. $\bar f$ is the mean of $f$ on each bin.

**Step 1. The low frequencies of $h$ are those of the data.** Let $G=F_n-\int_0^{\cdot}h$. It is zero at the edges of the bins, since $h$ has the right mass on each bin. On a bin $I$, $G$ is $\Gamma$ minus its linear interpolation plus the same for $F$. The first part is at most $2D_w(x)$, the second at most $\int_I|f-\bar f|\le|I|^{3/2}(\int_If'^2)^{1/2}$. So
$$
\|G\|^2\le8\int D_w^2+2w^4\|f'\|^2\qquad\text{for all such $h$ at once.}
$$
Integration by parts gives $c_k(h)-\int\sqrt2\cos(\pi kx)\,dF_n=-\pi k\int G\sqrt2\sin(\pi kx)\,dx$, and the sines are orthonormal. So with $P_mdF_n$ for the projection of the sample
$$
\|P_mh-P_mdF_n\|\le\pi m\|G\|.
$$
Also $\mathbb E\|P_mdF_n-P_mf\|^2\le2m\,/n$, and $\|f-P_mf\|^2\le(\pi m)^{-2}\sum_{k>m}(\pi k)^2c_k(f)^2=o(m^{-2})$, since $\sum(\pi k)^2c_k(f)^2=\|f'\|^2$. Let $\rho=\sup_h\|P_mh-f\|$. Then
$$
\limsup_n\,n^{2/3}\,\mathbb E\rho^2\le C\Big(\frac{\beta^{1/4}+\beta}{\beta^2}+\frac1\beta\Big)\le\frac C\beta,
\qquad \big|\,\|h-P_mh\|-\|r\|\,\big|\le\rho .\tag{2}
$$
So the penalty is $\Lambda$ times the true loss, up to a small error.

**Step 2. The least squares term is harmless.** As $\gamma_n(h)=-\|h\|^2$ and $\|h\|^2=\int h\,dF_n$,
$$
\gamma_n(h)+\|f\|^2+2\int f\,d\Gamma=\|r\|^2-2\int r\,d\Gamma .
$$
On a bin $h-\bar f=\Gamma(I)/|I|$, so $\int(h-\bar f)\,d\Gamma=\sum_I\Gamma(I)^2/|I|=\|h-\bar f\|^2\in[0,\|r\|^2]$. By parts on each bin $|\int_I(\bar f-f)\,d\Gamma|\le2\int_I|f'|D_w$. Let $q=2\int|f'|D_w$, so $\mathbb Eq\le C(w/n)^{1/2}=C\beta^{1/8}n^{-2/3}$. Then
$$
-\|r\|^2-2q\le\gamma_n(h)+\|f\|^2+2\int f\,d\Gamma\le\|r\|^2+2q .\tag{3}
$$

**Step 3. Comparison.** Let $h_*$ have the least loss among the histograms with bins of length at most $w$ (up to $o(n^{-2/3})$), $r_*=h_*-f$, $\hat r=\widehat H-f$ and $\delta=1/\Lambda\le\frac14$. The criterion (1) at $\widehat H$ is at most that at $h_*$. By (2) and (3)
$$
(\|\hat r\|-\rho)_+^2-\delta\|\hat r\|^2-2\delta q\le(\|r_*\|+\rho)^2+\delta\|r_*\|^2+2\delta q .
$$
With $2ab\le ta^2+b^2/t$ for $0<t\le\frac14$
$$
(1-t-\delta)\|\hat r\|^2\le(1+t+\delta)\|r_*\|^2+\frac3t\rho^2+4\delta q .
$$
Take $t=\frac14\beta^{-1/2}$ and expectations. The last two terms give at most $C\beta^{-1/2}+C\delta\beta^{1/8}$ in the limit.

*Without the factor $\beta^{1/8}$.* Let $\varepsilon=n^{-1/3}$. For bins with $|I|\le\varepsilon$ use $D_\varepsilon$ in place of $D_w$. For bins with $\ell/2<|I|\le\ell$, $\ell=2^j\varepsilon$, use $2|f'|D_\ell\le\tau\ell^2f'^2+D_\ell^2/(\tau\ell^2)$. The last terms have mean at most $\sum_jC/(\tau n\ell)\le C\varepsilon^2/\tau$. With $a_I$ the mean of $f'$ on $I$, $\ell^2\int_If'^2\le C\int_I(f-\bar f)^2+C\ell^2\int_I|f'-a_I|^2$, and the sum of the last terms is $o(\varepsilon^2)$ for fixed $\beta$. So for small $\tau$
$$
\sum_I2\Big|\int_I(\bar f-f)\,d\Gamma\Big|\le\|f-\bar f\|^2+Q,\qquad\limsup_nn^{2/3}\,\mathbb EQ\le C,\tag{3'}
$$
with $C$ not depending on $\beta$. Step 3 with $Q$ in place of $2q$ (and one more multiple of $\delta\|r\|^2$ on both sides) gives the error $C(\beta^{-1/2}+\Lambda^{-1})$.

**Step 4. The bound on the length costs nothing.** The upper bound for the oracle is proved with partitions that contain all ends of $\lceil n^{1/3}/T\rceil$ equal blocks. With $T=\beta^{1/4}$ all their bins have length at most $w$. For $f\in H^1[0,1]$ their risk satisfies $\limsup n^{2/3}\mathbb E(\cdot)\le\int_0^1A_{|f'|,f}(T)/T\,dx$, where $A_{a,b}(T)$ is the cost of the pinned local problem of length $T$. This tends to $C\int(f|f'|)^{2/3}$ as $T\to\infty$ (oracle constant). See the appendix of [the paper](../note/histograms.tex) and "The oracle on $[0,1]$" in [one-rule.md](one-rule.md). [sharp-honest-oracle.md](sharp-honest-oracle.md) has the argument for $f\in C^1$. $\square$

## 3. Proof of Theorem 1

The idea: bound the penalty from below by the loss on short bins, show that long bins can only lie where $f'$ is nearly zero, and compare the minimizer with itself after its long bins are cut.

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
* $C\lambda^{-2}\|G\|_S^2/\theta$, with mean at most $C\varepsilon^2(\omega+\omega^4)/(\kappa\beta)^2/\theta$ by step 1,
* $C\sum_tG(t)^2/(\theta\lambda)$, with mean at most $C\varepsilon^2(\omega/(\kappa\beta)^2+\omega^3/(\kappa\beta))/\theta$,
* for $\int_Sa\,d\Gamma$: $S\cap J$ consists of at most $CK$ runs $R$, $K=\lambda/(\omega\varepsilon)$, that are separated by long bins. On each $|\int_Ra\,d\Gamma|\le3\sup_J|a|\,D(R)$, where $D(R)$ is the largest $|\Gamma|$ of an interval in $R$. So the remainder is $\frac C{\theta\lambda}\sum_JK\sum_{R\subset J}D(R)^2$. Enlarge the runs to unions of cells of a grid of width $\omega\varepsilon$. Their total length in $J$ is at most $C\lambda$, so $\sum_RD(R)^2\le C\lambda\max_QD(Q)^2/|Q|$ over the at most $CK^2$ grid intervals $Q$ in $J$. With moments of order 32 the mean of the maximum is at most $CK^{1/8}/n$. In total $C\varepsilon^2K^{1/8}/(\theta\omega)\le C\varepsilon^2\beta^{-1/8}/\theta$.

All three are small. This proves (a).

**(b) $\gamma^\circ$ on long bins: $\gamma^\circ_L\ge\frac34B_L-\text{small}$, and $\|r\|_L^2\le B_L+\text{small}$.** For $\ell<|I|\le2\ell$ we have $\Gamma(I)^2/|I|\le\ell^{-2}\int_ID_{2\ell}^2$. The sum over dyadic $\ell\ge\omega\varepsilon/2$ has mean at most $C\varepsilon^2/\omega$. For $\int_I(f-\bar f)\,d\Gamma$ take the largest interval $I'\subset I$ with ends in a grid of width $\mu=\varepsilon^2/\ell\ge1/n$.
* For fixed $I'$ the variance is at most $\sup f\,B_{I'}/n$, and $B_{I'}\le B_I$. By Bernstein $|\int_{I'}(f-\bar f)\,d\Gamma|\le\frac18B_I+Cy/n$ except with probability $2e^{-y}$. There are at most $C(\ell/\varepsilon)^4$ choices of $I'$ in a window of length $4\ell$, and $C/\ell$ windows. This gives $\frac C{n\ell}\log(2+\ell/\varepsilon)$, in total $C\varepsilon^2\log\omega/\omega$. *No $\log n$ appears.*
* The two end pieces cost at most $C(\ell\int_If'^2)^{1/2}D_\mu$ near the ends of $I$. By Cauchy and Schwarz over the bins of this scale, and moments for the choice of the ends, this is at most $C\varepsilon^2(\varepsilon/\ell)^{1/4}$ in mean, in total $C\varepsilon^2\omega^{-1/4}$. The change of $\bar f$ costs less.

**(c) First bounds.** On short bins (3') gives $-2\|r\|_S^2-Q\le\gamma_S^\circ\le2\|r\|_S^2+Q$ with $\limsup\varepsilon^{-2}\mathbb EQ\le C$. Let $h_*$ be the best histogram without long bins. By (2), $K(h_*)\le(1+\theta)\|r_*\|^2+\text{small}+2\delta\|r_*\|^2+\delta Q$. With (a), (b) and $K(\widehat H)\le K(h_*)$
$$
(1-3\delta)\|\hat r\|_S^2+\tfrac\delta2\|\hat r\|_L^2\le(1+3\delta)\|r_*\|^2+2\delta Q+\text{small}.\tag{5}
$$
So $\mathbb E\|\hat r\|_S^2\le C\varepsilon^2$ and $\mathbb E\|\hat r\|_L^2\le C\varepsilon^2/\delta$ in the limit. The factor $1/\delta$ has to be removed.

**(d) Long bins lie where $f$ is nearly flat.** Cut the long bins of $\widehat H$ into pieces $P$ of length between $\frac12\omega\varepsilon$ and $\omega\varepsilon$. The best constants do not get worse, so $\sum_PB_P\le B_L$. As for (3'), $(\omega\varepsilon)^2\int_Lf'^2\le CB_L+o(\varepsilon^2)$. Hence $\mathbb E\int_Lf'^2\le C/(\delta\omega^2)+o(1)$.

**(e) Comparison with $\widehat H$ itself.** Let $\tilde H$ be $\widehat H$ with each long bin cut into pieces of length between $t\varepsilon$ and $2t\varepsilon$, $t=\sqrt\omega/2$. Its loss on $L$ is at most $C(t\varepsilon)^2\int_Lf'^2+C(t\varepsilon)^{-2}\int D_{2t\varepsilon}^2$, with mean at most $C\varepsilon^2(\frac1{\delta\omega}+\omega^{-1/2})$. This is small. Since $2|f'|D_{2t\varepsilon}\le(t\varepsilon)^2f'^2+(t\varepsilon)^{-2}D_{2t\varepsilon}^2$, $\gamma^\circ_L(\tilde H)$ is small too. On $S$ the two histograms are equal, so $\gamma_S^\circ$ cancels in $K(\widehat H)\le K(\tilde H)$. $\tilde H$ has no long bins, so (2) applies to it, and $\operatorname{pen}(\tilde H)\le(1+\theta)\|\hat r\|_S^2+\text{small}$. With (a) and (b)
$$
\big(\tfrac34\delta-C\theta\big)\|\hat r\|_L^2\le C\theta\|\hat r\|_S^2+\text{small},\qquad\text{so}\quad\limsup_{\beta}\limsup_n\varepsilon^{-2}\,\mathbb E\|\hat r\|_L^2\le C\delta .
$$

**(f) End.** (5) without the term on $L$, step 4 for $h_*$, and (e) give the upper bound $(1+C\delta)C_0\int(f|f'|)^{2/3}+C\delta$, where $C_0\approx0.22$ is the oracle's constant. Let $\delta\to0$. The lower bound is the oracle's. $\square$

The least squares term is used only in (b) to (e), to exclude long bins.

## 4. Proof of Theorems 3 and 4

$T=n^{1/3}$, $\varepsilon=n^{-1/3}$, so $T/n=\varepsilon^2$. $\kappa$ is not the $\kappa$ of section 3, and $C$ in a bound is a constant that depends on $f$. $b_m=\|f-P_mf\|$. $\phi_k=\sqrt2\cos(\pi kx)$.

**Lemma (the choice of $m$).** For every $\kappa>0$ there are events $\mathcal G=\mathcal G_{n,\kappa}$ with $\Pr(\mathcal G^c)\le C_\kappa n^{-5/3}$ such that for $n\ge n_0(f,\kappa)$ on $\mathcal G$
$$
\hat m\le\kappa T\qquad\text{and}\qquad b_{\hat m}^2\le2\kappa\varepsilon^2 .
$$

*Proof.* Center $\phi_k$ in both arguments of the U-statistic. With $\sum_{k\le m}c_k(f)^2=\|f\|^2-1-b_m^2$ this gives
$$
\frac mn-\sum_{k\le m}u_k+\|f\|^2-1+2\int f\,d\Gamma=\frac mn+b_m^2+2\int(f-P_mf)\,d\Gamma-U_m,\tag{6}
$$
where $U_m=\frac1{n(n-1)}\sum_{i\ne j}K_m(X_i,X_j)$ with $K_m(x,y)=\sum_{k\le m}(\phi_k(x)-c_k(f))(\phi_k(y)-c_k(f))$. The left side is the criterion in (4) plus a term that does not depend on $m$. Let $A=4/\kappa$ and $\eta=\kappa/16$, and let $\mathcal G$ be the event that for all $1\le m\le T$
$$
\Big|2\int(f-P_mf)\,d\Gamma\Big|\le\tfrac12b_m^2+\eta\varepsilon^2\qquad\text{and}\qquad|U_m|\le\eta\varepsilon^2 .
$$

*The linear term.* $g=f-P_mf$ is bounded by a constant $C$, since $\sum|c_k(f)|<\infty$ for $f\in H^1$. The variance of $g(X_1)$ is at most $\sup f\;b_m^2$. Let $y=\frac14b_m^2+\frac12\eta\varepsilon^2$. By Bernstein's inequality
$$
\Pr\Big(\Big|\int g\,d\Gamma\Big|>y\Big)\le2\exp\Big(-\frac{ny^2}{C(b_m^2+y)}\Big)\le2e^{-c\,ny}\le2e^{-c\,\eta n^{1/3}},
$$
as $b_m^2\le4y$. The sum over $m\le T$ is smaller than every power of $n$.

*The quadratic term.* $K_m$ is degenerate, $|K_m|\le Cm$, $\mathbb EK_m^2\le Cm$ and $\sup_x\mathbb EK_m(x,X_1)^2\le Cm$, because $\iint(\sum_{k\le m}\phi_k(x)\phi_k(y))^2dx\,dy=m$ and $f$ is bounded. The moment inequality for degenerate U-statistics (Giné, Latała and Zinn 2000) gives for $p=12$ and $m\le n^{1/3}$
$$
\mathbb E|U_m|^{12}\le C\Big(\frac{\sqrt m}n\Big)^{12}\le Cn^{-10},
\qquad\Pr(|U_m|>\eta\varepsilon^2)\le C_\eta n^{-10+8}=C_\eta n^{-2}.
$$
(The other terms of the inequality are $n^{1-3p/2}m^{p/2}$, $n^{2-2p}m^{p-1}$ and one that is bounded by the first. All are at most $C(\sqrt m/n)^p$ here.) The sum over $m\le T$ is $C_\eta n^{-5/3}$.

*Comparison.* On $\mathcal G$ compare $\hat m$ with $m_0=\lfloor T/A\rfloor$. By (6)
$$
\frac{\hat m}n+\tfrac12b_{\hat m}^2\le\frac{m_0}n+\tfrac32b_{m_0}^2+4\eta\varepsilon^2\le\Big(\frac1A+4\eta\Big)\varepsilon^2+o(\varepsilon^2),
$$
since $b_{m_0}^2=o(m_0^{-2})$ and $A$ is fixed. Here $\frac1A+4\eta=\frac\kappa2$. $\square$

The rate at which $b_m$ tends to zero enters only through $n_0$. This is why one rule works for all of $H^1$.

**The bad event costs nothing.** *In Theorems 3 and 4, $\|\widehat H\|^2\le CT$ for every sample* (with $C$ depending on $\Lambda>1$ in Theorem 4). As $|c_k(h)|\le\sqrt2$ for a histogram, the criterion at $h$ is at least $(\Lambda-1)\|h\|^2-\Lambda(1+2\hat m)$. In Theorem 4 it is $-1$ at the single bin. In Theorem 3 the regular histogram with $\lceil T\rceil$ bins is allowed, as $\hat\beta\ge1$. Its norm squared is at most $\lceil T\rceil$ and its criterion at most $\Lambda\lceil T\rceil$. Divide by $\Lambda-1$. So
$$
n^{2/3}\,\mathbb E\big[\|\widehat H-f\|^2\mathbf 1_{\mathcal G^c}\big]\le Cn^{2/3}\,n^{1/3}\,n^{-5/3}\to0 .
$$

**Proof of Theorem 3.** Let $\beta_0=2^J$ and $\kappa=1/\beta_0$. On $\mathcal G$, $\hat\beta\ge\beta_0$. We redo section 2 with bounds that hold for all $\hat\beta\ge\beta_0$ at once. If $2^j\le\hat\beta<2^{j+1}$, then $\hat m\le2^{-j}T$, and the bins have length at most $w_j=2^{(j+1)/4}\varepsilon$ (and at most $1$). By step 1 the supremum of $\|P_{\hat m}h-f\|$ over the allowed $h$ is on $\mathcal G$ at most
$$
\rho_0=\sup_{j\ge J}\,\pi2^{-j}T\sup_{h}\|G\|+\|P_{\lfloor T/\beta_0\rfloor}d\Gamma\|+(2\kappa)^{1/2}\varepsilon ,
$$
where the inner supremum is over the histograms with bins of length at most $w_j$, and $P_md\Gamma=P_mdF_n-P_mf$ has a norm that increases with $m$. Replace the supremum over $j$ of the squares by the sum:
$$
\mathbb E\rho_0^2\le C\varepsilon^2\sum_{j\ge J}4^{-j}\big(2^{(j+1)/4}+2^{j+1}\big)+\frac{C\varepsilon^2}{\beta_0}\le\frac{C\varepsilon^2}{\beta_0}.
$$
With $\delta=1/\Lambda=1/(4\hat\beta)$ and $q_j=2\int|f'|D_{w_j}$ the error of step 2 is at most
$$
\sup_{j\ge J}2^{-j}q_j=:q_0,\qquad\mathbb Eq_0\le C\varepsilon^2\sum_{j\ge J}2^{-j}2^{(j+1)/8}\le C\varepsilon^2\beta_0^{-7/8}.
$$
Fix $T_0\ge1$ and let $\beta_0\ge T_0^4$. Let $h_*$ be the best histogram whose partition contains all ends of $\lceil T/T_0\rceil$ equal blocks. On $\mathcal G$ it is allowed. Step 3 with a fixed $t\le\frac14$ gives on $\mathcal G$
$$
\Big(1-t-\frac1{4\beta_0}\Big)\|\hat r\|^2\le\Big(1+t+\frac1{4\beta_0}\Big)\|h_*-f\|^2+\frac3t\rho_0^2+4q_0 .
$$
No independence of $\hat m$ and the rest is used. Take expectations and $n\to\infty$. By step 4 $\limsup n^{2/3}\mathbb E\|h_*-f\|^2\le\int_0^1A_{|f'|,f}(T_0)/T_0\,dx$. Then let $\beta_0\to\infty$, $t\to0$ and $T_0\to\infty$ in this order. With the bad event this is the upper bound. The lower bound is the oracle's. $\square$

**Proof of Theorem 4.** Fix $\beta_0$ and work on $\mathcal G$ with $\kappa=1/\beta_0$. The proof in section 3 holds with $\beta_0$ in place of $\beta$ for all $m\le T/\beta_0$ at once. It uses $m$ in four places only:

* *The bias.* $\|f-P_{\hat m}f\|^2\le2\varepsilon^2/\beta_0$ on $\mathcal G$, so it is small.
* *Step (a).* $v=P_mH-P_mf$ is a cosine polynomial of degree at most $T/\beta_0$, so $\|v''\|\le(\pi T/\beta_0)^2\|v\|$. Take $\lceil T/(\beta_0\sqrt\theta)\rceil$ blocks, whatever $m$ is. The three remainders depend on the blocks and not on $m$.
* *The bound (2)*, used for $h_*$ and $\tilde H$. With $m\le T/\beta_0$, $\pi m\|G\|\le\pi(T/\beta_0)\|G\|$ and $\|P_md\Gamma\|\le\|P_{\lfloor T/\beta_0\rfloor}d\Gamma\|$.
* *The comparisons* $K(\widehat H)\le K(h_*)$ and $K(\widehat H)\le K(\tilde H)$ are made for the same $\hat m$ on both sides.

So on $\mathcal G$ all bounds hold, with "small" for $\beta_0\to\infty$. The bad event costs nothing. Let $n\to\infty$, then $\beta_0\to\infty$, then $\Lambda\to\infty$. $\square$

## 5. What is proved and what is not

* *The factor.* For fixed large $\Lambda$ the risk in Theorem 2 is at most the oracle's limit plus $C_f(\Lambda^{-1}+\beta^{-1/2})$ and the error of step 4.
* *What the least squares term does.* One single bin has penalty zero. The least squares term removes this solution, since $\gamma_n=-\int h^2$ is larger there by about $\int(f-1)^2$. For this $\Lambda$ has to be small compared with $n^{2/3}$. In Theorem 2 the bound on the bins does this work, and there the penalty alone is enough.
* *The choice of $m$.* A sequence $m_n$ fixed in advance does not seem to work for all of $H^1$, since $m\|f-P_mf\|$ can go to zero as slowly as one likes, and then $n^{1/3}\|f-P_{m_n}f\|$ need not go to zero. The referee outlines a proof of this. The rule (4) finds the speed.
* *Exact constant without a bound on the bins.* Theorem 4 has a fixed $\Lambda$ and then $\Lambda\to\infty$. A rule that lets $\Lambda$ grow with the sample, without a bound on the bins, is not covered.
* *Is it a pilot in disguise?* To first order yes: step 1 says that $P_mh$ is almost $P_mdF_n$ for all histograms with short bins. It seems that something of this kind is needed: to know $f$ within $o(n^{-1/3})$ one has to average over lengths that are large compared with $n^{-1/3}$. That every sharp rule contains such an estimate is not proved. The taut string, on a stretch where $f$ is strictly monotone, uses only observations at distances of order $n^{-1/3}$.

## 6. Computation

(1) is the minimum over $h$ and $g\in\operatorname{span}\{\cos\pi kx:k\le m\}$ of
$$
\gamma_n(h)+\Lambda\|h-g\|^2 .
$$
For fixed $g$ the best $h$ is a shortest path, and for fixed $h$ the best $g$ is $P_mh$. Alternate:

```
g = first m cosine terms of the sample
repeat
    h = best histogram for  -int h^2 + Lambda * int (h - g)^2      # shortest path over the bin edges
    g = first m cosine terms of h
until h does not change
```

The criterion goes down in every step, but this need not find the global minimum. From $g=1$ it stays at a single bin. From the start above it took between four and five steps on average, and the result had a smaller criterion than the oracle's histogram in all but 3 of 1556 runs.

## 7. Simulation

**The table is for the algorithm in section 6 started at the cosine series of the sample, not for the exact minimizer of (1).** Ratio of the mean loss to that of the oracle on the same grid. There is no bound on the bins, and $m\le60$, which was never reached. *Cosine:* $f=1+0.8\cos2\pi x$. *Kinks:* a piecewise linear density with three kinks. The pilot column is the histogram closest to $P_mdF_n$. Code: [study.R](../sim/penalized/study.R).

| Density | $n$ | Samples | $\Lambda=1.5$ | $\Lambda=3$ | $\Lambda=10$ | $\Lambda=100$ | Pilot |
|---|---|---|---|---|---|---|---|
| cosine | $10^3$ | 150 | 3.71 | 2.60 | 1.77 | 1.60 | 1.61 |
| cosine | $10^4$ | 40 | 3.51 | 2.39 | 1.55 | 1.35 | 1.37 |
| cosine | $10^5$ | 6 |  | 1.80 | 1.10 | 1.00 | 1.00 |
| kinks | $10^3$ | 150 | 4.83 | 3.51 | 2.70 | 2.46 | 2.45 |
| kinks | $10^4$ | 40 | 3.17 | 2.47 | 1.97 | 1.95 | 1.91 |
| kinks | $10^5$ | 6 |  | 2.11 | 1.69 | 1.77 | 1.70 |

There are only 6 samples for $n=10^5$. For the cosine density the standard errors of the ratios are up to $0.36$ for $n=10^3$ and $0.31$ for $n=10^4$.

*$\Lambda=100$ is too large for $n=10^3$.* There the single bin has a smaller criterion than the result of the algorithm in 12 of 150 samples (cosine) and 68 of 150 (kinks). The referee searched from 60 other starts on 12 samples. The best criterion found had mean loss $0.084$ (cosine) and $0.055$ (kinks), against $0.006$ and $0.015$ for the algorithm. So there the good start helps, and the exact minimizer is much worse than the table. For $\Lambda=3$ and $10$, and for $n=10^4$, the difference in mean loss was small.

With the kinks $P_mdF_n$ itself has a loss of order $n^{-3/4}$, only a factor $n^{-1/12}$ below the oracle's. So the ratio goes to $1$ very slowly. This is the price of not knowing $f$, and the pilot rule pays the same.

**The rule of Theorem 3** (not the one of Theorem 5), computed with the algorithm of section 6 (so again not necessarily the exact minimizer). The referee searched from other starts, and the mean loss changed by less than 5 percent. The grids have $2000$, $8000$, $20000$ and $40000$ cells. The bins of the oracle here are at most $12n^{-1/3}$ long, which changed nothing in 96 samples. For the kinks and $n=10^3$, $\hat m$ reaches its bound $10$ in 14 of 200 samples. Code: [rule.R](../sim/penalized/rule.R).

| Density | $n$ | Samples | Loss / oracle's loss | Standard error | Mean $\hat m$ | Mean $\Lambda$ |
|---|---|---|---|---|---|---|
| cosine | $10^3$ | 200 | 1.37 | 0.06 | 2.7 | 17 |
| cosine | $10^4$ | 100 | 1.16 | 0.05 | 3.0 | 38 |
| cosine | $10^5$ | 24 | 1.06 | 0.03 | 3.8 | 71 |
| cosine | $10^6$ | 6 | 1.00 | 0.00 | 2.3 | 178 |
| kinks | $10^3$ | 200 | 2.74 | 0.07 | 7.4 | 6 |
| kinks | $10^4$ | 100 | 2.08 | 0.05 | 13.0 | 7 |
| kinks | $10^5$ | 24 | 1.76 | 0.06 | 26.1 | 8 |
| kinks | $10^6$ | 6 | 1.44 | 0.04 | 43.3 | 10 |
