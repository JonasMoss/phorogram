# A penalized histogram with the oracle's constant

*Proof by AI agents. **Theorems 1, 4 and 5 are verified in [Lean](../lean/FrequencyRule.lean)**, for minimizers up to a tolerance $o(n^{-2/3})$. For the rule of Theorem 5, $n^{2/3}\mathbb E[L-L_*]\to0$ follows (`excess_of_sharp`). Another agent [refereed](../reviews/penalized-sharp-referee.md) Theorems 2 and 3 and an older, longer proof of Theorem 1. No human has checked Theorems 2 and 3.*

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

> **Theorem 4 (Lean, `free_cv_sharp`).** Let $\hat m$ be chosen by cross-validation as in Theorem 5 below, and let $\widehat H$ minimize (1) with $m=\hat m$ and a fixed $\Lambda\ge8$ over **all** histograms. For every density $f\in H^1[0,1]$ there is $K_f$ such that
> $$
> C\int(f|f'|)^{2/3}\le\liminf_n n^{2/3}\,\mathbb E\|\widehat H-f\|^2\le\limsup_n n^{2/3}\,\mathbb E\|\widehat H-f\|^2\le\Big(1+\frac8\Lambda\Big)C\int(f|f'|)^{2/3}+\frac{K_f}\Lambda .
> $$

**A simpler choice of $m$.** Let $\hat m$ be the power of two up to $n^{1/3}$ for which the cosine series $P_mdF_n$ has the smallest least squares cross-validation score, and $\hat\beta=n^{1/3}/\hat m$.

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

## 3. Proof of Theorems 1 and 4

This is the proof in Lean ([Long.lean](../lean/FrequencyRule/Long.lean), [Free.lean](../lean/FrequencyRule/Free.lean)). Let $\varepsilon=n^{-1/3}$, $v=2^i\varepsilon$ and $w=2^J\varepsilon$ with $w^2\ge7000\Lambda^2v^2$. Let $H=\widehat H$. Cut each bin of $H$ longer than $w$ into equal pieces of length between $v/2$ and $v$. Let $H'$ be the histogram on the new partition, $d=H'-H$, $L$ the union of the bins that were cut, $A=\|H'-f\|_L^2$ and $\rho=\|P_mH'-f\|$. $\operatorname{pen}(h)=\|h-P_mh\|^2$, and $\operatorname{crit}$ is the criterion (1).

**(a) $H$ against $H'$.** $d$ has integral zero on every bin of $H$, so $\|H'\|^2=\|H\|^2+\|d\|^2$. Also $\operatorname{pen}(H')\le\operatorname{pen}(H)+2\langle H'-P_mH',d\rangle$, and $d=0$ outside $L$. On $L$ the norm of $H'-P_mH'$ is at most $\sqrt A+\rho$. As $\gamma_n(h)=-\|h\|^2$ for histograms,
$$
\operatorname{crit}(H')\le\operatorname{crit}(H)-\|d\|^2+2\Lambda(\sqrt A+\rho)\|d\|\le\operatorname{crit}(H)-\tfrac12\|d\|^2+4\Lambda^2(A+\rho^2).
$$
$H$ is a minimizer up to $\tau$, so $\|d\|^2\le2\tau+8\Lambda^2(A+\rho^2)$.

**(b) $f$ is nearly flat on $L$.** Cut $L$ into pieces of length between $w/2$ and $w$. On each piece $H$ is constant, and $f'$ is close to a constant for most pieces, since $w\to0$ and $f'\in L^2$. So
$$
w^2\int_Lf'^2\le384(A+\|d\|^2)+o(\varepsilon^2),\qquad A\le v^2\int_Lf'^2+\frac4{v^2}\int D_v^2 .
$$
With (a) and $w^2\ge7000\Lambda^2v^2$, $v^2\int_Lf'^2$ is at most $\frac12A$ plus the errors. Hence
$$
A\le C\Big(\rho^2+\tau+\frac1{v^2}\int D_v^2\Big)+o(\varepsilon^2),\qquad\mathbb E\frac1{v^2}\int D_v^2\le\frac{C\varepsilon^2}{2^i}.
$$

**(c) End.** The bins of $H'$ are at most $w$ long, so step 1 bounds $\rho$: $\varepsilon^{-2}\,\mathbb E\rho^2$ is small if $\beta$ is large, for fixed $J$, and tends to zero for the $\hat m$ of Theorem 4. So for fixed $\Lambda$ first choose $i$ and then $J$ large, then $\beta$ and $n$. Then $\Lambda^2A$, $\Lambda^2\rho^2$ and $\|d\|^2$ are small compared with $\varepsilon^2$. By (a) $H'$ minimizes the criterion up to a small error among the histograms with bins of length at most $w$. Section 2, with (3') for the least squares term, gives the bound for $H'$, and $\|H-H'\|=\|d\|$ is small. The constant in (3') does not depend on $w$ and leads to $K_f/\Lambda$. $\square$

No separate argument for rare events is needed, and only second moments of $\int D^2$ are used. The least squares term is used in (a), to exclude long bins.

## 4. Proof of Theorem 3

$T=n^{1/3}$, $\varepsilon=n^{-1/3}$, so $T/n=\varepsilon^2$. $C$ in a bound is a constant that depends on $f$. $b_m=\|f-P_mf\|$. $\phi_k=\sqrt2\cos(\pi kx)$.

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

**The bad event costs nothing.** *$\|\widehat H\|^2\le CT$ for every sample.* As $|c_k(h)|\le\sqrt2$ for a histogram, the criterion at $h$ is at least $(\Lambda-1)\|h\|^2-\Lambda(1+2\hat m)$. The regular histogram with $\lceil T\rceil$ bins is allowed, as $\hat\beta\ge1$. Its norm squared is at most $\lceil T\rceil$ and its criterion at most $\Lambda\lceil T\rceil$. Divide by $\Lambda-1$. So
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

## 8. Blockwise trends in place of the cosines

*Simulation only. No theorem covers this rule.* Replace $P_m$ in (1) by the projection $\Pi_k$ on functions that are affine on each of $k$ equal blocks, as in the [rule with a bin budget](../INTRINSIC-LEAN.md#pilot-free-budget-theorem), and let the block edges be bin edges. The number $k$ minimizes the unbiased estimate of the risk of $\Pi_kdF_n$, and $\Lambda=4n^{1/3}/(2k)$. There is no bound on the bins.

**The minimizer on a grid can be computed exactly.** The blocks separate. In one block the criterion is $A-Z^2$, where $A$ and $Z$ are sums over the bins ($Z$ is the scaled slope of the histogram). For fixed $s$, $A-2sZ$ is minimized by a shortest path, and the minimum of $A-Z^2$ is among the minimizers for real $s$. Bounds on the convex hull leave about 12 shortest paths per block. The program agreed with the enumeration of all partitions in 302 small problems. Code: [blocks.c](../sim/penalized/blocks.c), [blocks.R](../sim/penalized/blocks.R), [blocks.csv](../sim/penalized/blocks.csv).

Mean loss divided by the mean loss of the oracle, on the same samples. *Cosines* is the rule of Theorem 3. *KDE* is the histogram closest to a reflected Gaussian kernel estimate with the Sheather and Jones bandwidth, which is computed without regard to the edges of $[0,1]$ and may be too small there. *String* is the taut string with $\varepsilon=n^{-1/2}$. *Regular* is the best regular histogram for the sample, chosen with $f$ known. *Edges* is the best histogram with the block edges among its bin edges, also with $f$ known. The last two columns are the losses of $\Pi_kdF_n$ and $P_{\hat m}dF_n$ themselves.

| Density | $n$ | Samples | Trends | Cosines | KDE | String | Regular | Edges | $\Pi_kdF_n$ | $P_{\hat m}dF_n$ |
|---|---|---|---|---|---|---|---|---|---|---|
| cosine | $10^3$ | 200 | 2.27 | 1.37 | 2.14 | 3.96 | 2.88 | 1.23 | 2.02 | 0.88 |
| cosine | $10^4$ | 100 | 2.34 | 1.16 | 2.12 | 3.47 | 3.15 | 1.38 | 1.85 | 0.49 |
| cosine | $10^5$ | 24 | 1.88 | 1.06 | 2.31 | 3.20 | 3.30 | 1.31 | 1.40 | 0.30 |
| cosine | $10^6$ | 6 | 1.65 | 1.00 | 2.44 | 2.99 | 3.45 | 1.28 | 1.21 | 0.07 |
| wave | $10^3$ | 200 | 2.17 | 1.30 | 1.74 | 4.76 | 3.02 | 1.22 | 1.62 | 0.73 |
| wave | $10^4$ | 100 | 2.42 | 1.09 | 1.67 | 4.20 | 3.40 | 1.31 | 2.04 | 0.38 |
| wave | $10^5$ | 24 | 2.14 | 1.07 | 1.72 | 3.55 | 3.40 | 1.36 | 1.47 | 0.30 |
| wave | $10^6$ | 6 | 1.82 | 1.00 | 1.82 | 3.48 | 3.73 | 1.26 | 1.11 | 0.08 |
| bumps | $10^3$ | 200 | 4.53 | 1.89 | 1.58 | 4.91 | 3.42 | 1.26 | 7.46 | 1.13 |
| bumps | $10^4$ | 100 | 2.50 | 1.31 | 1.28 | 3.94 | 3.40 | 1.31 | 2.85 | 0.59 |
| bumps | $10^5$ | 24 | 2.06 | 1.11 | 1.16 | 3.40 | 3.38 | 1.27 | 1.52 | 0.40 |
| bumps | $10^6$ | 6 | 1.75 | 1.03 | 1.09 | 3.22 | 3.59 | 1.26 | 1.14 | 0.19 |
| expo | $10^3$ | 200 | 2.23 | 2.44 | 2.50 | 3.95 | 2.91 | 1.28 | 1.81 | 2.08 |
| expo | $10^4$ | 100 | 1.84 | 1.94 | 2.44 | 3.44 | 2.93 | 1.30 | 1.39 | 1.60 |
| expo | $10^5$ | 24 | 1.58 | 1.52 | 2.68 | 3.52 | 3.33 | 1.27 | 1.14 | 1.22 |
| expo | $10^6$ | 6 | 1.30 | 1.60 | 3.03 | 3.62 | 3.58 | 1.18 | 0.65 | 1.20 |
| kinks | $10^3$ | 200 | 3.63 | 2.74 | 2.00 | 8.24 | 3.42 | 1.50 | 2.77 | 2.00 |
| kinks | $10^4$ | 100 | 2.43 | 2.08 | 1.59 | 5.36 | 3.29 | 1.36 | 2.08 | 1.67 |
| kinks | $10^5$ | 24 | 2.27 | 1.76 | 1.41 | 4.67 | 3.29 | 1.35 | 1.61 | 1.38 |
| kinks | $10^6$ | 6 | 1.34 | 1.44 | 1.30 | 4.74 | 3.60 | 1.16 | 0.62 | 1.03 |

*Wave*: $1+0.8\cos4\pi x$. *Bumps*: a mixture of two normal densities. *Expo*: proportional to $e^{-3x}$. The first two densities favour the cosines, since they are cosines. The standard errors for the trends and the cosines are at most $0.19$. There are only 6 samples for $n=10^6$.

* The trends are worse than the cosines in 16 of 20 rows. The exceptions are three rows for the exponential density, where the cosines have the wrong slope at the edges, and the kinks with $n=10^6$. For $n=10^4$ and three of the densities, other choices of $k$ and $\Lambda$ made after seeing the loss did not change this much.
* *Why.* The loss above the oracle's follows the loss of the smooth part. $\Pi_kdF_n$ has $2k$ free coefficients and jumps at the block edges. The forced edges cost $16$ to $50$ percent on their own.
* The exact computation is not what is missing. For the cosines the algorithm of section 6 is within a few percent of the best criterion found.

## 9. Other smooth spaces: Legendre polynomials, and cosines with $x$ and $x^2$

*Simulation only. For the penalty (1) no theorem covers the spaces other than the cosines. For the histogram closest to the estimate, [`any_series_sharp`](pooled-pilot-sharp.md#sharp-risk) covers every finite list of orthonormal systems with a bound on their squares, chosen by cross-validation together with linear splines and with orders that are powers of two. `legendre_sharp` is the case of the cosines and the Legendre polynomials.* $P_m$ in (1) is now the projection on the constants and the first $m$ functions of an orthonormal system. *Legendre*: polynomials of degree at most $m$. *Plus*: $x,x^2,\cos\pi x,\cos2\pi x,\dots$, made orthonormal in this order. *CV* chooses the system among the three with the same score that chooses $m$, the unbiased estimate of the risk of $P_mdF_n$, with $1\le m\le n^{1/3}$. The rest is as in Theorem 3, with the algorithm of section 6. Densities, samples and oracle are those of section 8. Code: [bases.R](../sim/penalized/bases.R), [bases.csv](../sim/penalized/bases.csv).

Mean loss divided by the mean loss of the oracle. The last three columns are the losses of $P_mdF_n$ itself.

| Density | $n$ | Samples | Cosines | Legendre | Plus | CV | Cosine series | Legendre series | Plus series |
|---|---|---|---|---|---|---|---|---|---|
| cosine | $10^3$ | 200 | 1.37 | 2.13 | 2.00 | 1.77 | 0.88 | 1.56 | 1.44 |
| cosine | $10^4$ | 100 | 1.16 | 1.48 | 1.29 | 1.20 | 0.49 | 0.93 | 0.74 |
| cosine | $10^5$ | 24 | 1.06 | 1.27 | 1.18 | 1.17 | 0.30 | 0.64 | 0.48 |
| cosine | $10^6$ | 6 | 1.00 | 1.04 | 1.03 | 1.00 | 0.07 | 0.22 | 0.21 |
| wave | $10^3$ | 200 | 1.30 | 2.20 | 1.70 | 1.55 | 0.74 | 1.45 | 1.08 |
| wave | $10^4$ | 100 | 1.09 | 1.43 | 1.16 | 1.12 | 0.38 | 0.75 | 0.50 |
| wave | $10^5$ | 24 | 1.07 | 1.19 | 1.17 | 1.10 | 0.30 | 0.50 | 0.42 |
| wave | $10^6$ | 6 | 1.00 | 1.04 | 1.01 | 1.00 | 0.08 | 0.21 | 0.12 |
| bumps | $10^3$ | 200 | 1.89 | 1.82 | 1.88 | 1.92 | 1.13 | 1.61 | 1.07 |
| bumps | $10^4$ | 100 | 1.31 | 1.46 | 1.37 | 1.34 | 0.59 | 0.64 | 0.60 |
| bumps | $10^5$ | 24 | 1.11 | 1.20 | 1.14 | 1.15 | 0.40 | 0.44 | 0.41 |
| bumps | $10^6$ | 6 | 1.03 | 1.04 | 1.03 | 1.03 | 0.19 | 0.18 | 0.19 |
| expo | $10^3$ | 200 | 2.44 | 1.95 | 1.83 | 2.14 | 2.08 | 1.44 | 1.39 |
| expo | $10^4$ | 100 | 1.94 | 1.28 | 1.28 | 1.40 | 1.60 | 0.73 | 0.73 |
| expo | $10^5$ | 24 | 1.52 | 1.06 | 1.02 | 1.07 | 1.22 | 0.23 | 0.24 |
| expo | $10^6$ | 6 | 1.60 | 1.01 | 1.01 | 1.01 | 1.20 | 0.14 | 0.09 |
| kinks | $10^3$ | 200 | 2.75 | 2.93 | 2.94 | 2.87 | 2.00 | 2.31 | 2.20 |
| kinks | $10^4$ | 100 | 2.08 | 1.88 | 1.94 | 1.99 | 1.67 | 1.44 | 1.50 |
| kinks | $10^5$ | 24 | 1.76 | 1.77 | 1.65 | 1.68 | 1.38 | 1.32 | 1.22 |
| kinks | $10^6$ | 6 | 1.44 | 1.49 | 1.42 | 1.43 | 1.03 | 1.02 | 0.97 |

The standard errors are at most $0.18$.

* *Why it helps.* Every cosine has slope zero at $0$ and $1$. If $f$ is smooth and $f'\ne0$ at an edge, then $c_k$ is of order $k^{-2}$ only. Polynomials have no such condition, and $x,x^2$ can take up any two slopes at the edges.
* *What a proof for Legendre polynomials needs.* $\|f-P_mf\|=o(1/m)$ holds for every $f\in H^1[0,1]$, as for cosines. Step 1 of section 2 uses $\|p'\|\le\pi m\|p\|$. For polynomials of degree $m$ this fails near the edges, where the right order is $m^2$. The substitute is
$$
\int_0^1x(1-x)p'(x)^2\,dx\le m(m+1)\|p\|^2,
$$
so the counts near the edges need a bound with the weight $1/(x(1-x))$. This has not been worked out.
