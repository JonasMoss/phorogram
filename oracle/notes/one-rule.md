# One rule for every $H^1$ density, and the exact tail condition

**Status.** Refereed in [report A](../reviews/one-rule-referee-a.md) (sections 1, 2, 5) and [report B](../reviews/one-rule-referee-b.md) (sections 3, 4). The repairs were reread by the same referees and are correct. The last small wording changes were not.
A = [attainment.md](attainment.md), PT = [pilot-tail-upper.md](pilot-tail-upper.md), GD = [general-densities.md](general-densities.md). $T=n^{1/3}$, $I(f)=\int(f|f'|)^{1/3}$, $C$ is the constant of the oracle risk.

**What is new.** A needs $f\in H^s$, $s>1$, and a chosen bandwidth to get the oracle's risk, count and contents together. PT treats power tails and bandwidths $n^{-1/3}\log^a(en)$. Here one rule without tuning works for the whole class of the oracle theorem, and one integral, $\int\sqrt f$, decides the tails.

## 1. Statements

**The rule.** Let $g_b$ be the Gaussian kernel estimate from the sample, reflected at both ends if the support is $[0,1]$. Choose $\hat b$ by least squares cross-validation over $\mathfrak B_n=\{2^{-k}:n^{-1}\le2^{-k}\le1\}$, $n\ge2$, the largest minimizer if there are several. Let $\hat H$ minimize $\int(H-g_{\hat b})^2$ over **all** histograms with empirical bin masses, on partitions of $[0,1]$ or of $\mathbb R$.
As in A, $\hat H$ stands for every fit within $\tau_n=o(n^{-7/3})$ of the infimum. This includes the limiting fits. $m$ counts occupied bins. $L(H)=\int(H-f)^2$, $L_*=\inf_HL(H)$.

**Theorem 1 (compact).** For **every** nonuniform density $f\in H^1[0,1]$
$$
\frac{L(\hat H)}{L_*}\to1\ \text{ a.s. and }\ \frac{\mathbb E\,L(\hat H)}{\mathbb E\,L_*}\to1,\qquad\frac m{n^{2/3}}\to\kappa\,I(f)\ \text{ a.s.},\qquad\text{contents}\to\text{Borel}(1)\ \text{ a.s. in total variation}.
$$

**Theorem 2 (line).**

* (a) For **every** density $f\in H^1(\mathbb R)$, $L(\hat H)/L_*\to1$ almost surely and $\mathbb E\,L(\hat H)/\mathbb E\,L_*\to1$. No tail condition.
* (b) If $f$ has eventually monotone tails and $\int\sqrt f<\infty$, the count and the contents are also those of the oracle, almost surely, as in Theorem 1.

**Theorem 3 ($\int\sqrt f$ is exact).** Let $f\in H^1(\mathbb R)$ be a density with eventually monotone tails. Fit to $g_b$ with a deterministic bandwidth, all real knots allowed.

* *At the critical scale* $b=(K/n)^{1/3}$, $K\ge1$ fixed:
$$
\int\sqrt f<\infty\ \Rightarrow\ m^+=O(n^{2/3})\ \text{a.s.},\qquad\qquad\int\sqrt f=\infty\ \Rightarrow\ m^-/n^{2/3}\to\infty\ \text{in probability}.
$$
* *Above it.* If $\int\sqrt f<\infty$, then $m^\pm/n^{2/3}\to\kappa I(f)<\infty$ almost surely, with Borel contents, for **every** $b\to0$ with $nb^3\to\infty$. This is uniform over $b\in[b_1,b_2]$ if $b_2\to0$ and $nb_1^3\to\infty$.
  If $\int\sqrt f=\infty$, then for every $\omega_n\to\infty$ some $b$ with $nb^3\to\infty$, $nb^3\le\omega_n$, has $m^-/n^{2/3}\to\infty$ in probability.

The statements for $\int\sqrt f=\infty$ need only $f\in H^1(\mathbb R)$ and $\int|f'|<\infty$, not monotone tails.

**Theorem 4 (heavier tails: cap the fitted region).** Let $f\in H^1(\mathbb R)$ have eventually monotone tails with $\int f^{2/3}|x|^{-1/3}dx<\infty$, for example $\mathbb E\log(1+|X|)<\infty$. For an integer $M$ put knots at $\pm M$, fit freely between them, and use the $O(\sqrt n)$ fixed outer cells of section 5.
If $M\to\infty$, $M\le n^{1/12}$ and $M=O((nb^3)^{1/3})$, count and contents are those of the oracle, for every $b\to0$ with $nb^3\to\infty$. With $b=\hat b$ and $\hat M=\min\{\lceil(n\hat b^3)^{1/6}\rceil,\lfloor n^{1/12}\rfloor\}$ one rule has the oracle's risk, count and contents for all these $f$. The risk needs monotone tails only.

**Remarks.**

1. *Why $\int\sqrt f$.* When it is finite, the tails are monotone, $b\to0$ and $nb\to\infty$, it is the constant in the $L^1$ noise of a kernel estimate, $\mathbb E\|g_b-\mathbb Eg_b\|_1\asymp(nb)^{-1/2}\int\sqrt f$. The noise adds bins of at most the order
$$
\sqrt{n/b}\int\sqrt f=n^{2/3}(nb^3)^{-1/6}\int\sqrt f,
$$
   up to $o(n^{2/3})$. This is $n$ times that $L^1$ noise. Heuristically, one extra bin costs the pilot about one observation's worth of $L^1$ error.
2. *What Theorem 3 does not say.* If $\int\sqrt f=\infty$ a particular bandwidth can still work. For the Cauchy, $\int_{|x|\le B}\sqrt f\asymp\log B$, so by Proposition 6 the noise adds at most order $n^{2/3}(nb^3)^{-1/6}\log n$, up to $o(n^{2/3})$. So $b=n^{-1/3}\log^a(en)$ works for $a>2$, and by A, Theorem 5, not for $a\le2$. These are the claims of PT. Cross-validation takes $\hat b$ of order $n^{-1/5}$ there, so the unrestricted rule works for the Cauchy as well.
3. *A positive moment is more than the oracle needs.* For monotone tails (T) is equivalent to $\int f^{2/3}|x|^{-1/3}<\infty$ ([tail-criterion.md](tail-criterion.md)). By Hölder $\mathbb E\log^q(1+|X|)<\infty$ for one $q>\frac12$ is enough.

## 2. The bandwidth

Let $k_b$ be the Gaussian kernel, or the reflected one on $[0,1]$. Both satisfy $\int k_b(y,x)k_b(y,x')dy=k_{\sqrt2b}(x,x')$ and $\sup k_b\le c/b$ for $b\le1$. Write $a_b=\mathbb Eg_b$, $B_b=\|a_b-f\|_2$, $F=\sup f$, $M_b=B_b^2+\frac1{nb}$ and
$$
\mathrm{CV}(b)=\int g_b^2-\frac2{n(n-1)}\sum_{i\ne j}k_b(X_i,X_j).
$$

**Proposition 5.** Let $f\in H^1$ on $\mathbb R$ or $[0,1]$, not uniform.

* (a) $\mathbb E\|g_{\hat b}-f\|_2^2\le C\min_{b\in\mathfrak B_n}M_b+C_F\frac{\log(en)}n=o(n^{-2/3})$.
* (b) There are deterministic $b_1\le b_2$ with $b_2\to0$, $nb_1^3\to\infty$ and $\Pr(\hat b\notin[b_1,b_2])=O(n^{-D})$ for every $D$.
* (c) For all deterministic $b_1\le b_2$ with $b_2\to0$ and $nb_1^3\to\infty$, $\sup_{b\in[b_1,b_2]}\|g_b-f\|_2\to0$ almost surely.

*Proof.* *Error of the criterion.* Let $W_b$ be the degenerate part of the $U$-statistic with kernel $k_b$. By Hoeffding's decomposition and $\int g_bf=P_na_b$,
$$
\mathrm{CV}(b)+\|f\|^2=\|g_b-f\|^2-2(P_n-P)f-2R_b,\qquad R_b=(P_n-P)(a_b-f)+W_b .
$$
The term $(P_n-P)f$ does not depend on $b$. So for every $b\in\mathfrak B_n$
$$
\|g_{\hat b}-f\|^2\le\|g_b-f\|^2+2|R_{\hat b}|+2|R_b|. \tag{2.1}
$$
$\mathbb E(P_n-P)(a_b-f)$ vanishes and its variance is at most $FB_b^2/n$. $\mathbb EW_b^2\le Cn^{-2}\mathbb Ek_b(X,Y)^2\le CF/(n^2b)$. Hence $\mathbb ER_b^2\le C_FM_b/n$.

*Loss against its size.* $\|g_b-f\|^2=B_b^2+2(P_n-P)k_b(a_b-f)+\|g_b-a_b\|^2$. The middle term has variance at most $4FB_b^2/n$. The last has mean between $\frac c{nb}-\frac Fn$ and $\frac C{nb}$. Its diagonal and off-diagonal parts have variances at most $\frac C{n^3b^2}$ and $\frac{C_F}{n^2b}$, both at most $C_FM_b/n$, since $nb\ge1$. So
$$
cM_b-\tfrac Fn-|E_b|\le\|g_b-f\|^2\le CM_b+|E_b|,\qquad\mathbb EE_b^2\le C_FM_b/n .
$$

*Conclusion.* Put $Z=\sum_{b\in\mathfrak B_n}(R_b^2+E_b^2)/M_b$. Then $\mathbb EZ\le C_F\log(en)/n$, and $|R_b|,|E_b|\le\epsilon M_b+Z/(4\epsilon)$ for all $b$ at once, also at $\hat b$. With small $\epsilon$, (2.1) gives
$$
M_{\hat b}+\|g_{\hat b}-f\|^2\le C\min_bM_b+C_F(Z+\tfrac1n). \tag{2.2}
$$
This is the first bound. *It is $o(n^{-2/3})$:* on the line $B_b^2=\frac1{2\pi}\int|\hat f|^2(1-e^{-b^2\xi^2/2})^2d\xi$, and $(1-e^{-v^2/2})^2\le v^2\min(1,v^2)$. As $\int\xi^2|\hat f|^2<\infty$, dominated convergence gives $B_b=o(b)$. On $[0,1]$ use the cosine series, with $\sum k^2|c_k|^2<\infty$ for every $f\in H^1[0,1]$.
Take $b\in[(K/n)^{1/3},2(K/n)^{1/3}]$. Then $\limsup n^{2/3}\min_bM_b\le K^{-1/3}$ for every $K$.

*(b)* $\|Z\|_{p/2}\le C_{p,F}\log(en)\,n^{-1+2/p}$. For the linear terms and the diagonal part of $\|g_b-a_b\|^2$ this is Rosenthal's inequality with $M_b\ge1/(nb)$. For $W_b$ and the off-diagonal part it is the moment inequality of Giné, Latała and Zinn. Its four terms for $W_b$ are $n^{-1}b^{-1/2}$, $n^{-1}$, $n^{-3/2}b^{-1/2}$ and $n^{-2}b^{-1}$, up to $C_{p,F}$. Their squares divided by $M_b$ are at most $C/n$.
So with probability $1-O(n^{-D})$ $M_{\hat b}\le\mu_n$, $\mu_n=C\min_bM_b+n^{-3/4}=o(n^{-2/3})$. Then $\hat b\ge b_1:=1/(n\mu_n)$, and $nb_1^3=(n^{2/3}\mu_n)^{-3}\to\infty$. Also $B_{\hat b}^2\le\mu_n\to0$. $B_b$ is increasing in $b$ and positive for $b>0$, because $f$ is not constant. So $\hat b\le b_2:=\max\{b\in\mathfrak B_n:B_b^2\le\mu_n\}\to0$.

*(c)* $\sup_{b\le b_2}B_b=B_{b_2}\to0$. As $\mathbb E\|\partial_{\log b}(g_b-a_b)\|_2^2\le C/(nb)$, summing over dyadic ranges gives $\mathbb E\sup_{b\in[b_1,b_2]}\|g_b-a_b\|_2\le C(nb_1)^{-1/2}$. One observation changes this supremum by at most $C/(n\sqrt{b_1})$, so McDiarmid gives deviations above $t$ probability $\exp(-ct^2nb_1)$, and $nb_1\ge n^{2/3}$ for large $n$. $\square$

**The point.** The noise alone costs $c(nb)^{-1}$, and the best bandwidth has error $o(n^{-2/3})$. So a bandwidth of order $n^{-1/3}$ is never competitive. Cross-validation finds $n\hat b^3\to\infty$, the condition for the count, without being told.

**Proof of Theorem 2(a) and the risk in Theorem 1.** For every sample $\sqrt{L(\hat H)}\le\sqrt{L_*}+2\|g_{\hat b}-f\|_2+\sqrt{\tau_n}$. Take root mean squares. $n^{2/3}\mathbb EL_*\to C\int(f|f'|)^{2/3}\in(0,\infty)$ for every $f\in H^1(\mathbb R)$ ([paper](../note/histograms.tex), Theorem 1).

*The oracle on $[0,1]$.* The same limit holds for every nonuniform $f\in H^1[0,1]$. The paper's proof applies without its tail step. Tile $[0,1]$ by $\lceil n^{1/3}/s\rceil$ equal blocks. The sum of free block optima is a lower bound. Joining pinned partitions, with knots at $0$ and $1$, gives an upper bound. The local limit needs only common Lebesgue points of $f'$ and $f'^2$, and the domination by block averages of $1+f'^2$ is the same.
The limit is positive, since $f'\ne0$ on a set of positive measure where $f>0$, and finite by Hölder. ([sharp-honest-oracle.md](sharp-honest-oracle.md) has this for $f\in C^1$ only.)

*Almost surely.* By (2.2) and the bound on $Z$, $\|g_{\hat b}-f\|_2^2=o(n^{-2/3})$ almost surely. $L_*$ is at least the sum of the free block optima on a fixed interval. Truncate each at a constant times $1/n$. In the Poisson model these are independent, bounded and $\asymp n^{1/3}$ in number, with means bounded below on a fixed share of the blocks. (Where $f|f'|>0$, at almost every point, the free optimum on a block converges in law to that of the Brownian problem with slope $|f'|$ and noise variance $f$, which is positive almost surely. By Egorov the truncated means are bounded below on a set of positive measure for all large $n$.) By Hoeffding $n^{2/3}L_*\ge c_f>0$ except with probability $C\sqrt n\exp(-c_fn^{1/3})$. So $1\le\sqrt{L(\hat H)/L_*}\to1$. $\blacksquare$

**Proof of the rest of Theorem 1.** A, Theorem 2(b), holds almost surely, uniformly over $b\in[b_1,b_2]$. By (b) and Borel–Cantelli $\hat b\in[b_1,b_2]$ for large $n$. $\blacksquare$

## 3. The upper bound in the tails

**Proposition 6.** Let $f\in H^1(\mathbb R)$ have monotone tails for $|x|\ge R/4$. Let $b_1\le b_2$, $b_2\to0$, $nb_1^3\to\infty$. Let $m_{(R,B)}$ count occupied bins with first observation in $R\le|x|<B$, for fits with all knots free there. Almost surely, for all large $n$, all $b\in[b_1,b_2]$ and all $R\le B\le n^{2/3}$,
$$
\frac{m_{(R,B)}}{n^{2/3}}\le C\Bigl[\int_{|x|>R/4}f^{2/3}|x|^{-1/3}dx+(nb^3)^{-1/6}\Bigl(\int_{R/4<|x|<B}\sqrt f\,dx+1\Bigr)\Bigr]+o(1),
$$
with $C$ absolute. The exceptional probabilities are $O(n^{-D})$ for every $D$.

*Proof.* First fix $b$ and $B$. This is the argument of PT with $f$ itself in place of the power $r^{-\alpha}$. Let $S=\pm[r,2r)$, $r=2^jR$, the last one clipped at $B$ but with the cells of the full shell. Put
$$
Q=C_0\max\{r f(\pm\tfrac r2),\ (1+\|f'\|_1)\,r\,e^{-r^2/(16b^2)},\ n^{-7/8}\}.
$$
*Sizes.* On $S^*=\pm[\frac r2,3r]$, $f\le f(\frac r2)\le Q/r$. Averaging translates of $f$, and bounding shifts above $r/2$ by the Gaussian tail, gives $\mathrm{TV}_S(\varphi_b*f)\le Q/r$. So $V_S\le CQ/r$, $P(S)\le Q$ and $\Pr(X+bZ/\sqrt2\in S)\le CQ$.

*Pilot noise.* Let $\xi=g_b-\mathbb Eg_b$. Except with probability $O(n^{-D})$
$$
\|\xi\|_{2,S}^2\le C\frac Q{nb}+C_D\frac{Q\log n}{nr}. \tag{3.1}
$$
$\mathbb E\|\xi\|_{2,S}^2\le CQ/(nb)$. In Bousquet's inequality, as in PT, the envelope is $U=Cb^{-1/2}$ and the variance is at most $\sigma^2=CQ/r$. Let $t^2$ be the right side of (3.1). Then $nt^2/\sigma^2\ge c\,C_D\log n$, and $nt^2/(U\,\mathbb E\|\xi\|_{2,S})$ and $nt/U$ are at least $c\sqrt{nQ}\ge cn^{1/16}$. The second term in (3.1) is needed when $b$ tends to zero slowly.

*Count.* PT (1), (2) hold with this $V_S$: they use only A (5.1), the subdivision and independence. With $\sqrt r\,\|\xi\|_{2,S}$ from (3.1)
$$
m_S\le C\Bigl[n^{7/12}+n^{2/3}Q^{2/3}+\sqrt{\tfrac nb}\sqrt{rQ}\Bigr]+\sqrt{C_DnQ\log n}. \tag{3.2}
$$
*Sum.* By monotonicity $r\sqrt{f(r/2)}\le4\int_{r/4}^{r/2}\sqrt f$ and $(rf(r/2))^{2/3}\le C\int_{r/4}^{r/2}f^{2/3}x^{-1/3}$. The terms $r\,e^{-r^2/(16b^2)}$ sum to $o(1)$ as $b\to0$, also after roots and with the factor $\sqrt r$. The terms with $n^{-7/8}$ give $\sum\sqrt{rn^{-7/8}}\le Cn^{-1/16}$, as $B\le n^{2/3}$. There are $O(\log n)$ shells. The tolerance enters PT (1) through $n\sqrt{r}\sqrt{n\tau_n}\le n^{3/2}\sqrt{\tau_nB}=o(n^{2/3})$, again by $B\le n^{2/3}$.

*All $b$ and $B$.* Take a net of $n^{10}$ values of $b$ in $[b_1,b_2]$. For $b$ next to the net point $b'$ write $g_b-f=(\mathbb Eg_{b'}-f)+\xi_{b'}+(g_b-g_{b'})$ in A (5.1) and use the cells of $b'$. The last term has $L^2$ norm at most $n^{-5}$. For the clipped shell keep the cells $J$ of the full one. The proof of A (5.1) bounds the bins between any two knots in $J$ by the same $Y_J,K_J$. So these also serve $J\cap[r,B)$, for all $B$ at once, with at most two more bins per cell that contains $B$. $\square$

**Proof of Theorem 3, first part, and Theorem 2(b).** Let $\int\sqrt f<\infty$. Monotonicity gives $x\sqrt{f(x)}\to0$. So $f(x)=o(x^{-2})$, $P(|X|>B)=o(1/B)$, and $\int_{|x|>1}f^{2/3}|x|^{-1/3}\le C\int x^{-5/3}<\infty$. Hence (T) holds and $I(f)<\infty$.
Take $B=\sqrt{nb}\le n^{1/2}$. Beyond $B$ there are at most $2nP(|X|>B)+n^{1/2}=o(\sqrt{n/b})+n^{1/2}$ observations, except with probability $\exp(-cn^{1/2})$. For all $b\in[b_1,b_2]$ at once use dyadic $B$ and monotonicity. Moreover
$$
\sqrt{n/b}=n^{2/3}(nb^3)^{-1/6}=o(n^{2/3}).
$$
A bin that starts there contains at least one of them. With Proposition 6
$$
\lim_{R\to\infty}\limsup_n\sup_{b}\ n^{-2/3}m_{\{|x|>R\}}=0\quad\text{a.s.}
$$
The local part is as in PT, "Summation and the local limit". The lower half and the good blocks are A, Theorem 4(a) and §6. They need (P) and (D) on bounded intervals, which hold almost surely and uniformly over $[b_1,b_2]$ by the proof of A, Theorem 2(b), with $\varphi_b*f'$ for the bias. A, Lemma 1, also needs $\sup_b\|g_b-f\|_2\to0$, which is Proposition 5(c). A, Lemma 8(a), covers the rest of $[-R,R]$, and A, §7, the contents.
For Theorem 2(b) use Proposition 5(b).

*At $nb^3=K$.* The proof of Proposition 6 uses $b\to0$ and $nb^3\ge1$ only. So with $R$ fixed the tails hold $O(n^{2/3})$ bins, and so does the region beyond $\sqrt{nb}$. The centre $[-R,R]$ is one more shell. There $V_S\le3\|f'\|_1$ and $\|\xi\|_{2,S}^2\le C_f/(nb)$, so it holds at most $C_{f,R}(n^{2/3}+\sqrt{n/b})$ bins. $\blacksquare$

## 4. Necessity of $\int\sqrt f<\infty$

**Proposition 7.** There are absolute $c_0,\varepsilon_0>0$ such that for every density $f\in H^1(\mathbb R)$, $K\ge1$ and $\rho<\infty$, with $b=(K/n)^{1/3}$ and with probability tending to one
$$
m^-\ \ge\ c_0K^{-1/6}n^{2/3}\int_{U_K\cap[-\rho,\rho]}\sqrt f\,dx,\qquad U_K=\{f>0,\ f'^2\le\varepsilon_0f/K\}.
$$

**Proof of Theorem 3, $\int\sqrt f=\infty$.** Monotone tails and $f\in H^1$ give $\int|f'|<\infty$. Nothing else about the tails is used. Off $U_K$, where $f>0$, $\sqrt f<(K/\varepsilon_0)^{1/2}|f'|$. So
$$
\int_{U_K^c}\sqrt f\le(K/\varepsilon_0)^{1/2}\int|f'|<\infty,
$$
and $\int\sqrt f=\infty$ forces $\int_{U_K}\sqrt f=\infty$ **for every $K$**. At fixed $K$ let $\rho\to\infty$ in Proposition 7. This is the first claim.

For the second choose $\rho_K$ with $\int_{U_K\cap[-\rho_K,\rho_K]}\sqrt f\ge K^2$. By Proposition 7 there are $n_1<n_2<\cdots$ such that for $n\ge n_K$ the bandwidth $(K/n)^{1/3}$ gives $m^-\ge c_0K^{11/6}n^{2/3}$ with probability at least $1-\frac1K$. We may take $n_K\ge K^2$ and $\omega_n\ge K$ for $n\ge n_K$.
Let $K_n=\max\{K:n_K\le n\}$ and $b=(K_n/n)^{1/3}$. Then $nb^3=K_n\to\infty$, $b\to0$ and $m^-/n^{2/3}\to\infty$ in probability. $\blacksquare$

**Proof of Proposition 7.** This is the proof of A, Theorem 5, with $f(x)$ and $K$ fixed instead of $x\to\infty$. I list what changes.

*Points.* Choose a compact $E\subset U_K\cap[-\rho,\rho]$ with $f\ge f_*>0$ on $E$ and at least half of the integral, on which $f,f'$ are bounded and, uniformly in $x\in E$,
$$
\frac1h\int_{|y-x|\le h}|f'(y)-f'(x)|^2dy\to0\quad(h\to0). \tag{4.1}
$$
Fix $x\in E$, $f_0=f(x)$, $\gamma=(f_0/(nb^3))^{1/2}=(f_0/K)^{1/2}$. So $|f'(x)|\le\sqrt{\varepsilon_0}\,\gamma$. $N=nf_0b\to\infty$. By (4.1), $f=f_0+O(b\log^2n)$ on windows of radius $b\log^2n$, and $\varphi_b*f'=f'(x)+o(1)$ on windows of radius $O(b)$. Take $\varepsilon_0=1$.

*Tilt.* As in A, with $\lambda$ a large absolute constant and window constant $\lambda$: $f^\lambda=f+\lambda\gamma b\,\theta((\cdot-x)/b)$. It is a density for large $n$, as $\gamma b\to0$. The second moment of the likelihood ratio is at most $\exp(C\lambda^5)$.

*(8.2) of A.* Under the tilt $(\mathbb Eg)'=\lambda\gamma(1+O(e^{-c\lambda^2}))+f'(x)+o(1)$ on $J=[x-b,x+b]$. The extra slope is at most $\gamma$ and goes into $B$. $|\varphi_b*f-f|=o(b)$ on $J$.

*(8.3) of A.* The new term in $\zeta$ is the bias $\beta(y)=F(y)-(\varphi_b*F)(y)$. It is deterministic, so (8.3) and the local event are stated for $\zeta-\beta$. By Cauchy–Schwarz $|\beta(y)|\le Cb^{3/2}\,\omega(y)$, where $\omega(y)$ is the $L^2$ norm of $f'$ on $[y-b\,s,y+b\,s]$ averaged over $s$ with a Gaussian weight. For an end $y$ of a part $R$ in Step 1
$$
\frac{n\beta(y)^2}{|R|}\le\frac{CK\omega(y)^2}{|R|} .
$$
If $|y-x|\le\delta$, then by (4.1) $\omega(y)^2\le C(|y-x|+b)(f'(x)^2+o(1))$ and $|y-x|+b\le C|R|$, so this is at most $C\varepsilon_0f_0+CK\,o_\delta(1)$, with $o_\delta(1)\to0$ as $\delta\to0$. Choose $\delta$ first, so that this error is below $f_*$. If $|y-x|>\delta$, then $|R|\ge c\delta$ and $\omega(y)\to0$ uniformly as $n\to\infty$, so the term is $o(1)$. The noise part of $\zeta$ is as in A up to distance $b\log^2n$. Further out $\zeta_{\rm noise}^2\le CF b\log n/n$, which gives at most $CF/\log n=o(1)$.

*Step 1.* The gain is at least $f_0(c\lambda^2-CB^2-C\lambda^2/\lambda-C)-o(1)>0$ for $\lambda$ large. A bin of infinite length is empty and does not meet $J$, except with probability $o(1)$.

*Steps 2 to 5* are unchanged. The slope of $g$ is $g_0=\lambda\gamma$ up to $(B+1)\gamma$, the unit is $\ell=\lambda^{-2/3}b$ and $N_0=nf_0\ell\to\infty$. In Step 5 a split gains at least $c\,g_0^2f_0^{-3}n^{-3}$. This is a constant times $n^{-3}$, uniformly on $E$, so at most $Cn^3\tau_n=o(n^{2/3})$ pieces are lost.

*Sum.* The local event has probability at least $p>0$, absolute, depends on the data within $2b\log^2n$ of $x$, and gives at least $c\sqrt{nf(x)b}$ bins. Tile $[-\rho,\rho]$ by intervals of length $4\lambda b$, choose a point of $E$ in every third tile that contains one, and use $O(\log^2n)$ classes of independent events. By Chernoff, with probability tending to one,
$$
m^-\ge c\sum_{\rm tiles}\sqrt{nf(x)b}\ \ge\ c'\sqrt{n/b}\int_E\sqrt f=c'K^{-1/6}n^{2/3}\int_E\sqrt f .
$$
($f$ varies by $O(\sqrt b)$ on a tile and $f\ge f_*$ on $E$. Of the three classes of tiles take the one with the largest sum.) $\square$

## 5. Capped regions

**Outer cells.** $h=1/\lceil n^{1/3}\rceil$ and $D=\lceil n^{1/6}\rceil$. Outside $[-M,M]$: cells $[ih,(i+1)h)$ up to $\pm D$, then $\lceil\sqrt n/(j+1)^2\rceil$ equal cells on $\pm[2^jD,2^{j+1}D)$, $0\le j<\lceil\log_2n\rceil$, then one cell per side reaching beyond the sample, at least as long as its distance from $0$, as in A, §8, Remark 1. For every sample there are $O(\sqrt n)$ of them.

**Proof of Theorem 4.** *Count and contents.* Proposition 6 with $B=M$ applies. By Cauchy–Schwarz
$$
(nb^3)^{-1/6}\int_{R/4<|x|<M}\sqrt f\le(nb^3)^{-1/6}\sqrt{2M\,P(|X|>R/4)}\le C\,P(|X|>R/4)^{1/2},
$$
since $M=O((nb^3)^{1/3})$. This tends to zero as $R\to\infty$, and so does $\int_{|x|>R/4}f^{2/3}|x|^{-1/3}$. The outer cells add $O(\sqrt n)$. The local part is as in section 3. All bounds hold for all integers $M\le n^{1/12}$ and all $b\in[b_1,b_2]$ at once. So $M=\hat M$, $b=\hat b$ are allowed by Proposition 5(b). $\hat M\to\infty$ and $\hat M=O((n\hat b^3)^{1/3})$.

*Risk.* Let $H^\circ$ have the best knots for $f$ on $[-R,R]$, with knots at $\pm R$, and outside it the cells of the rule with $M=R$. It is allowed for **every** integer $M\ge R$, because the cells between $R$ and $M$ are cells of one lattice and the region up to $M$ is free. So on $\{\hat M\ge R\}$ $\sqrt{L(\hat H)}\le\sqrt{L(H^\circ)}+2\|g_{\hat b}-f\|_2+\sqrt{\tau_n}$, and
$$
\limsup n^{2/3}\mathbb EL(H^\circ)\le C\int_{-R}^R(f|f'|)^{2/3}+C'\int_{|x|>R}(f+f'^2).
$$
The outer cells cost $o(n^{-2/3})$ by A, §8. On $\{\hat M<R\}$, an event of vanishing probability, compare with $H^{\circ\circ}$, the lattice cells on all of $[-D,D]$ and the same shells. $\mathbb EL(H^{\circ\circ})^2\le C_fn^{-4/3}$, so this event contributes $o(n^{-2/3})$. Let $R\to\infty$. $\blacksquare$

## 6. Numbers

*Risk and count on $[0,1]$.* Reflected pilot, grid of $32n^{1/3}$ cells, dyadic bandwidths down to $\frac14n^{-1/3}$, [code](../sim/onerule/risk.cpp), [data](../sim/onerule/risk.csv). On this grid the count is that of the grid law, not $\kappa I(f)n^{2/3}$. "log" is $0.34\,\mathrm{sd}\,\log(en)n^{-1/3}$ from [note-pilot.md](note-pilot.md). The last density is $1+0.9\sum_{j\le14}2^{-1.02j}\cos(2\pi2^jx)$, which behaves like a function with $s=1.02$ at these sizes. 200, 100 and 32 samples.

| Density | $n$ | risk / oracle, CV | log | count / oracle, CV | log |
|---|---|---:|---:|---:|---:|
| $\frac12+x$ | $10^3$ | 2.11 (0.10) | 1.97 (0.04) | 1.09 | 1.19 |
| | $10^4$ | 1.59 (0.06) | 1.54 (0.02) | 1.10 | 1.18 |
| | $10^5$ | 1.29 (0.03) | 1.34 (0.02) | 1.10 | 1.18 |
| Beta(2,2) | $10^3$ | 2.39 (0.06) | 2.08 (0.04) | 1.06 | 0.98 |
| | $10^4$ | 1.81 (0.05) | 1.73 (0.03) | 1.04 | 0.97 |
| | $10^5$ | 1.46 (0.02) | 1.50 (0.02) | 1.04 | 0.98 |
| Cusp $\lvert x-\frac12\rvert^{0.55}$ | $10^3$ | 2.36 (0.07) | 1.92 (0.04) | 1.00 | 0.92 |
| | $10^4$ | 1.92 (0.05) | 1.96 (0.04) | 1.12 | 0.95 |
| | $10^5$ | 1.76 (0.04) | 2.20 (0.07) | 1.13 | 0.96 |
| $s=1.02$ | $10^3$ | 1.85 (0.02) | 5.27 (0.12) | 0.98 | 0.43 |
| | $10^4$ | 1.76 (0.02) | 6.60 (0.15) | 1.02 | 0.44 |
| | $10^5$ | 1.67 (0.02) | 11.49 (0.22) | 0.95 | 0.41 |

For smooth densities the two are close. For rough ones only cross-validation improves. **All ratios are far from one at these sizes, and for the rough density the approach is very slow.** The theorem gives no rate: $o(n^{-2/3})$ in Proposition 5 can be arbitrarily slow in $H^1$.

*The unit $\sqrt{n/b}$.* For the uniform density the oracle needs one bin and every bin of the fit is excess. Exact-knot solver of [count-law.md](count-law.md) with a reflected pilot, $m/\sqrt{n/b}$:

| $n$, $b$ (samples) | $10^3$, 0.1 (60) | $10^3$, 0.3 (60) | $4\cdot10^3$, 0.05 (30) | $4\cdot10^3$, 0.1 (12) | $1.6\cdot10^4$, 0.03 (8) | $1.6\cdot10^4$, 0.05 (6) |
|---|---:|---:|---:|---:|---:|---:|
| | 0.90 (0.02) | 0.99 (0.05) | 0.90 (0.02) | 0.86 (0.05) | 0.79 (0.03) | 0.75 (0.07) |

The order is right while $n/b$ varies by a factor of 160. The ratio may still be falling, so I claim no constant.

## 7. Open

1. *A limit law at $nb^3\to K$.* The local problem has a Brownian limit, so I expect $m/n^{2/3}\to\int(f|f'|)^{1/3}\Psi(Kf'^2/f)\,dx$ with one universal $\Psi$, $\Psi(\infty)=\kappa$ and $\Psi(t)\asymp t^{-1/6}$ at $0$. This has the same form as the grid law. It would contain Theorem 3 and should show that $nb^3\to\infty$ is necessary for the oracle count.
2. *Tails that are not monotone.* Section 3 should work if $\sum_k\|f\|_{\mathrm{BV}[k,k+1]}^{1/2}<\infty$, where $\|f\|_{\mathrm{BV}}$ is supremum plus variation. For monotone tails this is $\int\sqrt f<\infty$. Not written.
3. *Grids.* For the grid of the paper the same reasoning, with the local count $n^{4/15}G^{1/5}(g'^2/f)^{4/15}$, predicts an excess of order $n^{4/15}G^{1/5}(nb^3)^{-4/15}\,|\{|x|\le M,\ nfb>1\}|$. **Length replaces $\int\sqrt f$.** For the normal the length is $O(\sqrt{\log n})$, so $b=n^{-1/3}\log(en)$ should keep the order $n^{7/20}$. Heuristic.
