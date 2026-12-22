# Counting bins fitted to a Gaussian pilot on the line

This addresses questions 2 and 3 in §10 of [attainment.md](attainment.md), denoted A below. It uses A's local results, in particular (5.1). It has been [reviewed](../reviews/pilot-tail-referee.md) and found correct. [one-rule.md](one-rule.md) has the general form. The optimization here allows arbitrary real knots in the fitted region. The grid in the simulations is a different problem.

## Claims

Let $f\in H^1(\mathbb R)$ be a density with eventually monotone tails. Suppose
$P(|X|>r)\le C r^{-\alpha}$ for large $r$ and some $\alpha>0$.
Write $T=n^{1/3}$, $L=\log(en)$, $b=L^a/T$ with fixed $a>0$, and use the ordinary Gaussian KDE $g$ from the same data. Use the limiting occupied counts $m^\pm$ of A. By the dyadic argument in [theorems.md](theorems.md), (T) there holds and $0<I(f)=\int(f|f'|)^{1/3}<\infty$.

1. **Unrestricted fit.** If $\alpha>1$, or if $\alpha=1$ and $a>2$, then $m^\pm/T^2\to\kappa I(f)$ almost surely and in every finite $L^p$. The empirical distribution of the contents of occupied bins converges almost surely in total variation to Borel(1). This includes the normal for every $a>0$.
2. **Cauchy.** For $\alpha=1$ the upper bound is $O(T^2(1+L^{1-a/2}))$ almost surely and in every finite $L^p$. Thus for the Cauchy and $a=1$ the order is $n^{2/3}\sqrt{\log n}$ in expectation and with probability tending to one, by A, Theorem 5. More generally for the Cauchy the oracle count limit holds exactly when $a>2$ within this bandwidth family. At $a=2$ the order is right but A proves a strictly positive excess on the $T^2$ scale.
3. **Universal growing core.** For $a=1$ and any $\alpha>0$, use A, Theorem 4(c), with $M_n=\lceil L\rceil$ and the finite exterior rule in A, §8, Remark 1. Both conclusions of claim 1 hold. This requires no knowledge of $\alpha$. If also $f\in H^s$, $s>1$, this same rule attains the sharp oracle risk.

The first two claims also admit the variation assumption $\operatorname{TV}_{[r,2r]} f+\operatorname{TV}_{[-2r,-r]} f\le C r^{-1-\alpha}$ in place of eventual monotonicity. The probability bound and this assumption imply the same supremum bound on each shell.

## The estimate on a shell

Take a deterministic interval $S$ in the fitted region, of length $w$, $q=P(S)$. Put $d=\mathbb Eg-f$, $\xi=g-\mathbb Eg$ and
$V_J=\operatorname{TV}_J f+\operatorname{TV}_J d$ for $J\subset S$. Count bins by their first observation. Comparisons between knots inside $S$ are legal even with forced exterior cells. Skip $q=0$.

Start with $M=\max(\lceil n^{1/6}\rceil,\lceil(nw^2V_S^2/q)^{1/3}\rceil)$ equal pieces. Bisect until $\lambda_J=nP(J)\le4$ or $n|J|V_J^2\le v_J=P(J)/|J|$. This deterministic tree is finite. The subdivision proof in [compact-h1-counts.md](compact-h1-counts.md), §1, gives
$$
\sum_J\sqrt{\lambda_J}\le C(\sqrt{Mnq}+nwV_S/M)
\le C(n^{7/12}\sqrt q+T^2(wqV_S)^{1/3}).
$$
Indeed a split parent pays $\sqrt{\lambda_J}<n|J|V_J$, and the variations at each generation sum to at most $V_S$.

On a terminal cell with $\lambda_J>4$, use A (5.1). The extra deterministic variation in the stopping rule ensures
$$
n\sqrt{|J|}\min_c\|d-c\|_{2,J}\le n|J|V_J\le\sqrt{\lambda_J}.
$$
Absorb this contribution times $K_J$ into $Y_J$. On cells with $\lambda_J\le4$ take $Y_J=N(J)$, $K_J=0$. Thus simultaneously over fits within tolerance $\tau$,
$$
m_S\le\sum_J Y_J+
n\Big(\sum_J|J|K_J^2\Big)^{1/2}
\Big(\|\xi\|_{2,S}+\sqrt{n\tau}\Big).
\tag{1}
$$
There are at most $n/4$ large cells. At fixed $n$ let $\tau\downarrow0$ in this bound, using the same envelopes for all fits. Equivalently use (1) for arbitrarily good representatives of each limiting count and contents vector. There are finitely many such discrete vectors.

For any fixed $D>0$ the following bounds hold outside an event of probability $O_D(n^{-D})$ for the size-$n$ sample:
$$
\sum_JY_J\le C(n^{7/12}+T^2(wqV_S)^{1/3}),\qquad
\sum_J|J|K_J^2\le Cw. \tag{2}
$$
Indeed in the Poisson model the variables on disjoint cells are independent. A (5.1) gives all fixed moments at scales $\sqrt{\lambda_J}$ and $1$ on large cells. For small cells the $p$th centered moment in absolute value is $O_p(\lambda_J)$ for $p\ge2$. Rosenthal gives centered $L^p$ norms at most $C_p\sqrt n$ and $C_p w/\sqrt M$ respectively, using $\sum_J|J|^2\le w^2/M$. The means satisfy (2) by subdivision. Apply Markov with $p$ sufficiently large, increasing the constants in (2), and pay $O(\sqrt n)$ to condition on total count $n$. This argument conditions only the envelopes. The pilot noise below is estimated directly under fixed sample size.

## Noise and variation

Let $S\subset[r,2r]$ or its reflection, $r$ sufficiently large, $Q=r^{-\alpha}$. Monotonicity and the probability bound give $\sup f+\operatorname{TV} f\le C Q/r$ on the enlarged shell $[r/2,3r]$ on the same side. The same bound holds on $S$ for $\mathbb Eg=\varphi_b*f$. Average translates with shifts at most $r/2$ and bound the other shifts by the global supremum and total variation of $f$ times the Gaussian tail. These global bounds are finite by $H^1$ on compact sets and monotonicity in the tails. Thus $V_S\le C Q/r$ and $q\le C Q$.

For the shells used below $nQ\ge n^{1/4}$ eventually. With probability at least $1-O_D(n^{-D})$,
$$
\|\xi\|_{2,S}\le C\sqrt{Q/(nb)}. \tag{3}
$$
Here are details to avoid losing a logarithm. The expected squared norm is at most
$C(nb)^{-1}\Pr(X+bZ/\sqrt2\in S)\le C Q/(nb)$ for an independent standard normal $Z$. Use Bousquet's inequality as in A §8 on the unit ball of $L^2(S)$, taking a countable dense subset. The centered functions of $X$ are obtained from $h\mapsto(\varphi_b*h)(X)$ with $h$ extended by zero. Their envelope is $U=C b^{-1/2}$ and their variances are at most $\sigma^2=CQ/r$ by Young's inequality on the enlarged shell and the squared Gaussian kernel tail outside it. With $t=\sqrt{Q/(nb)}$ and $E=\mathbb E\|\xi\|_{2,S}\le Ct$, the exponent at a fixed multiple of $t$ is at least
$$
c\,nt^2/(\sigma^2+UE+Ut)\ \ge\ c'\min(r/b,\sqrt{nQ}).
$$
This proves (3). The same argument and (1)–(2) hold on any fixed central interval with $Q=1$ and constants depending on that interval.

Combining these estimates, for limiting fits on each such shell,
$$
T^{-2}m_S\le C\left(n^{-1/12}+r^{-2\alpha/3}
L^{-a/2}r^{(1-\alpha)/2}\right). \tag{4}
$$
No independence between the fitted histogram and the KDE was used.

## Summation and the local limit

Use dyadic shells starting at a fixed large dyadic $R$ on both sides. For unrestricted fits stop at $B=(nb)^{1/(1+\alpha)}$, clipping the last shell. Then $n B^{-\alpha}\ge n^{1/4}$ eventually. Outside this cutoff the count is bounded by the observation count, at most $C n B^{-\alpha}$ except with exponentially small probability by the binomial tail bound. Dividing by $T^2$ gives $O(L^{-a/2}B^{(1-\alpha)/2})$. For the core rule stop at $M_n$ instead. The prescribed cells up to $n^{1/6}$ and the shells beyond it through $\lceil\log_2 n\rceil$ plus one terminal cell per side contribute $O(\sqrt n)$ occupied bins deterministically.

There are $O(\log n)$ shells. The first term of (4) sums to $o(1)$, the second to $O(R^{-2\alpha/3})$. For $\alpha>1$ the third sums to $O(L^{-a/2})$, and for $\alpha=1$ to $O(L^{1-a/2})$. For the core rule with $a=1$ it sums to $o(1)$ for every $\alpha>0$, since at $\alpha=1$ there are only $O(\log L)$ shells and for $\alpha<1$ the bound is $O(L^{-\alpha/2})$. All estimates hold eventually almost surely by (2)–(3). They also bound all finite moments at the claimed scales by taking $D$ arbitrarily large and using $m\le n$ on the exceptional event. For $\alpha<1$ the unrestricted bound from the same sum is $O(n(nb)^{-\alpha/(1+\alpha)})$.

In the success cases this gives
$$
\lim_{R\to\infty}\limsup_n T^{-2}m_{\{|x|>R\}}=0
$$
almost surely, uniformly for limiting fits. Here and above a bin is assigned by its first observation. For clarity, the passage to the sharp constant uses the following local steps from A.

* Fix $R$ first. On compact good sets $G\subset(-R,R)$ use the proof of A, Theorem 4(a). The global $L^2$ consistency needed to shorten long bins still holds, and the comparison cuts around $G$ lie inside the fitted region eventually. Conditions (P) and (D) hold locally by A §8. Thus the lower bound is $\kappa I_G$ after the block limits.
* For the upper bound use A §6 on the same good blocks. Outside their neighbourhood but inside $[-R,R]$ apply A, Lemma 8(a), to the finitely many remaining intervals, paying $C_* I_{[-R,R]\setminus G}$ after shrinking the neighbourhood. This lemma only compares between existing knots. The two cuts at $\pm R$ affect at most two crossing bins. Add the tail bound above. Exhaust $(-R,R)$ by good sets in $I$-mass and then send $R$ to infinity along dyadic values.
* In A §7 the discarded count divided by $T^2$ now tends to zero in the same successive limits. The upper bound for $S^\circ$ there and the count limit then give vanishing normalized $S^\circ-m^\circ$. The contents argument gives convergence at each $k$, hence in total variation since the Borel probabilities sum to one. The moment bounds including the central interval give uniform integrability to every finite order for the normalized counts.

Finally, for the risk in claim 3 compare on the growing core with the true oracle pinned on a fixed $[-R,R]$ and equal cells of width comparable to $1/T$ on the two remaining strips. Their expected cost is bounded by $CT^{-2}\int_{|x|>R}(f+|f'|^2)$. The triangle inequality transfers this upper bound in root mean square with additive $2(\mathbb E\|g-f\|_2^2)^{1/2}=o(T^{-1})$ for $s>1$. The prescribed exterior costs $o(T^{-2})$ by A §8, Theorem 4(c) and Remark 1. Take the fixed-interval sharp risk limit, then send $R$ to infinity. The unrestricted oracle gives the reverse bound.
