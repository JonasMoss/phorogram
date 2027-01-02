# Were the tree theorem and the class theorem known?

*Literature check by an AI agent, 2 January 2027. No human has read this. "Not found" means a limited search. "Our step" marks what the cited paper does not say.*

| Result | Verdict |
|:--|:--|
| **A, upper bound** ([`sample_tree`](../lean/Survey/SampleTree.lean)) | Corollary of Birgé and Massart (2001) |
| **A, lower bound and equivalence** | **Close but different.** Known for smoothness classes above the critical line (Donoho 1997). Not found for all classes with (i) and (ii) |
| **A, both conditions needed** | Not found as statements. The examples are elementary |
| **B** ([`flat_class`](../lean/Survey/FlatClass.lean)), the rates | Known or corollaries, except that at $p=\frac23$ we found the lower bound only in white noise |
| **B, one histogram for all $p\ge\frac23$** | Not found stated, but by our reading a **short corollary** of Akakpo (2012). Do not call it new |

## A: closest results

1. **[Donoho (1997)](https://doi.org/10.1214/aos/1069362377)**, Lemmas 9.2, 9.3 and 10.1, pp. 1891–1895. For his anisotropic classes in the plane with $\frac1p<r+\frac12$, "the risk of ideal dyadic CART is within constant factors of the minimax risk". That is $R\asymp\sup_\Theta A$. *Difference:* special classes, and constants that depend on them. There trees cost no more than free choice of terms, so addresses never matter.
2. **[Birgé and Massart (2001)](https://doi.org/10.1007/s100970100031)**, Theorem 2 with (3.12), pp. 222–225. If the models $m$ have weights with $\sum e^{-L_mD_m}<\infty$, pruning loses at most $C\inf_m\{d^2(s,S_m)+\varepsilon^2D_m(1+L_m)\}+C\varepsilon^2$. With at most $4^D$ trees, $L_m=2$ will do. This is our upper bound, apart from the estimate $0$. Their Theorem 5 and Proposition 5, pp. 240 and 247–248, have the lower bound $c\varepsilon^2D\log\frac ND$ for $D$ spikes among $N$ places. *Difference:* one level, no tree.
3. **[Prasadan and Neykov (2026)](https://arxiv.org/abs/2412.03832)**, Theorem 5.10, p. 25, with no outliers, and [their paper on regression](https://arxiv.org/abs/2401.07968), Theorem 3.15, p. 11. For every star-shaped class the minimax risk is $\asymp\sup\{\eta^2:\eta^2/\sigma^2\le\log M^{\rm loc}(\eta)\}$, with local packing numbers $M^{\rm loc}$. By (i) our classes are star-shaped. *Difference:* the packing numbers must still be found. A computes this quantity, in effect.
4. **[Neykov (2026)](https://arxiv.org/abs/2606.01554)**, Theorem 2.8 and (2.6), pp. 8 and 11. The analogue for *all* permutations: over balls of symmetric norms, sparse approximation with the price $\sigma^2s\log\frac{en}s$ has the minimax risk up to a factor $\log n$. *Difference:* no tree, convex sets, and a logarithm is lost.
5. **[Donoho, Johnstone, Kerkyacharian and Picard (1995)](https://doi.org/10.1111/j.2517-6161.1995.tb02032.x)**, section 5, Theorems 5 and 6, pp. 15–19 of the preprint. Condition (i) alone: soft thresholding is nearly minimax over every solid orthosymmetric class, up to logarithms. *Difference:* swaps replace the logarithm by the exact cost of addresses.
6. **[Arias-Castro, Candès, Helgason and Zeitouni (2008)](https://arxiv.org/abs/math/0701668)**, Theorem 1.3, p. 7, proof pp. 16–18. A random path in a binary tree with mean $\mu$ at each node can be detected reliably exactly if $\mu\ge\sqrt{2\log2}$. So a hidden path costs a constant energy per level. They too count the common nodes of two random paths. *Difference:* detection of one path, not estimation over a class.

**Why not a corollary.** None of these has the step to long silent chains: energy sent up the tree, and the recursion for two copies.

*Sentence for "Earlier work":* "The upper bound is model selection as in Birgé and Massart (2001). For some smoothness classes Donoho (1997) showed that the ideal tree has the minimax risk up to constants. For star-shaped classes the risk is known in terms of local entropy (Prasadan and Neykov 2026). We have not found the lower bound for all classes that are closed under shrinking and swaps."

## B: closest results

1. **[Akakpo (2012)](https://arxiv.org/abs/1102.3108)**, Theorem 3 and Proposition 5, pp. 16–17. With degree $0$ the estimate is one dyadic histogram that does not know $M$. For bounded $f$ its loss is at most $C\min_m\{\lVert f-f_m\rVert^2+C_M|m|/n\}$ over dyadic partitions with bins of length at least about $\frac{\log n}n$. *Our step, checked by another AI agent:* cut $I$ if $B_I^2>\tau$ and $I$ is longer than that. With $\tau=\frac Mn$ the count in our own [proof](../simplify/view-approximation.md#payoff-2-the-pruned-tree-needs-no-logarithm-for-bounded-classes) gives $n^{-2/3}$ for $p>\frac23$. With $\tau=\frac{M\log n}n$ it gives $(\log n/n)^{2/3}$ at $\frac23$. There the squared bias must be summed as $\sum B_I^2\le\tau^{2/3}\sum B_I^{2/3}\le\tau^{2/3}v$, and not as $\tau$ times the number of bins. Theorem 4 there, p. 18, stops at $\alpha<1$ for histograms. With linear pieces it covers $\alpha=1$ for $p>\frac67$.
2. **[Sart (2026)](https://hal.science/hal-05497989)**, PDF p. 24. For bounded $f$ and smoothness $1$ in $L^p$: $n^{-2/3}$ for $p>\frac23$, and $\log n\,(\log n/n)^{2/3}$ at $\frac23$. One wavelet rule, not a histogram.
3. **[Xu, Ghosh and Tan (2026)](https://arxiv.org/abs/2603.05340)**, Theorem 6.1, p. 12. Least squares over all trees in regression, $\alpha=1$ and $p>\frac23$ included: $(\log n/n)^{2/3}$. *Difference:* a logarithm.
4. **Birgé and Massart (2001)**, Proposition 5. The logarithm at $\frac23$ in white noise: one Haar level with $N=\sqrt n$ and $\sum|b_I|^{2/3}\le cv$ lies in the class (our step) and has risk of order $(\log n/n)^{2/3}$. The asymptotic form is due to Donoho and Johnstone (1994), Theorem 3.

*Sentence:* "The rates are classical or follow from known results. That one dyadic histogram has them for all $p\ge\frac23$ follows from Akakpo's inequality (2012) and a count of the cuts. We have not found it stated."

## Search and limits

Some 60 queries in Semantic Scholar, arXiv and the web, and citing papers by title. OpenAlex refused access midway, so papers citing Birgé and Massart were not screened. Not opened: Johnstone's book.

## Read afterwards

*Another AI agent read these on the same day, in the parts named.*

* **[Donoho (1993)](https://doi.org/10.1006/acha.1993.1008)**, sections 1 to 9. Condition (i) alone. If the noise is not random but only bounded by $\delta$ in each coordinate, then the minimax error is $\sup_\Theta\sum_i\min(\theta_i^2,\delta^2)$ up to a factor four, see (20), p. 108. With random noise a threshold rule has this up to a factor $\log\frac1\epsilon$ (Theorem 11, p. 109). *Difference:* A says what the risk is between these bounds, for classes with (ii). So addresses cost something only if the noise is random.
* **[Donoho, Liu and MacGibbon (1990)](https://doi.org/10.1214/aos/1176347758)**, pp. 1418–1425. Over a box $|\theta_i|\le\tau_i$ the minimax risk is at least $\frac1{2.22}\sum\min(\tau_i^2,\sigma^2)$ (Theorem 2 and Proposition 3). That is step 1 of our lower bound, with a better constant.
* **[Donoho (1996)](https://doi.org/10.1006/acha.1996.0032)**, all. For solid classes the number of bits has the same exponent as the number of terms (Theorem 2, p. 390). Addresses cost a logarithm, and the paper ignores it on purpose.
* **[Donoho and Johnstone (1994)](https://doi.org/10.1007/BF01199026)**, pp. 277–279. Theorem 3: over the ball of $\ell_p$ in $n$ dimensions, $0<p<2$, the minimax risk is $\sim(2\sigma^2\log n\sigma^p)^{1-p/2}$, if $n\sigma^p\to\infty$ and $\sigma^2\log n\sigma^p\to0$. With $p=\frac23$ and $\sigma^2=\frac1n$ on one Haar level of about $\sqrt n$ places this is the order $(\frac{\log n}n)^{2/3}$.

The verdicts stand. More in [the notes](../../literature/trees-and-hindsight.md#minimax-risk-and-trees).
