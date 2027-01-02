# Are the three results of other-views.md known?

*Literature check by an AI agent, 2 January 2027. No human has read this. It covers [the three results](../simplify/other-views.md#the-answer). Page numbers count the pages of the arXiv PDF. "Not found" means a limited search.*

| Result | Verdict |
|:--|:--|
| 1. $D=D_{\rm list}$ | **Corollary of known theorems** once the problem is cut into blocks. Only the cutting is ours. A shorter proof exists |
| 2. Factor $a/(a-1)$ | **Close.** The derivative is known, and a factor four without cuts is in print (Watanabe 2010). General formula not found |
| 3. Rate in Theorem 3.1 | **Not found** for this loss. The method is standard. For the Grenander estimator the error is smaller |

## 1. Lists and descriptions

**Closest.**

* Li and El Gamal ([arXiv:1701.02827](https://arxiv.org/abs/1701.02827)), Theorem 1, p. 2: for any $(X,Y)$ with $I(X;Y)<\infty$ there is $Z$ independent of $X$ with $Y=g(X,Z)$ and $H(Y|Z)\le I+\log(I+1)+4$ bits. On p. 6 they pass from variable to fixed length: code many blocks, and discard descriptions that are too long.
* Kostina and Verdú ([arXiv:1102.3944](https://arxiv.org/abs/1102.3944)), Theorem 1, p. 3, credited to earlier work: a list of $M$ words fails with probability at most $P(d>y)+P(i>\log M-\gamma)+e^{-e^\gamma}$. This is our step 3.

**Difference.** Both allow any source and any distortion. Our loss is not a sum over independent blocks. Steps 1 and 2 repair that.

**A shorter step 3** (**Paper**, checked by another AI agent, and now used in the note). Keep steps 1 and 2.

1. Apply Theorem 1 of Li and El Gamal to each pair $(X_j,P_j)$, with independent $Z_j$. The mean loss does not change.
2. Given $Z_j$, encode $P_j$ by a prefix code with at most $\log_2A+O(1)$ bits and mean at most $H(P_j|Z_j)+2$. The mean information per block is $O(T)$, so the excess over all blocks is $O(n^{1/3}\log T/T)$.
3. The lengths are bounded and independent, so by Chebyshev their sum rarely exceeds its mean by $\varepsilon n^{1/3}$. Then use the fixed partition.
4. Fix the best value of $Z$. By Kraft's inequality the words of at most $B$ bits form a list of at most $2^B$ partitions.

This avoids information densities and the variance of the loss.

**Searched.** One-shot coding, channel simulation, sources with memory, rational inattention, generalization bounds. 

**Read afterwards by another agent.** Gray's book ([2011](https://doi.org/10.1007/978-1-4419-7970-4)), section 12.6, Theorem 12.4, p. 319, after Mackenthun and Pursley: for a stationary ergodic source and a subadditive distortion, lists do as well as descriptions. The loss of the local model is subadditive up to a bounded cost at each junction. So by our reading the theorem covers the local model. For a density that is not enough, since the source changes along $[0,1]$.

**Proposed.** "For independent blocks this is Shannon's theorem. It also follows from the strong functional representation lemma of Li and El Gamal (2018, Theorem 1). We add the reduction of histograms to blocks."

## 2. The factor four

**Closest.**

* **Watanabe** ([arXiv:1001.2957](https://arxiv.org/abs/1001.2957)), section 5, (34)–(39), pp. 8–9: a smooth one-parameter model whose loss is flat to fourth order. The Gibbs estimate has mean loss $L_0+\frac Q2n^{-2/3}$ and mean training loss $L_0-\frac{3Q}2n^{-2/3}$, at every temperature. So **gap over excess is four, at the rate $n^{-2/3}$, without any cut.** He does not state the ratio or a general law.
  I checked the minimizer directly: it minimizes $\frac12a^4-a\xi n^{-1/2}$, so the excess is $\frac12a^4$ and the gap $2a^4$.
* **Pimentel** ([arXiv:1207.4469](https://arxiv.org/abs/1207.4469)), Theorem 3, p. 3: $\mathbb EZ^2=\frac13\mathbb EM$ for Brownian motion minus a parabola, by differentiating $\mathbb EM$ in the size of the parabola.
* **Hansen and Sokol** ([arXiv:1402.2997](https://arxiv.org/abs/1402.2997)), (10), p. 6: for any closed $K\subset\mathbb R^n$ the fit is a subgradient of the convex function $\rho(y)=\sup_{x\in K}(y^Tx-\frac12\|x\|^2)$. Our least score is $-2\rho(Y)$, so $\Delta=-\sigma V'$ is the chain rule. I saw no derivative in $\sigma$ there, but did not read it all.
* **Arlot's survey** ([arXiv:1901.07277](https://arxiv.org/abs/1901.07277)), pp. 26 and 70: the ratio of optimal to minimal penalty may differ from 2.

**Difference.** Proposition 1 covers every set $K$ and every $a>1$, in white noise. With a two-line proof it is an observation, not a theorem. Theorem 6.3, for samples and several cuts, was not found.

**Searched.** Degrees of freedom, slope heuristics, learning curves, location of maxima, disordered systems. Seung, Sompolinsky and Tishby ([1992](https://doi.org/10.1103/PhysRevA.45.6056)) was read afterwards, in section III and section VII C and D. For smooth models at temperature zero the two errors lie symmetrically around their limit, (3.15), which is the factor two. They discuss other exponents, (7.3), but give no ratio there.

**Proposed.** "For one cut the identity is due to Groeneboom (2011) and Janson (2013), and Pimentel (2014) proves it by a derivative like ours. Watanabe (2010, section 5) has a smooth model with rate $n^{-2/3}$ in which the gap is also four times the excess. We have not found the general formula."

## 3. The rate

**Closest.**

* **Koo and Lee** ([arXiv:math/0609382](https://arxiv.org/abs/math/0609382)), Theorem 4, p. 20, after Hero, Costa and Ma: for Euclidean functionals, such as tours through random points, and Hölder densities of order $\beta\le1$, a bound for $|n^{-(d-p)/d}\,\mathbb EL-\alpha\int f^{(d-p)/d}|$. In $d=1$ it is $O(n^{-\beta(1-p)/(\beta+1)})$. The proof uses blocks, like ours. These functionals depend only on the points. Our loss also contains $f$.
* **Kulikov and Lopuhaä** ([arXiv:math/0602244](https://arxiv.org/abs/math/0602244)), Theorem 1.1, p. 3, and Lemma 2.1, p. 5, and **Durot** ([arXiv:0708.2219](https://arxiv.org/abs/0708.2219)), Theorem 2, p. 4: for monotone fits $n^{1/6}(n^{2/3}\!\int(\hat f-f)^2-GJ)$ has a centred normal limit. So centring at the constant costs $o(n^{-1/6})$.

**What this means.** Our bound just misses what such a limit law for $L_*$ would need. Their proofs use the inverse process, which free partitions lack, so they do not improve Proposition 3. The obstacle is still [short bins](views-referee.md#what-limits-the-exponent).

**Searched.** Subadditive functionals, limiting shapes, Potts energies, variable-width histograms. Abstract only: Alexander (1997), Yukich (1998).

**Proposed.** "Rates for such limits are known for Euclidean functionals (Koo and Lee, Theorem 4). For the Grenander estimator the centring error is $o(n^{-1/6})$ (Kulikov and Lopuhaä 2005, Durot 2007). We found none for the best partition."
