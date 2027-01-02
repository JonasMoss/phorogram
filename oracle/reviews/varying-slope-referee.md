# Referee report: the excess of a pilot whose slope error varies

*By an AI agent that did not write the proofs. No human has read this. The report covers section 1, Lemmas 1 to 6, Theorem 1, Corollaries 2 and 3 and the arithmetic of section 6 of [varying-slope.md](../explore/varying-slope.md), and Theorem 4 of [few-cuts.md](../explore/few-cuts.md). [Q] is [quadratic-bound.md](../explore/quadratic-bound.md).*

## Verdict

**All the statements are true as stated, with the exponents $\frac56-\varepsilon$, $\frac53-\varepsilon$ and $\frac56+o(1)$, and the proofs show them.** I found no gap in a proof that needs a new idea. Some steps were too short, and I added the missing sentences. One remark outside the proofs was misleading, and it is corrected. The status stays **Paper**. I did not check the literature, the plans in sections 6 and 9, or the author's simulations.

## What was wrong

**Section 9, last sentence.** The note said that any exponent below $\frac12$ in Lemma 2 would raise $\frac56$. That is true but empty. With an exponent $a<\frac12$, Lemma 3 would give the price $\omega^{1-a/3}$ at $e=0$, which is below the proved lower bound $c_s\omega^{5/6+s}$ (Theorem 2 of few-cuts.md). So Lemmas 2 and 3 are sharp up to $\varepsilon$, and a proof of $\eta^2$ must avoid the price of the penalty. For the same reason the mean number of bins per length is not bounded with all edges. The note had this as "probably".

## What was only unclear, and is now in the note

1. **Section 1.** The list of changes was right but short. I wrote the proofs out, see below. The note now gives the fall of $B+2B_e$ in Lemma 2, the second comparison, and why common cuts still decouple.
2. **Lemma 2.** The set $Z$ may depend on the path, because the union runs over cells and levels that are fixed in advance.
3. **Lemma 5.** The moments of $a_{P'}$: this partition is best for $e'$ and not for $e$, which costs $\|d-d'\|$.
4. **Lemma 6.** The ends of blocks, $w$ and $T'$ must lie on one sequence of meshes, while [Q] has its bound first for almost every $T$. The bound holds for every $T$, since $V_T$ is concave in $q$ and continuous in $T$. So rational multiples of $T$ and the meshes $T/j!$ do. The case of a single block was missing. There the lemma is the bound of [Q] itself.

## [Q] with a penalty and a varying slope

**Two bounds.** For a refinement $R$ of $P$ the change of $B_e$ is a sum of covariances of $H_RD$ and $H_Ru$. As $\eta u\pm D$ is nondecreasing, so is its projection on $R$. Hence the change is at most $\eta$ times the fall of $B$. Partial integration gives $M_e=-\int e(W-L_P)$, as $\int_I(D-\bar D)\,dL_P=0$.

**Lemma 2.** Cutting a bin of length $h\ge1$ into four gains at least $(1-\frac12)\,0.077h^3$. It costs at most $19O^2/h+\frac12hO+3\omega_0$. So $O\ge h^2/100$ as before. With $\kappa\in[1,2]$ the extra term $(\kappa-1)G$ falls too, and the penalty costs at most $6\omega_0$.

**Lemma 4, the forced cut.** The event and its probability depend only on $W$.

* *First comparison.* $B+2B_e$ lies between $(1-2\eta)B$ and $(1+2\eta)B$ in each bin. The term $2M_e$ changes by at most $2\eta\int|L_P-L_{P'}|$, which is at most $\upsilon(1+X^3+Y^3+N_P)$ by the same bound on $D$. At most five new cuts cost $5\omega_0$. All this goes into $\upsilon$, if $\eta_0$ and $\omega_0$ are small against $h^2$. So again $N_P\le3h^2$.
* *Second comparison.* The number of cuts does not grow. Compare both partitions with the one that has the cuts of both. Then $B+2B_e$ rises by at most $K(|n_1|+|n_k|)\le K(v_1+v_k)/\Lambda$, and the constant is still about $0.4$ for small $\eta$. The lines $L_P$ and $L_{P'}$ differ by at most $K(v_1+v_k)$ on the two outer bins. Between $n_1$ and $n_k$ they are at most $2h$, on a length of at most $(v_1+v_k)/\Lambda$. So $2M_e$ costs $K\eta_0(v_1+v_k)$, and the gain $0.35h(v_1+v_k)$ wins.

**Lemma 3.** The score, with its penalty, is a sum over bins. So between common cuts both partitions solve the same problem, whatever $e$ is there.

**Theorem 1, parts 1 and 2.** These are used only for constant slopes. Drift and scale keep $|P|$, so the same $\omega$ stands on both sides of the identities. A constant drift still changes no score difference. **All holds.**

## The lemmas

**Lemma 1.** I rederived the formula for $N^e(P';\mathcal T\xi)-N^e(P;\mathcal T\xi)$, the margin $\theta(1-\theta)\|a-a'\|^2$ and the constant $\frac15$, which is $0.222$ at $\theta=\frac12$. On a mesh $\xi$ stands for a Gaussian vector, and $\mathcal T$ acts on it alone. At a point of the image of $\{P^\kappa=P\}$ the partition $P$ is best for $N^e+G$, and the best one is almost surely unique. So the images are disjoint up to null sets. $\mathcal T$ is injective on each set. Its determinant is $(1-\theta)^{|P|}$, since the range of $H_P$ has dimension $|P|$. The exponent is at least $\theta(\frac34\|a\|^2-\|d\|\|a\|)\ge-\theta\|d\|^2/3$. The bound follows from $(1-\theta)^n\ge1-\theta n$. $G$ may contain the penalty, as Lemma 5 needs. In fact $\frac\theta5$ can be $\theta$: with $q=\|a-H_{P'}a\|^2$ the new heights differ by $\|a-a'\|^2-(2\theta-\theta^2)q$ in square, and the gain is at least $\theta\|a-a'\|^2-\theta^2q$.

**Lemma 2.** Merging gives $|a_I-a_J|\le\sqrt\kappa\,(m_J-m_I)$, and the penalty only helps. The means increase, so this sums over neighbours, and all heights in the window are within $K\ell$ of each other. Two cuts at distance at least $\ell/3$ fix the level. So the constant is $K(\ell+\Omega)$. The scales satisfy $\lambda^2r_{j+1}=(\lambda^2r_j)^2$ with $\lambda^2r_0\le\frac14$, which gives $\log_2\log$ steps. The count in one cell has a geometric tail by restarting at the ends of subcells. The product of the factors is $\lambda^4(r_0/r)^{1/2}(K\log\frac4r)^J$.

**Lemma 3.** A long bin between two cells with cuts stays as it is. New bins arise only between the first and the last cut of one cell. They lie inside the cell, and there $G\le\frac{81}{64}\cdot\frac{r^3}{12}$. So the price is $K(\omega+r^3)n(r)+K\omega$.

**Lemma 4.** The identity for the difference holds because $u+\xi=g+(\xi-d)$. In (2), $\frac43g'\ge\frac76\ge1$. In (3), $b\ge0.095\,th^2$, and $2s\cdot\frac43\le\frac13$ leaves $\frac23$. In the exchange $P$ is best for $S_e$ itself, so $s=0$. In the last step the fall of $G$ is at most $\frac{81}{64}h^2(t_1+t_2)$, and the note allows $2$.

**Lemma 5.** Lemma 1 gives the margin against all rivals at once, so $P'$ may depend on the noise. $\Pr(\Theta<\theta)\le\theta k$ holds for each $\theta\le\frac12$, which gives the logarithm.

**Theorem 1.** I recomputed every exponent of step 3. Each product is at most $K(\eta\sigma)^{5/6}$ when $\sigma\le2\eta\le1$. The blocks have the margin $L$ on each side that is not an end of $[0,T]$. On the bad event the moments of the bins at $J$ are bounded, so the error is $L^Ke^{-c\sqrt L}$ per block. The order of limits is right: $\omega$, $L$ and the blocks are fixed, then $\delta\to0$, and $T'\to\infty$ last. In (4) Fatou's lemma for bounded functions is enough. At an end, $T'\ge|J|+2L\ge2|J|$ leaves room for both copies.

**Corollaries 2 and 3** follow.

**Theorem 4 of few-cuts.md.** With $e=0$, $\kappa=1$ and no penalty in Lemma 2, $N+G$ is $F$, and $|P|$ is the number of inner knots plus one. Lemma 3 is uniform in the mesh. Let the mesh tend to zero, divide by $T$ and let $T\to\infty$. This gives the upper half. The lower half was refereed before.

**Section 6.** The values of $\eta$ and $\sigma$ are right up to logarithms, and $\sigma\le\eta$. The condition is $10\beta^2-2\beta-26>0$, so $\beta>1.7155$. At $\beta=2$ the term is $n^{-4/9}$.

## Numerical checks

[Program](varying-slope-referee.py), half a minute, **Simulation**.

* Identity (1) is exact to $10^{-13}$ in 2000 cases. The bounds for $B_e$ and $M_e$ are nearly attained (ratios $0.999$ and $0.945$) and never exceeded.
* Lemma 1 with all 256 partitions of a mesh with nine cells, $\theta=0.02,0.1,0.3,0.5$: the images have probability $0.951,0.768,0.383,0.145$. The formula gives $0.952,0.761,0.385,0.145$. The errors are below $0.006$. The margin on the images was never below $\theta\|a_{P'}-a_{P_0}\|^2$.
* Lemma 4 in 1495 pairs with rough $e,e'$ and penalties up to $0.01$: (2) has ratio at most $1.13$ (allowed $1.33$), (3) at most $0.82$ of its bound. The lemma holds with $K=0.44$ there.
* The forced cut, with random signs in $e$ and a penalty: 300 of 300.

The power $-\frac12$ in Lemma 2 cannot be seen on meshes that I can reach. At $r=2^{-9}$ the count hardly grows.
