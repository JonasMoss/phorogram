# Random candidate cuts: from the Brownian model to samples

*By an AI agent. Proofs on paper and a [simulation](../sim/candidates/samples.cpp). It builds on Theorems 1 and 2 of [the note on the Brownian model](random-candidates.md), not on Theorem 3 or the greedy drafts. A referee, also an AI agent, found the statements correct and two small gaps, in section 3 and in Lemma 3. They are repaired here; the repairs have not been refereed. No human has checked the note, and only Theorem B for equal bins, Theorem C and Proposition D are in Lean.*

$X_1,\dots,X_n$ are independent draws from a density $f\in H^1[0,1]$, and $m=n^{1/3}$. At each bin there are $M$ fresh uniform candidate cuts, independent of the sample, with $1\le M<\infty$ fixed. The tree may use $f$, the heights are empirical, and $L$ is the integrated squared error. $C_M^{\rm opt}$ and $C_M^{\rm gr}$ are the constants of the Brownian model. Put
$$J=\int_0^1(f|f'|)^{2/3}dx.$$

**Theorem A (best tree).** Let $L^{\rm opt}$ be the infimum of $L$ over the finite trees that use the candidates. For every density $f\in H^1[0,1]$, $m^2L^{\rm opt}\to C_M^{\rm opt}J$ in $L^1$. For every $\varepsilon>0$ there is $c>0$ with $\Pr(m^2L^{\rm opt}<C_M^{\rm opt}J-\varepsilon)\le e^{-cm}$ for large $n$.

**Theorem B (greedy from equal bins).** Start from equal bins of width at most $A/m$ and at least $A/(2m)$, and split each greedily. For every density $f\in H^1[0,1]$
$$\lim_{A\to\infty}\limsup_{n\to\infty}\bigl|m^2E\,L-C_M^{\rm gr}J\bigr|=0.$$
So there are $A_n\to\infty$, depending on $f$, for which $m^2E\,L\to C_M^{\rm gr}J$.

**Lean.** For $k$ equal starting bins this is [`random_cuts_uniform`](../lean/RandomCuts/Starting.lean), and the last sentence is [`random_cuts_samples`](../lean/RandomCuts/Starting.lean). Starting bins of different lengths are not covered. The proof is that of section 2, with one change. Instead of a coupling it uses the central limit theorem for the counts at the finitely many places that a fixed number of rounds can reach. Later rounds gain at most the bias that is left, and that is small because the longest bin shrinks to zero.

**Theorem C (greedy from one bin, linear density).** If $f$ is linear and not constant, greedy splitting from the single bin $[0,1]$ has $m^2E\,L\to C_M^{\rm gr}J$.

**Lean.** Theorem C is [`one_bin_linear`](../lean/OneBin/Main.lean). The proof there is [shorter](random-candidates-monotone.md#7-a-shorter-proof-for-linear-densities) than the one in section 3.

**Proposition D.** Theorem C is false for some densities in $H^1[0,1]$, for every $M$. Let $f=1$ on $[\frac14,\frac34]$ and $f=1+h$ outside, where $h\ge-1$ is smooth on the outer quarters, vanishes at $\frac14$ and $\frac34$, is not zero, and has integral zero over each of the outer quarters. Then greedy splitting from one bin stops at once with probability at least $2^{-M}$, and $m^2E\,L\to\infty$.

*Proof of D.* $\int_0^p(f-1)=0$ for every $p$ in the middle half. With probability $2^{-M}$ all candidates are there. Then no cut lowers the bias at all, and each cut raises the noise term or leaves it. So greedy splitting stops with one bin, and $L\ge\|f-1\|^2$. $\square$

**Lean.** Proposition D is [`flat_middle_sticks`](../lean/Greedy/Candidates.lean). There $f$ only has to be continuous, equal to 1 on the middle half and not everywhere, with mass $\frac14$ on each outer quarter. The mean loss is a lower integral, so no measurability is claimed. The density of section 6 is [checked](../lean/Greedy/CandidatesCheck.lean) as an example.

The best tree does not have this problem, because it can take a useless cut now for the sake of later ones.

## 1. Local coordinates

Near $x$ use $t=m(y-x)$, and measure loss as $m^3L$. A bin $I$ of length $|I|$ in $t$ costs
$$c(I)=m^3\int_I(f-\bar f_I)^2dy+\frac{Z(I)^2}{|I|},\qquad Z(I)=\frac{N(I)-nF(I)}m,\tag{1}$$
where $N(I)$ is the count, $F(I)=\int_If$ and $\bar f_I$ is the mean of $f$. Since $EZ(I)^2\le n F(I)/m^2$,
$$E\,Z(I)^2/|I|\le\bar f_I,\qquad m^3\int_I(f-\bar f_I)^2dy\le|I|^3\,\mathrm{avg}_I(f'^2).\tag{2}$$

Let $f(x)=v>0$ and let $x$ be a Lebesgue point of $f'^2$ and $f'$ with $f'(x)=b$. On a fixed window in $t$, $m(f-v)$ converges uniformly to $bt$ and $Z$ converges in law to a Brownian motion of variance rate $v$. If $b\ne0$ put $\lambda=(v/b^2)^{1/3}$. Changing the unit of length to $\lambda$ turns the limit into $v$ times the unit model. A quantity with cost per length $G(l)$ in the unit model has the cost per length
$$g\,G(l/\lambda),\qquad g=v/\lambda=(v|b|)^{2/3},\tag{3}$$
in local coordinates.

**Lemma 1 (continuity).** Fix a bounded interval in $t$. In the local limit the least cost $K$ over trees and the final cost of greedy splitting converge in law, jointly with the candidates.

*Proof.* *Least cost.* Let $K^{(D)}$ be the infimum over trees of depth at most $D$. Pruning a tree at depth $D$ lowers its noise term, by Cauchy–Schwarz, since $(\sum z_i)^2/\sum l_i\le\sum z_i^2/l_i$. It raises the bias by at most the bias of the pruned bins. So $K\le K^{(D)}\le K+C\max|I|^2$ for *every* path, with the maximum over all words of depth $D$. The expected sum of $|I|^s$ over the words is at most $(2M/(s+1))^D$ times a constant, so the maximum tends to zero in probability as $D\to\infty$. $K^{(D)}$ is a minimum of finitely many continuous functions of the path. *Greedy.* In the limit greedy splitting stops after finitely many steps, by section 2 of the Brownian note. There are finitely many gains at each node, almost surely distinct and not zero. So each decision, and then the cost, is continuous at almost every limiting path. $\square$

The same holds if the sample size is Poisson with mean $n$. The processes on disjoint intervals are then independent.

## 2. Theorem B

**What Lean has** ([`random_cuts_samples`](../lean/RandomCuts/Starting.lean)). Start from $k_n$ equal bins. There is a sequence $a_n\to\infty$, depending on $f$ and $M$, such that the limit holds whenever $n^{1/3}/k_n\to\infty$ and $n^{1/3}/k_n\le a_n$ from some $n$ on. [`random_cuts_uniform`](../lean/RandomCuts/Starting.lean) is the version that is uniform in $k$.

Fix $A$. Let $x$ be uniform on $[0,1]$ and let $I$ be the starting bin that contains it, of length $a\in[A/2,A]$. $m^2E\,L$ is the expectation of (final cost in $I$)$/|I|$. The final cost is at most $c(I)$, so by (2) this ratio has conditional mean at most
$$A^2\,\mathrm{avg}_I(f'^2)+2\bar f_I/A.$$
The averages converge in $L^1(dx)$, so they are uniformly integrable. Where $f'(x)=0$ or $f(x)=0$ (then also $f'(x)=0$ for almost every such $x$), the limit is at most $2f(x)/A$. At almost every other $x$, Lemma 1 and (3) give the limit $g\,G_M(a/\lambda)$. For the convergence of means at fixed $x$ use $c(I)/|I|$ as a dominating variable. It converges in law and in mean, since its expectation can be computed exactly. Therefore
$$\limsup_n\Bigl|m^2E\,L-\int_{ff'\ne0}g\,G_M(a_n/\lambda)\,dx\Bigr|\le\frac2A .$$
For $l\ge1$ $G_M(l)$ is bounded, and for $l<1$ it is at most $1+1/l$. As $g\lambda=f$, the integrand is at most $C(g+f/A)$, which is integrable. As $A\to\infty$, $G_M(a_n/\lambda)\to C_M^{\rm gr}$ at every point, uniformly in $a_n\in[A/2,A]$. Dominated convergence gives the theorem. $\square$

## 3. Theorem C

Let $f'=b\ne0$, and take $b=1$ after a change of units in $t$. The bias of a bin is exactly $|I|^3/12$ and the bias gain of a cut is $|I|^3pq/4$, as in the Brownian model. Compare greedy splitting with the rule that cuts at the candidate $p_*$ nearest the middle whatever the noise. For $|I|\ge1$ Lemma 1 of the Brownian note holds with a weaker exponent:

* Here the law of $Z_*$ depends on the candidates, but $E[Z_*^2\mid\text{candidates}]\le C$. With the gap $\delta$ of that lemma and $a=C|I|^{-3}$, Markov's inequality gives $\Pr(B\mid\text{candidates})\le\min(1,a/\delta)$. Since $\Pr(\delta\le x)\le C_Mx^{0.9}$, $\Pr(B)\le\int_0^1\Pr(\delta\le a/u)\,du\le10\,C_Ma^{0.9}=C_M|I|^{-2.7}$.
* On $B$ both rules cost at most $c(I)+Z_*^2$ afterwards. $E(Z(I)^2/|I|)^2\le C$ for $|I|\ge1$. For the cut, $E[Z_*^4\mid p_*]\le C(1+(m^2p_*q_*)^{-1})$, hence $E|Z_*|^3\le C_M$ by interpolation and integration over $p_*$. By Hölder the two rules differ in mean by at most $C_M(|I|^{0.3}+1)$.

Divided by $|I|$ this is at most $C_M|I|^{-0.7}$. Follow the comparison rule from $[0,1]$ along the branch of a uniform mark until the length in $t$ is at most $A$. The expected number of nodes with length in $[r,2r)$ is bounded, so the total error is $O(A^{-0.7})$, uniformly in $n$.

The intervals $I$ reached are independent of the sample. Given its length, $I$ contains the mark, and its place is asymptotically uniform. By renewal the length is $Ae^{-\eta}$ in the limit, where $\eta$ has the stationary overshoot law. Now argue as in section 2 with $c(I)$ as dominating variable. The mark and the length are asymptotically independent, because finitely many cuts fix the mark up to a small error and the overshoot forgets them. Both ends of a short interval are close to the mark, so $\Pr(|I|\le s)\le C_M(s/A)^2$, and $1/|I|$ is uniformly integrable. Intervals shorter than one contribute $O(1/A)$. The limit is $\int gE\,G_M(Ae^{-\eta}/\lambda)\,dx+O(A^{-0.7})$, and it tends to $C_M^{\rm gr}J$ as $A\to\infty$. $\square$

## 4. Theorem A, upper bound

Use only the first candidate at each node and cut, without looking at the data, until all lengths in $t$ are at most $r$. After that use the best tree. The bins $I$ reached are independent of the sample, and as in section 3 the bin of a uniform mark has length $re^{-\eta}$ in the limit, with $\eta$ exponential of rate 2. The least cost in $I$ is at most $c(I)$. By (2) and Lemma 1, as in section 2,
$$\limsup_nm^2E\,L^{\rm opt}\le\int_{ff'\ne0}g\,E\,V_M(re^{-\eta}/\lambda)\,dx+\frac{C}r .$$
Here $\Pr(|I|\le s)\le C_M(s/r)^2$ gives $E(1/|I|)\le C/r$ and uniform integrability. The averages $\mathrm{avg}_I(f'^2)$ converge to $f'(x)^2$ almost everywhere, and their integral over $x$ is always $\int f'^2$, so they converge in $L^1$ by Scheffé's lemma. As $r\to\infty$ the right side tends to $C_M^{\rm opt}J$. $\square$

## 5. Theorem A, lower bound

The number of trees is unbounded, so local limits alone do not give a lower bound. An exponential moment does. Write $C=C_M^{\rm opt}$.

**Lemma 2.** In the unit model $K(l)/l\to C$ in $L^1$ as $l\to\infty$, where $K(l)$ is the least cost on $[0,l]$.

*Proof.* Cut $[0,l]$ blindly with first candidates until all pieces are at most $s$. Then $K(l)\le\sum K(I_i)$, where the terms are independent given the pieces. The conditional variances sum to $O_s(l)$. The pieces longer than $\sqrt s$ add at most $(C+o_s(1))\,l$ to the conditional mean. The shorter ones have expected number $O(ls^{-3/2})$ and mean cost at most $C(1+\sqrt s)$ each, because $V_M$ is bounded on $[1,\infty)$ and $lV_M(l)$ is bounded for $l\le1$. So they add $O(l/s)$ in expectation. So $E(K(l)/l-C)^+\to0$. Since $E\,K(l)/l\to C$ by Theorem 2 of the Brownian note, also $E(C-K(l)/l)^+\to0$. $\square$

**A density that can be reached.** Let the sample size be Poisson. Fix $\varepsilon>0$ and $N$. For a radius $R$ let $b(x)$ be the mean of $f'$ on the window of radius $R$ in $t$ around $x$. Call $x$ *good* if the window is in $[0,1]$, $f(x)$ and $|b(x)|$ are in $[1/N,N]$, and $f$ differs on the window from a linear function by at most $\delta_0/m$. Let $w(x)=C(f(x)|b(x)|)^{2/3}$ at good points and $w=0$ elsewhere, so $w\le D=CN^{4/3}$, and
$$\nu(I)=\int_Iw\,dt .$$
As $n\to\infty$ with $R,N,\delta_0$ fixed, almost every $x$ with $\frac1N<f(x),|f'(x)|<N$ becomes good and $b(x)\to f'(x)$, so $\liminf\int_0^1w\,dx\ge C\int_{1/N<f,|f'|<N}(f|f'|)^{2/3}$.

**Lemma 3.** There are $r<R$, $\delta_0$, $\theta>0$, $0<k<1$ and $n_0$, depending on $\varepsilon,N,M$, such that for $n\ge n_0$ and every interval $I$ of length at least $r$ in $t$
$$E\,e^{-\theta K(I)}\le k\,e^{-\theta(\nu(I)-2\varepsilon|I|)}.\tag{4}$$

*Proof.* Let $k=1/(4M)$, choose $T$ with $e^{-\varepsilon T}\le k/4$, and put $\theta=T/r$, $R=\rho r$ with $\rho=8Me^{TD}$, so $\rho\ge2$. Only $r$ is still to be chosen.

*Lengths in $[r,R]$.* If $I$ has no good point then $\nu(I)=0$ and (4) holds, because $K\ge0$ and $e^{-2\theta\varepsilon r}=e^{-2\varepsilon T}\le k$. Suppose it has a good point $x$. Then $f$ is linear on $I$ with slope $b(x)$ up to $\delta_0/m$, and the slope at every other good point of $I$ is close to $b(x)$. So $w\le C(f(x)|b(x)|)^{2/3}+\varepsilon/2$ on $I$, for small $\delta_0$ and large $n$. By Lemma 2 and (3), and by Lemma 1 for $n\to\infty$ and $\delta_0\to0$, the probability of $K(I)<\nu(I)-\varepsilon|I|$ is as small as we like if $r$ is large and then $\delta_0$ is small and $n$ large. This is uniform over the position of $I$, $|I|\in[r,R]$ and $f(x),|b(x)|\in[1/N,N]$: otherwise take a sequence of points, slopes and intervals for which it fails, and a convergent subsequence. Lemma 1 was stated at a fixed Lebesgue point, and there the bias of the pruned bins was bounded with $f'^2$. At a good point use instead that $f$ is a line up to $\delta_0/m$, so the bias of a bin $H$ is at most twice that of the line plus $2\delta_0^2|H|$. The pruned bins then have total bias at most $C_NR\max|H|^2+2\delta_0^2R$, which is small for large depth and small $\delta_0$. The rest of that proof uses only the uniform convergence of $m(f-v)$ and of $Z$ in law. So
$$E\,e^{-\theta(K(I)-\nu(I)+2\varepsilon|I|)}\le e^{-\varepsilon T}+e^{\theta DR}\Pr(K(I)<\nu(I)-\varepsilon|I|)\le\tfrac k4+e^{TD\rho}\Pr(\cdot)\le k,$$
because $TD\rho$ does not depend on $r$.

*Longer intervals, stopping.* If $|I|\ge R$ then $c(I)\ge\nu(I)$. Take a maximal set of good points in $I$ with distances at least $2R$, and let there be $q$ of them. Then $\nu(I)\le4RDq$. The windows around them are disjoint. Each meets $I$ in an interval of length at least $R/2$, on which $f$ is close to a line with slope at least $1/N$. So the bias of $I$ is at least $cqR^3/N^2$, which is at least $\nu(I)$ if $r$ is large.

*Longer intervals, induction.* Prove (4) for $K^{(D')}$, trees of depth at most $D'$, by induction on $D'$, and let $D'\to\infty$. For lengths in $[r,R]$ it is proved, since $K^{(D')}\ge K$. For $D'=0$ use the last paragraph. For $|I|>R$ a tree stops or uses one of $M$ candidates, so
$$E\,e^{-\theta K^{(D'+1)}(I)}\le E\,e^{-\theta c(I)}+M\,E_p\bigl[E\,e^{-\theta K^{(D')}(I_1)}\,E\,e^{-\theta K^{(D')}(I_2)}\bigr].$$
The two pieces are independent given the cut, because the counts are Poisson and the candidates are fresh. Write $\nu^*(I)=\nu(I)-2\varepsilon|I|$, which is additive. The first term is at most $e^{-\theta\nu(I)}\le e^{-2\varepsilon T\rho}e^{-\theta\nu^*(I)}\le\frac k4e^{-\theta\nu^*(I)}$. If both pieces are at least $r$, the product is at most $k^2e^{-\theta\nu^*(I)}$. If one is shorter, which has probability at most $2r/R$, bound its factor by one. The product is then at most $ke^{\theta Dr}e^{-\theta\nu^*(I)}=ke^{TD}e^{-\theta\nu^*(I)}$. Together
$$\frac k4+Mk^2+\frac{2M}{\rho}ke^{TD}=\frac k4+\frac k4+\frac k4\le k.\qquad\square$$

**End of the proof.** Apply (4) to $[0,1]$, of length $m$ in $t$, where $K=m\cdot m^2L^{\rm opt}$. By Markov's inequality
$$\Pr\Bigl(m^2L^{\rm opt}<\int_0^1w\,dx-3\varepsilon\Bigr)\le e^{-\theta\varepsilon m}$$
for a Poisson sample size. Given that this size is $n$, the sample is the original one, and that has probability at least $c/\sqrt n$. So for the original sample the probability is at most $C\sqrt n\,e^{-\theta\varepsilon m}$. ($Z$ in (1) is centred at $nF$ in both cases.) Letting $N\to\infty$ and $\varepsilon\to0$ gives the exponential bound of Theorem A. Together with the upper bound for the mean this gives convergence in $L^1$, as in Lemma 2. $\square$

If the samples for different $n$ are on one probability space, the exponential bound and Borel–Cantelli give $\liminf m^2L^{\rm opt}\ge C_M^{\rm opt}J$ almost surely.

## 6. Numbers

Scaled loss $n^{2/3}E\,L$ of greedy splitting, against the limit $C_M^{\rm gr}J$ ([all runs](../sim/candidates/samples.csv)).

**Linear density $f=\frac12+x$, one bin** (Theorem C):

| $M$ | $n=10^3$ | $3\cdot10^4$ | $10^6$ | limit |
|--:|--:|--:|--:|--:|
| 2 | 0.611 | 0.686 (0.004) | 0.697 (0.012) | 0.716 |
| 4 | 0.470 | 0.543 (0.003) | 0.561 (0.009) | 0.577 |
| 16 | 0.311 | 0.383 (0.003) | 0.406 (0.009) | 0.415 |

**A density as in Proposition D**, $1+\sin8\pi x$ on the outer quarters and 1 between:

| $M$ | start | $n=10^3$ | $3\cdot10^4$ | $10^6$ | limit |
|--:|:--|--:|--:|--:|--:|
| 2 | one bin | 13.1 | 95 (5) | | $\infty$ |
| 2 | 4, 8, 32 equal bins | 2.93 | 2.60 (0.08) | 2.26 (0.06) | 2.09 |
| 4 | one bin | 5.9 | 30 (3) | | $\infty$ |
| 4 | 4, 8, 32 equal bins | 1.83 | 1.80 (0.02) | 1.88 (0.04) | 1.69 |

From one bin about 0.30 and 0.08 of the samples end with a single bin at $n=3\cdot10^4$, against the bounds $2^{-M}=0.25$ and $0.06$. With 32 starting bins 16 lie in the flat half, where each costs about $1/m$. That adds 0.16 at $n=10^6$, which explains most of the distance to the limit there. This cost is the $2f/A$ of section 2.

**Open.** [Theorem E](random-candidates-monotone.md) extends Theorem C to monotone densities with slope bounded away from zero, and [Theorem F](random-candidates-bumps.md) to generic smooth densities with finitely many critical points when $M\ge2$. For which other densities greedy splitting from one bin has the same limit is open. By Proposition D not for all, and by Theorem F it fails for $M=1$ whenever a smooth density has a nondegenerate critical point inside.
