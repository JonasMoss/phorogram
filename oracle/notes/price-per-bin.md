# Penalties on the number of bins, and the one by Rozenholc, Mildenberger and Gather

*By an AI agent. Proof on paper for the local model, not refereed. The section on samples is a heuristic and simulations. Nothing is in Lean, and no human has checked it.*

This continues [the note on least squares bins with an oracle for their number](least-squares-count.md) and uses its model, notation and lemmas. There $\delta$ is the least bin width in units of $n^{-1/3}(f/f'^2)^{1/3}$, and $\Lambda=2\log\frac1\delta$ is what one more bin can gain in fit from noise alone.

**In short.**

* With a fixed price $\lambda$ per bin the critical price is $\Lambda$. Above it one gets the loss of the oracle, or a bit more. Just below it the loss is **three times** as large, at once. At $\frac\Lambda2$ and below it is of a larger order.
* The penalty of Rozenholc, Mildenberger and Gather (RMG) charges about $2\log\frac nD$ for a bin when there are $D$. With their least width $\frac1n$, this is the critical price to first order. So it is about the best price there is.
* Therefore their rule cannot reach the rate $n^{-2/3}$ if this heuristic is right, but no other choice of the number of bins can either. The factor $(\log n)^{2/3}$ belongs to the family of all partitions with their best fit, not to the penalty.
* BIC charges $\log n$, which is $\frac34$ of the critical price, and AIC charges 2. Both are too cheap.

## The theorem

For a price $\lambda$ let $\hat\pi_\lambda$ have the best least squares fit minus $\lambda$ per bin, among all partitions of $[0,L]$ into bins of length at least $\delta$. Prices are in units of $\chi^2$: twice the price on the scale of the log likelihood. So AIC is $\lambda=2$. Let $\kappa=\frac{6^{2/3}}{12}$, so that $\kappa\Lambda^{2/3}$ is the cost with an oracle for the number of bins.

**Theorem.** *Let $\lambda=\rho\Lambda$ with $\rho>0$ fixed. First $L\to\infty$, then $\delta\to0$. The cost of $\hat\pi_\lambda$ per length, divided by $\kappa\Lambda^{2/3}$, tends in probability to*
$$\rho^{2/3}\ \text{ for }\rho>1,\qquad (2\rho-1)^{2/3}+\frac2{(2\rho-1)^{1/3}}\ \text{ for }\tfrac12<\rho<1,\qquad \infty\ \text{ for }\rho\le\tfrac12 .$$

The limit from below at $\rho=1$ is 3, and from above 1. For $\rho=\frac34$ it is $3.15$.

**In words.** For $\frac12<\rho<1$ a noise bin on its own does not pay: it needs two new cuts, so the price is $2\lambda>\Lambda$. But at a cut that is there already it needs only one more, and $\lambda<\Lambda$. So *every* real cut gets one noise bin and no more. The two together cost $2\lambda-\Lambda$, which makes real cuts cheaper, so there are more of them. The noise adds $\Lambda$ for each. Below $\frac12$ noise bins pay everywhere.

**Twice the minimal price.** The *slope heuristic* of Birgé and Massart says that the best penalty is twice the minimal one, the one below which the selected model explodes. Here the number of bins explodes at $\frac\Lambda2$, and the loss is least just above $\Lambda$. So the factor is exactly 2 in this model, to first order. For change points [Arlot's survey](https://arxiv.org/abs/1901.07277) conjectures a ratio in $(1,2]$ and calls a proof an open problem. It treats a different setting, with general signals and no least width, and this note does not settle it. But the reason for the factor is visible here: a noise bin on its own needs two cuts, and one next to a real cut needs only one more.

**What is known.** That a penalty of order $D\log\frac nD$ is needed for all partitions, and that $2D\log\frac nD$ should be about right, is in the literature (Birgé and Massart 2007, Durot, Lebarbier and Tocquet 2009 and Abramovich et al. 2006, as quoted in the survey). I have found neither the constant of the loss nor the factor 3, but have only searched a little.

## Proof

**Lemma 4 (noise and its places).** *For a bin of length $|I|\in[h,2h)$, $h=2^j\delta$, let $\theta_I=\min(1,\log^+\frac1h/\log\frac1\delta)\in[0,1]$. So $\theta=1$ for the shortest bins and 0 from length 2 on. For a partition with $m$ bins $I_1,\dots,I_m$ from left to right let*
$$U=\sum_{i=1}^m(\theta_{I_i}-\theta_{I_{i-1}})_+,\qquad\theta_{I_0}=0 .$$
*For every $e\in(0,\frac14)$ and small $\delta$, with probability tending to one as $L\to\infty$, all allowed partitions have*
$$(1-e)N(\pi)\le\Lambda U+e\Lambda m+CL .$$

So noise is paid for by going from long bins to short ones. Two adjacent shortest bins have $U=1$, and gain only $\Lambda$ together.

*Proof.* Let $h_i$ be the scales, and $p_i=\min(h_i,h_{i+1},1)$. Move the $i$-th cut to the nearest point of a mesh of width $p_i\Lambda^{-4}$. Call a cell of a mesh bad if $W$ varies in it by more than $(C_0\Lambda)^{1/2}$ times the root of its width. If the cells at both ends of $I$ are not bad, $\eta_I$ changes by at most $C\Lambda^{-3/2}+\Lambda^{-3}|\eta_I|$, so $\eta_I^2\le(1+\frac e4)\tilde\eta_I^2+1/\Lambda$ for small $\delta$. For large $C_0$ a cell is bad with probability at most $\delta^{10}$. The $\eta_I^2$ of all bins with a bad cell are at most a sum over the cells $Q$ of Lemma 1 of $M_Q^2$ on the event that one of the at most $C\Lambda^4h/p$ cells nearby is bad, over all $p$. By Cauchy and Schwarz its mean is at most $L\delta^2$, and it is close to its mean as in Lemma 1. So it is enough to treat the moved partitions, with $\frac e2$ for $e$.

Their bins are disjoint, so the $\tilde\eta_I$ are independent for a fixed partition, and $E\exp(\frac{1-e}2\tilde\eta_I^2)=e^{-1/2}$. Given the cut to the left of bin $i$, and $h_i,h_{i+1}$, there are at most
$$C\Lambda^4\frac{h_i}{p_i}\le C\Lambda^4\max(1,h_i)\,\delta^{-(\theta_{i+1}-\theta_i)_+}$$
places for the cut to its right. Since $\sum h_i\le L$ and $\delta^{-U}=e^{\Lambda U/2}$,
$$E\sum_{\text{moved }\pi}\exp\Bigl(\tfrac12\bigl[(1-e)N-\Lambda U-e\Lambda m\bigr]-L\Bigr)\le\sum_{m\ge1}\Bigl(\delta^{e}\,C\Lambda^4\sum_h\max(1,h)e^{-h}\Bigr)^m .$$
The sum over the scales $h$ is at most $C\Lambda$, so the right side is at most 1 for small $\delta$. By Markov's inequality all exponents are below $L$ with probability at least $1-e^{-L}$. $\square$

**Lower bound for the criterion.** Let $\pi$ have $k$ bins longer than $\sigma=\Lambda^{-10}$. They have $\theta\le e$ for small $\delta$. They separate runs of $r_0,\dots,r_k\ge0$ shorter bins. In a run of $r$ bins the upward steps, including the one into it, sum to at most $\lceil\frac r2\rceil$, since two steps up have a step down between them. So $U\le\sum_i\lceil\frac{r_i}2\rceil+e(k+1)$. With Lemma 4, and Lemma 1(2) for $X$,
$$A(\pi)+\lambda m\ \ge\ (1-e)B(\pi)+\lambda k+\sum_{i=0}^k\psi(r_i)-Ce\Lambda(m+1)-(Ce\Lambda^{2/3}+C)L,\qquad\psi(r)=\lambda r-\Lambda\bigl\lceil\tfrac r2\bigr\rceil .\tag{4}$$
Here $\psi(0)=0$, $\psi(1)=\lambda-\Lambda$, and $\psi(r+2)=\psi(r)+2\lambda-\Lambda$.

**The case $\rho>\frac12$.** Now $\psi$ increases by $(2\rho-1)\Lambda>0$ with every two more bins, so its minimum is $\min(0,\lambda-\Lambda)$. Let $\tau=\rho$ if $\rho>1$ and $\tau=2\rho-1$ if $\rho<1$. In normalized units, with $u=k\Lambda^{1/3}/L$, (4) and Lemma 2 give
$$A(\hat\pi)+\lambda m\ge g_\tau(u)-O(e),\qquad g_\tau(u)=\frac1{12u^2}+\tau u .$$
(The criterion is at most a constant, so (4) also bounds $m$ by $CL\Lambda^{-1/3}$, and the error terms are small.) The minimum of $g_\tau$ is attained in the limit: by equal bins if $\rho>1$, and by Lemma 3 with one noise bin at every cut if $\rho<1$. So all inequalities are equalities up to $o(1)$. Therefore $u\to(6\tau)^{-1/3}$, the normalized $B(\hat\pi)\to\frac{(6\tau)^{2/3}}{12}=\kappa\tau^{2/3}$, and all but $o(k)$ of the runs have the $r$ that minimizes $\psi$. The other runs have $o(k)$ bins in total.

* If $\rho>1$, then $r=0$, so $m=k+o(k)$. The noise is $N=B+\lambda m-(A+\lambda m)+o(1)$, that is $\frac{(6\tau)^{2/3}}{12}+\rho u-g_\rho(u)=o(1)$.
* If $\rho<1$, then $r=1$, so $m=2k+o(k)$, and the same formula gives $N\to2\rho u-(2\rho-1)u=u=(6\tau)^{-1/3}=2\kappa\tau^{-1/3}$.

The sum is the claim.

**The case $\rho\le\frac12$.** Suppose that the normalized cost is at most $K$. Lemma 3 holds for $r=uL\Lambda^{-1/3}$ with any fixed $u$, so the minimum of the normalized criterion is at most $\frac1{12u^2}-(1-2\rho)u+o(1)$ for every $u$. If $\rho<\frac12$, this is below any constant $-V$. By (1) and Lemma 1(2) then $N\ge V-o(1)$, a contradiction. If $\rho=\frac12$, the minimum is at most $o(1)$. Since $\lambda m\le N+o(1)$ by (1), $m$ is at most $CK$ normalized. As $\psi\ge-\frac\Lambda2$ and $\lambda k=\frac\Lambda2k$, (4) gives $B\le o(1)$. By Lemma 2 then $k\to\infty$ (normalized), against the bound for $m$. $\square$

**At $\rho=1$** both $r=0$ and $r=1$ are optimal to first order. The limit is between 1 and 3 and depends on terms in $\lambda-\Lambda$ that the theorem does not see.

## The penalty of Rozenholc, Mildenberger and Gather

It is on the log likelihood, for $D$ bins (called penB in their R package [`histogram`](https://cran.r-project.org/package=histogram), the default there for irregular bins):
$$\log\binom{n-1}{D-1}+(D-1)+(\log D)^{5/2}.$$
Cuts are at observations and bins have at least $\frac1n$ of the range. In $\chi^2$ units one more bin costs about
$$\lambda_D=2\log\frac nD+2+5\,\frac{(\log D)^{3/2}}D .$$

**Heuristic.** A bin of the best length has about $\frac nD$ observations, so there are about $\frac nD$ places for a noise bin next to each cut. By Chernoff's bound for Poisson counts the likelihood gain of a fixed short bin exceeds $t$ with probability about $e^{-t/2}$, also if the bin expects only one observation. So $\Lambda\approx2\log\frac nD\approx\frac43\log n$, and $\lambda_D\sim\Lambda$. The first term of the penalty is exactly the critical price. In the theorem's terms

| penalty | $\lambda$ | $\rho$ |
|:--|:--|:--|
| AIC | 2 | 0 |
| BIC | $\log n$ | $\frac34$ |
| RMG | $\frac43\log n$ | 1 |

and the loss at $\rho=1$, without noise bins, would be $\frac13\bigl(\frac{\log n}n\bigr)^{2/3}\int(f|f'|)^{2/3}$.

*A warning.* For a noise bin that expects about one observation, the squared error is much more than its gain in likelihood, by a factor of order $\frac{\log n}{(\log\log n)^2}$. So in $L^2$ too low a price is even worse than in the theorem. On which side of 1 RMG ends up as $n\to\infty$ depends on terms of order $\log\log n$. I have not settled it. For all practical $n$ the terms $2+5(\log D)^{3/2}/D$ are large and keep it above.

## Samples

[Code](../sim/lscount/penalty.cpp), [output](../sim/lscount/penalty.csv). Maximum likelihood over all partitions with cuts at observations and bins of width at least $\frac1n$, exact for every price. The support $[0,1]$ is known. "Oracle over prices" takes, for each sample, the best of 16 prices from 2 to $4\log n$. "Package search" first picks 99 cuts greedily, as the R package does. My code gives the same bins as the package in 24 of 24 comparisons (12 samples, both searches, $n=150$ and 300). The loss is divided by $n^{-2/3}\int(f|f'|)^{2/3}$.

| | smooth, $n=10^3$ | smooth, $n=10^4$ | smooth, $n=10^5$ | spike, $n=10^3$ | spike, $n=10^4$ | spike, $n=10^5$ |
|:--|--:|--:|--:|--:|--:|--:|
| AIC | 43 | 201 | 937 | 11.01 (0.08) | 52 | 241 |
| BIC | 4.52 (0.13) | 5.38 (0.32) | 7.13 (0.42) | 2.22 (0.05) | 2.31 (0.11) | 2.87 (0.23) |
| **RMG** | 2.13 (0.04) | 2.52 (0.10) | 2.58 (0.14) | 1.99 (0.04) | 2.43 (0.10) | 2.77 (0.09) |
| RMG, package search | 2.14 (0.04) | 2.57 (0.10) | 2.74 (0.15) | 2.02 (0.04) | 2.49 (0.10) | 2.76 (0.12) |
| RMG, regular or irregular | 1.02 (0.02) | 1.01 (0.06) | 0.94 (0.06) | 2.02 (0.04) | 2.49 (0.10) | 2.76 (0.12) |
| oracle over prices | 1.65 (0.02) | 2.00 (0.07) | 2.58 (0.14) | 1.58 (0.03) | 1.79 (0.06) | 2.27 (0.12) |
| equal bins, Birgé and Rozenholc | 1.02 (0.02) | 1.01 (0.06) | 0.94 (0.06) | 5.63 (0.05) | 6.01 (0.21) | 5.57 (0.37) |
| equal bins, oracle | 0.55 (0.01) | 0.60 (0.03) | 0.63 (0.03) | 2.91 (0.02) | 3.07 (0.04) | 3.29 (0.06) |

Smooth is $f(x)=\frac12+x$. Spike is $f(x)=0.9+10e^{-100x}$. Standard errors in parentheses, from 400, 40 and 8 samples.

What I read from this:

1. **RMG chooses its number of bins well.** Its mean loss is at most 1.4 times that of the oracle over prices. For the smooth density BIC has more than twice its loss. For the spike the two are about equal, and AIC is useless for both.
2. **For the smooth density no price helps.** The oracle over prices has three to four times the loss of the best equal bins, and RMG has 2.1 to 2.7 times the loss of Birgé and Rozenholc's equal bins. Both ratios grow with $n$. The theory explains why: real cuts must beat the best noise bin, so the bins are too long.
3. **For the density with a small spike the order is reversed.** One width does not fit both parts, and RMG beats the equal bins, also those of the oracle.
4. The greedy search adds at most 6 percent to the loss.

5. **The combined rule**, the default in the R package, takes the regular or the irregular histogram, whichever has the larger penalized likelihood. In both examples it picks the better one. It is still one of the two for all of $[0,1]$: a density with a clear slope and a small spike should make it pay the logarithm on the slope to get the spike. I have not simulated one.

**Longer least widths.** With $n^{-1/2}$ for $\frac1n$, $\Lambda$ falls to $\frac13\log n$. For the smooth density the oracle over prices improves (from 2.00 to 1.73 at $n=10^4$), while RMG does not change, since its price still assumes $n$ places. For the spike the loss is much worse (4.9 against 1.8), since the spike has width 0.01. So a fixed least width is not a remedy.

## Open

Collected in [the issue](https://github.com/JonasMoss/phorogram/issues/12).
