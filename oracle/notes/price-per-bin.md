# Penalties on the number of bins, and the one by Rozenholc, Mildenberger and Gather

*By an AI agent. Proof on paper for the local model, refereed by a second AI agent ([report](../reviews/logarithm-referee.md)): the theorem is correct, but it does not say that a critical price is a good price, as this note claimed before. The referee also proved Proposition A below. I checked that proof. The section on samples is a heuristic and simulations. No human has checked it. For samples with a least width much larger than $\log n/n$ the theorem is now in Lean, see [Least width and price per bin](../entries/width-and-price.md).*

This continues [the note on least squares bins with an oracle for their number](least-squares-count.md) and uses its model, notation and lemmas. There $\delta$ is the least bin width in units of $n^{-1/3}(f/f'^2)^{1/3}$, and $\Lambda=2\log\frac1\delta$ is what one more bin can gain in fit from noise alone.

**In short.**

* With a fixed price $\lambda$ per bin the critical price is $\Lambda$. Above it one gets the loss of the oracle, or a bit more. Just below it the loss is **three times** as large, at once. At $\frac\Lambda2$ and below it is of a larger order.
* The penalty of Rozenholc, Mildenberger and Gather (RMG) charges about $2\log\frac nD$ for a bin when there are $D$. With their least width $\frac1n$, this is the critical price to first order. This does not decide between a factor 1 and a factor 3. In the local model such a price costs **three times** the best one in the limit (Proposition A). In simulations up to $n=10^5$ it is a good price.
* If the local model describes samples at the least width $\frac1n$, which is open (it does at larger widths, see [Least width and price per bin](../entries/width-and-price.md)), their rule cannot reach the rate $n^{-2/3}$, but no other choice of the number of bins can either. The factor $(\log n)^{2/3}$ would then belong to the family of all partitions with their best fit, if only their number of bins is chosen, and not to the penalty.
* BIC charges $\log n$, which is $\frac34$ of the critical price, and AIC charges 2. Both are too cheap.

## The theorem

For a price $\lambda$ let $\hat\pi_\lambda$ have the best least squares fit minus $\lambda$ per bin, among all partitions of $[0,L]$ into bins of length at least $\delta$. Prices are in units of $\chi^2$: twice the price on the scale of the log likelihood. So AIC is $\lambda=2$. Let $\kappa=\frac{6^{2/3}}{12}$, so that $\kappa\Lambda^{2/3}$ is the cost with an oracle for the number of bins.

**Theorem.** *Let $\lambda=\rho\Lambda$ with $\rho>0$ fixed. First $L\to\infty$, then $\delta\to0$. The cost of $\hat\pi_\lambda$ per length, divided by $\kappa\Lambda^{2/3}$, tends in probability to*
$$\rho^{2/3}\ \text{ for }\rho>1,\qquad (2\rho-1)^{2/3}+\frac2{(2\rho-1)^{1/3}}\ \text{ for }\tfrac12<\rho<1,\qquad \infty\ \text{ for }\rho\le\tfrac12 .$$

For $\rho>1$ the theorem is in Lean for the local model ([`local_above`](../lean/PriceSides/AboveLocal.lean)): for every $\epsilon>0$, all small $\delta$ and then all large $L$, every exact fit has a loss within $\epsilon\Lambda^{2/3}L$ of the limit, with probability at least $1-\epsilon$. The proof there is shorter. It does not use Lemma 4, only that noise is at most about $\Lambda$ for each short bin. The other two cases are proved here on paper only for the local model.

The limit from below at $\rho=1$ is 3, and from above 1. For $\rho=\frac34$ it is $3.15$.

**In words.** For $\frac12<\rho<1$ a noise bin on its own does not pay: it needs two new cuts, so the price is $2\lambda>\Lambda$. But at a cut that is there already it needs only one more, and $\lambda<\Lambda$. So *every* real cut gets one noise bin and no more. The two together cost $2\lambda-\Lambda$, which makes real cuts cheaper, so there are more of them. The noise adds $\Lambda$ for each. Below $\frac12$ noise bins pay everywhere.

**Twice the minimal price.** The *slope heuristic* of Birgé and Massart says that the best penalty is twice the minimal one, the one below which the selected model explodes. Here the number of bins, in units of $L\Lambda^{-1/3}$, tends to infinity as $\rho\downarrow\frac12$, and the loss is least just above $\Lambda$. So the factor is exactly 2 in this model, to first order. But as advice it fails: the loss jumps from 3 to 1 at this point, and by Proposition A the price $2\cdot\frac\Lambda2$ is on the bad side. The best price is higher by at least $(\frac53-o(1))\log\Lambda$. For finite $\delta$ there is also no jump of the number of bins at $\frac\Lambda2$: at $0.4\Lambda$ there are 7.5, 21 and 50 bins per unit of length for $\delta=2^{-8},2^{-12},2^{-16}$. The number of bins does jump at $\Lambda$, by a factor two ([section 3 of the entry](../entries/width-and-price.md#3-inside-the-window)). For change points [Arlot's survey](https://arxiv.org/abs/1901.07277) conjectures a ratio in $(1,2]$ and calls a proof an open problem. It treats a different setting, with general signals and no least width, and this note does not settle it. But the reason for the factor is visible here: a noise bin on its own needs two cuts, and one next to a real cut needs only one more.

**What is known.** See [Earlier work](../entries/width-and-price.md#earlier-work) in the entry. That the loss explodes below $\frac12\Lambda$ is known for regression (Sorba 2017). The constant of the loss and the factor 3 were not found.

## Proof

Below $\epsilon$ is a small parameter, and $e$ is Euler's number.

**Lemma 4 (noise and its places).** *For a bin of length $|I|\in[h,2h)$, $h=2^j\delta$, let $\theta_I=\min(1,\log^+\frac1h/\log\frac1\delta)\in[0,1]$. So $\theta=1$ for the shortest bins and 0 from length 2 on. For a partition with $m$ bins $I_1,\dots,I_m$ from left to right let*
$$U=\sum_{i=1}^m(\theta_{I_i}-\theta_{I_{i-1}})_+,\qquad\theta_{I_0}=0 .$$
*For every $\epsilon\in(0,\frac14)$ and small $\delta$, with probability tending to one as $L\to\infty$, all allowed partitions have*
$$(1-\epsilon)N(\pi)\le\Lambda U+\epsilon\Lambda m+CL .$$

So noise is paid for by going from long bins to short ones. Two adjacent shortest bins have $U=1$, and gain only $\Lambda$ together.

*Proof.* Let $h_i$ be the scales, and $p_i=\min(h_i,h_{i+1},1)$. Move the $i$-th cut to the nearest point of a mesh of width $p_i\Lambda^{-4}$. Call a cell of a mesh bad if $W$ varies in it by more than $(C_0\Lambda)^{1/2}$ times the root of its width. If the cells at both ends of $I$ are not bad, $\eta_I$ changes by at most $C\Lambda^{-3/2}+\Lambda^{-3}|\eta_I|$, so $\eta_I^2\le(1+\frac \epsilon4)\tilde\eta_I^2+1/\Lambda$ for small $\delta$. For large $C_0$ a cell is bad with probability at most $\delta^{10}$. The $\eta_I^2$ of all bins with a bad cell are at most a sum over the cells $Q$ of Lemma 1 of $M_Q^2$ on the event that one of the at most $C\Lambda^4h/p$ cells nearby is bad, over all $p$. By Cauchy and Schwarz its mean is at most $L\delta^2$, and it is close to its mean as in Lemma 1. So it is enough to treat the moved partitions, with $\frac \epsilon2$ for $\epsilon$.

Their bins are disjoint, so the $\tilde\eta_I$ are independent for a fixed partition, and $E\exp(\frac{1-\epsilon}2\tilde\eta_I^2)=e^{-1/2}$. Given the cut to the left of bin $i$, and $h_i,h_{i+1}$, there are at most
$$C\Lambda^4\frac{h_i}{p_i}\le C\Lambda^4\max(1,h_i)\,\delta^{-(\theta_{i+1}-\theta_i)_+}$$
places for the cut to its right. Since $\sum h_i\le L$ and $\delta^{-U}=e^{\Lambda U/2}$,
$$E\sum_{\text{moved }\pi}\exp\Bigl(\tfrac12\bigl[(1-\epsilon)N-\Lambda U-\epsilon\Lambda m\bigr]-L\Bigr)\le\sum_{m\ge1}\Bigl(\delta^{\epsilon}\,C\Lambda^4\sum_h\max(1,h)e^{-h}\Bigr)^m .$$
The sum over the scales $h$ is at most $C\Lambda$, so the right side is at most 1 for small $\delta$. By Markov's inequality all exponents are below $L$ with probability at least $1-e^{-L}$. $\square$

**Lower bound for the criterion.** Let $\pi$ have $k$ bins longer than $\sigma=\Lambda^{-10}$. They have $\theta\le \epsilon$ for small $\delta$. They separate runs of $r_0,\dots,r_k\ge0$ shorter bins. In a run of $r$ bins the upward steps, including the one into it, sum to at most $\lceil\frac r2\rceil$, since two steps up have a step down between them. So $U\le\sum_i\lceil\frac{r_i}2\rceil+\epsilon(k+1)$. With Lemma 4, and Lemma 1(2) for $X$,
$$A(\pi)+\lambda m\ \ge\ (1-\epsilon)B(\pi)+\lambda k+\sum_{i=0}^k\psi(r_i)-Ce\Lambda(m+1)-(Ce\Lambda^{2/3}+C)L,\qquad\psi(r)=\lambda r-\Lambda\bigl\lceil\tfrac r2\bigr\rceil .\tag{4}$$
Here $\psi(0)=0$, $\psi(1)=\lambda-\Lambda$, and $\psi(r+2)=\psi(r)+2\lambda-\Lambda$.

**The case $\rho>\frac12$.** Now $\psi$ increases by $(2\rho-1)\Lambda>0$ with every two more bins, so its minimum is $\min(0,\lambda-\Lambda)$. Let $\tau=\rho$ if $\rho>1$ and $\tau=2\rho-1$ if $\rho<1$. In normalized units, with $u=k\Lambda^{1/3}/L$, (4) and Lemma 2 give
$$A(\hat\pi)+\lambda m\ge g_\tau(u)-O(\epsilon),\qquad g_\tau(u)=\frac1{12u^2}+\tau u .$$
(The criterion is at most a constant, so (4) also bounds $m$ by $CL\Lambda^{-1/3}$, and the error terms are small.) The minimum of $g_\tau$ is attained in the limit: by equal bins if $\rho>1$, and by Lemma 3 with one noise bin at every cut if $\rho<1$. So all inequalities are equalities up to $o(1)$. Therefore $u\to(6\tau)^{-1/3}$, the normalized $B(\hat\pi)\to\frac{(6\tau)^{2/3}}{12}=\kappa\tau^{2/3}$, and all but $o(k)$ of the runs have the $r$ that minimizes $\psi$. The other runs have $o(k)$ bins in total.

* If $\rho>1$, then $r=0$, so $m=k+o(k)$. The noise is $N=B+\lambda m-(A+\lambda m)+o(1)$, that is $\frac{(6\tau)^{2/3}}{12}+\rho u-g_\rho(u)=o(1)$.
* If $\rho<1$, then $r=1$, so $m=2k+o(k)$, and the same formula gives $N\to2\rho u-(2\rho-1)u=u=(6\tau)^{-1/3}=2\kappa\tau^{-1/3}$.

The sum is the claim.

**The case $\rho\le\frac12$.** Suppose that the normalized cost is at most $K$. Lemma 3 holds for $r=uL\Lambda^{-1/3}$ with any fixed $u$, so the minimum of the normalized criterion is at most $\frac1{12u^2}-(1-2\rho)u+o(1)$ for every $u$. If $\rho<\frac12$, this is below any constant $-V$. By (1) and Lemma 1(2) then $N\ge V-o(1)$, a contradiction. If $\rho=\frac12$, the minimum is at most $o(1)$. Since $\lambda m\le N+o(1)$ by (1), $m$ is at most $CK$ normalized. As $\psi\ge-\frac\Lambda2$ and $\lambda k=\frac\Lambda2k$, (4) gives $B\le o(1)$. By Lemma 2 then $k\to\infty$ (normalized), against the bound for $m$. $\square$

## At the critical price

At $\rho=1$ both $r=0$ and $r=1$ are optimal to first order, and the theorem says nothing. The next order decides: there are so many overlapping places for a noise bin near a cut that the critical price is higher than $\Lambda$.

> **Proposition A.** *Let $\lambda=\Lambda+x$ with $-o(\Lambda)\le x\le b\log\Lambda$ for a fixed $b<\frac53$. First $L\to\infty$, then $\delta\to0$. The cost of $\hat\pi_\lambda$ per length, divided by $\kappa\Lambda^{2/3}$, tends to 3 in probability. This includes $\lambda=\Lambda$.*

*Proof* (by the referee)*.*

1. *What (4) gives.* Here $\lambda/\Lambda\to1$, so (4) holds with $\tau\to1$, and equal bins attain the minimum. As above $u\to k_*=6^{-1/3}$, and the normalized bias tends to $\kappa$. All but $o(k)$ runs have $r\in\{0,1\}$, and the others have $o(k)$ bins in total. Let $l=(6\Lambda)^{1/3}$. By equality in Jensen all but $o(k)$ long bins have lengths between $\frac l2$ and $2l$. By Lemma 1(1) all but $o(k)$ long bins have $\eta_I^2\le o(1)\Lambda$. Call these bins normal. It remains to show that $r=0$ is rare.
2. *Good cells.* Fix $b<b'<\frac53$ and $\zeta>0$ with $\zeta<\frac56-\frac{b'}2$. Let $d=\Lambda^{-2/3-\zeta}$ and divide $[0,L]$ into cells of length $d$. A cell $J$ with the right neighbour $J'$ is *good* if (i) $J'$ contains an interval with a length in $[\delta,2\delta]$ and $\eta^2\ge\Lambda+b'\log\Lambda$, and (ii) $W$ varies on $J\cup J'$ by at most $\Lambda^{-1/3-\zeta/4}$.
3. *(ii) fails rarely.* The bound is $\Lambda^{\zeta/4}\sqrt d$, so the probability is at most $C\exp(-c\Lambda^{\zeta/2})$.
4. *(i) fails rarely.* Take a block of length $3\delta$ and the about $\Lambda^2$ intervals in it with left ends and lengths on a mesh $\delta/\Lambda$. Let $w^2=\Lambda+b'\log\Lambda$. Two of them that are $j$ steps apart have a correlation of at most $1-c\min(j/\Lambda,1)$. So both have $\eta>w$ with probability at most $C\Pr(\eta>w)e^{-cj}$. By the second moment method one of them has $\eta>w$ with probability at least $c\Lambda^2\Pr(\eta>w)\ge c\,\delta\,\Lambda^{3/2-b'/2}$. There are $\frac{cd}\delta$ disjoint blocks in $J'$. So (i) fails with probability at most $\exp(-c\Lambda^{5/6-\zeta-b'/2})$, and this exponent of $\Lambda$ is positive.
5. *Count.* So all but $L\Lambda^{-10}$ cells are good, with probability tending to one. This is $o(k)$. It holds for all cells at once, so it does not matter that $\hat\pi$ depends on $W$. Two cuts between normal bins are more than $d$ apart, so a cell contains at most one.
6. *Improve.* Let $\hat\pi$ have a cut between two normal bins with no short bin at it, in a good cell. Replace it by the two ends of the interval in (i). The bias changes by at most $Cl^2d=O(\Lambda^{-\zeta})$. $2X$ changes by at most $C(l\Lambda^{-1/3-\zeta/4}+d\sqrt{l\Lambda})=o(1)$, and the $\eta^2$ of the two normal bins by $o(1)$. So the criterion changes by at most $\lambda-\Lambda-b'\log\Lambda+o(1)\le-(b'-b)\log\Lambda+o(1)<0$. But $\hat\pi$ is minimal.

So all but $o(k)$ runs have $r=1$, and $m=2k+o(k)$. The formula in the case $\rho<1$ gives the noise $u\to k_*=2\kappa$. The cost is $3\kappa$. $\square$

*For samples* with a least width $w$ with $nw/(\log n)^3\to\infty$ the same is in Lean, for all prices with $\lambda/L\to1$ and $\lambda-L-\frac53\log L\to-\infty$ ([`price_below`](../lean/PriceSides/BelowMain.lean)). Proposition A itself, for the local model, is on paper only.

*Remarks.* The exponent $\frac53$ needs cuts that can be anywhere. On a mesh $\delta$ the same argument gives only $b<-\frac73$. For $b>\frac{11}3$ the limit is perhaps 1. This is not proved. At practical sizes the terms of order one win. In the referee's simulations ([output](../sim/lscount/referee.txt)) with a mesh $\frac\delta{16}$ more than half of the cuts have a noise bin at $\lambda=\Lambda$ for $\delta$ from $2^{-5}$ to $2^{-16}$, and the cost there is 1.8 to 2.8 times the least one. A growth like $\frac53\log\Lambda$ is not visible.

**The theorem in simulations.** Cost over the limit in the theorem, for a mesh $\delta$, with errors of 0.01 to 0.05 in the first three rows. The last row is rough.

| $\delta$ | $\rho=0.75$ | $\rho=1.5$ | real cuts with one noise bin, $\rho=0.75$ |
|:--|--:|--:|--:|
| $2^{-8}$ | 1.33 | 1.45 | 51% |
| $2^{-12}$ | 1.20 | 1.30 | 78% |
| $2^{-16}$ | 1.18 | 1.30 | 96% |
| $2^{-20}$ | 1.04 | 1.12 | 97% |

The jump by 3 is still a smooth slope there: at $\delta=2^{-16}$ the cost falls from 8.1 at $\rho=0.75$ to 3.7 at 1 and 3.1 at 1.25.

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

and the loss just above $\rho=1$, without noise bins, would be $\frac13\bigl(\frac{\log n}n\bigr)^{2/3}\int(f|f'|)^{2/3}$.

*A warning.* For a noise bin that expects about one observation, the squared error is much more than its gain in likelihood, by a factor of order $\frac{\log n}{(\log\log n)^2}$. So in $L^2$ too low a price is even worse than in the theorem. On which side of the jump RMG ends up as $n\to\infty$ depends on terms of order $\log\log n$. In the local model its price is $2\log\frac l\delta+2=\Lambda+\frac23\log\Lambda+O(1)$ with the length $l=(6\Lambda)^{1/3}$ of a real bin. As $\frac23<\frac53$, this is on the bad side by Proposition A. For samples with $nw/(\log n)^3\to\infty$ this is in Lean ([`rmg_below`](../lean/PriceSides/BelowMain.lean), with the example [`linear_rmg`](../lean/PriceSides/BelowMain.lean): $f(x)=\frac12+x$, $w=n^{-1/2}$, squared error). For samples with the least width $\frac1n$ the shortest bins have few observations, and the question is open. For all practical $n$ the terms $2+5(\log D)^{3/2}/D$ are large and keep it above.

## Samples

[Code](../sim/lscount/penalty.cpp), [output](../sim/lscount/penalty.csv). Maximum likelihood over all partitions with cuts at observations and bins of width at least $\frac1n$, exact for every price. The support $[0,1]$ is known. "Oracle over prices" takes, for each sample, the best of 16 prices from 2 to $4\log n$. The rows RMG use the best of the same 16 prices for the RMG criterion, not its exact maximum. With 370 prices the mean loss for the smooth density at $n=10^3$ is the same in three digits. "Package search" first picks 99 cuts greedily, as the R package does. With a fine grid of prices my code gives the same bins as the package in 24 of 24 comparisons (12 samples, both searches, $n=150$ and 300). The loss is divided by $n^{-2/3}\int(f|f'|)^{2/3}$.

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
