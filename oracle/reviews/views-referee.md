# Referee report on other-views.md

*Written by an AI agent, not the author of the note. No human has read this. Version read: commit a5448a7c. The corrections below are made in [the note](../simplify/other-views.md).*

## Verdict

| Part | Verdict |
|:--|:--|
| Proposition 2, lists do as well as descriptions | **Correct.** The proof left out several steps, and all could be filled in |
| Proposition 3, a rate in Theorem 3.1 | **Correct**, with the exponent and the logarithm as stated |
| Proposition 1 and formula (1) | **Correct.** Formula (1) needed a hypothesis and a reason |
| The critical price as a code length | **True to first order only.** The second term does not agree |
| The dictionary | One wrong statement (Potts), three that said too much |

## Errors

1. **The second term of the critical price.** The note said that the code for the edges costs the critical price "with even the term $\frac23\log\Lambda$". That term is the one in the penalty of Rozenholc, Mildenberger and Gather. The jump is at $\Lambda+\frac53\log\Lambda$ ([entry](../entries/width-and-price.md#3-inside-the-window)). The agreement with the penalty is no evidence either, since that penalty contains the same count of partitions.
2. **The local model is not the Potts energy of noisy data.** For a fit to noisy data the energy of a partition is bias *minus* fitted noise, up to a constant and a mixed term. The local model has bias *plus* noise. Without a price per jump the Potts energy has the useless minimum zero, and the local model has $C$. What the note uses, that the cost is a sum over intervals, is right.

## Claims that were too strong or not precise

| Claim | What holds |
|:--|:--|
| The factor four follows from the rate alone | From $v_0-V\sim c\,\sigma^{4/3}$, with a constant, in white noise. The order of the loss is not enough |
| $V\sim-c\,\sigma^{4/3}$ gives (1) | With a price, $V$ is not concave in $\sigma$. It is enough that the law holds for all $\lambda$ in an open interval, see below |
| Theorem 2.2 is Panter and Dite's | The value is their formula. The theorem for all of $H^1[0,1]$ is not |
| $\Pi(s)$ is the curve | It is the curve of the local model. The step to $D(\nu)$ for a density $f$ is not written out |

## Proposition 2, point by point

* **Merging.** A new bin runs from a kept edge $a$ to the first old edge at or after $a+s$. So it has pieces of total length below $s$ and one old bin, and at the right end of the block a second set of pieces below $s$. Let $U$ be the new bin and $I$ the old one. The bias on $U$ is at most $\int_U(f-\bar f_I)^2$, which exceeds the bias on $I$ by at most $2s|U|\int_Uf'^2$. This uses no lower bound on $f$ or $|f'|$.
* **End bins.** Only the first and last new bin of a block can hold a part of an old bin that was cut. Both are at least $s$ long. Over lengths in $[l,2l]$ the largest $(\Delta G)^2$ has mean $O(\|f\|_\infty l/n)$ by Doob's inequality, and there are $O(\log(T/\eta))$ dyadic ranges. So the bound holds in mean.
* **Rounding.** With $\omega$ the largest oscillation of $G$ over a mesh cell of the block, $\mathbb E\omega^2=O(\sqrt{T\delta}\,n^{-4/3})$ by fourth moments. All blocks together add $O(\sqrt{T\delta}\,\eta^{-2})$ after scaling, and the lengths change by a factor $1+O(\delta/\eta)$. Both vanish as $\delta\to0$ with $T$ and $\eta$ fixed, for all partitions at once.
* **Poisson coupling.** Given the sample, the Poisson sample depends only on extra random numbers that the description does not use. So description, sample, Poisson sample is a Markov chain, and the information does not grow. This was not said.
* **Independent blocks.** $\sum_jI(X_j;P_j)\le I(X;P)$ holds for independent $X_j$. But the pairs $(X_j,P_j)$ need not be independent of each other, and the variance bound used that. Repair: draw each $P_j$ anew from $X_j$ alone. The mean loss is a sum over blocks and does not change.
* **Information densities.** With the share $\kappa$ of the uniform law, $i\le\log(A/\kappa)$ and $\mathbb Ee^{-i}\le1$. The mean rises by at most $\log\frac1{1-\kappa}$ per block. Fine for small $\kappa$.
* **Variance of the loss.** The note gave no reason. The scaled bias of a block is at most $T^2\int_Bf'^2$, and the sum of its squares is at most $T^4\int f'^2\max_B\int_Bf'^2\to0$. The noise gives $O(n^{-1/3})$.
* **Exceptional samples, one list, $\nu=0$.** Correct. The fixed partition in the list must lie on the mesh, so that the coupling back applies to it.

## Proposition 3, point by point

* **Short bins.** The rise is $O(s)\sum|I|^2+O(s^2)$, and $\sum|I|^2\le(\sum|I|^3)^{1/2}$ since the lengths add to 1. With $\mathbb EL=O(n^{-2/3})$ this is $O(\eta)$ after scaling.
* **Coupling.** At most $1/s$ bins, each at least $s$ long, give a change of $O(\log n/(ns))$ in the root of the noise. The loss changes by $n^{-1/3}$ times this.
* **Blocks.** Within a block $f'^2$, $f$ and $|I|/F(I)$ vary by a factor $1+O(bn^{-1/3})$, and every cost is a sum of nonnegative terms. So the factor holds for all partitions. The $O(1)$ per block is [section 1 on the Brownian constant](../notes/brownian-constant.md#1-existence-bounded-boundary-error-and-a-scaling-identity), which I also read and found correct.
* **Both directions.** From above: take nearly best partitions of the blocks for Brownian motion, merge, and use them for the sample. From below: merge the best one for the sample, go over to Brownian motion, and free the end bins. The note did not say that merging is needed twice.
* **Balance.** $\eta+\log n\,n^{-1/3}/\eta$ is least at $\eta=n^{-1/6}\sqrt{\log n}$. The blocks give $n^{-1/6}$ at $b=n^{1/6}$.

### What limits the exponent

*Paper, not checked by another agent.* Three errors have the power $n^{-1/6}$. Two of them are easy to lower to $O(n^{-1/3}\sqrt{\log n})$, under the hypotheses of Proposition 3.

Bins longer than $H=C\sqrt{\log n}$ natural lengths may be excluded: cutting one into steps of one to two natural lengths lowers the cost, outside an event of small probability.

* **The term $F\,W(1)$.** For one partition it changes the loss by $\frac2nW(1)\sum_I\bar f_I\Delta_IW$, up to $O(W(1)^2/n)$. Here $\sum_I\bar f_I\Delta_IW=\int f\,dW(F)-\sum_I\int_I(f-\bar f_I)\,dW(F)$. Integrate by parts: a bin adds at most a multiple of $|I|$ times the oscillation of $W(F)$ on it. All bins add $O(n^{-1/6}\sqrt{\log n})$. So the change is $O(1/n)$ in mean, and $O(n^{-1/3})$ after scaling.
* **The blocks.** Use the coordinate $u$ with $du=dx/\ell(x)$ on $[0,N]$, and the Brownian motion $\beta$ with $dW(F)=\sqrt{f\ell}\,d\beta$. Let $c_I$ be the cost of the bin $I$ in the local model. The loss is $\frac1n\sum_If_Ic_I$, where $f_I$ is a value of $f$ in $I$, with a scaled error $O(n^{-1/3}\sqrt{\log n})$. This uses that $f\ell$ and $f'$ are Lipschitz and that bins have at most $H$ natural lengths.
  * *From below.* Let $f_I$ be the largest value. Then $\sum_If_Ic_I=\int_0^\infty\sum_I1(f_I>t)\,c_I\,dt$. As $f$ is monotone, $\{f>t\}$ is an interval, of length $T_t$ in $u$. The inner sum is at least the least cost on it with free ends, in mean at least $CT_t-K$. In total this is $C\int f\,du-K\max f$.
  * *From above.* Take a partition that is best up to 1 for equal weights on $[0,N]$, and let $f_I$ be the least value. The mean cost is at most $CN+K+1$ in all. The bins that are not inside $\{f>t\}$ cost at least $C(N-T_t)-K$. So those inside cost at most $CT_t+2K+1$. Integrate over $t$.

  The ends now cost $O(1)$ in total and not per block. Since $\frac1n\int f\,du=n^{-2/3}J$, the scaled error of the ends is $O(n^{-1/3})$.

The third error is the balance in $\eta$, and it alone gives $n^{-1/6}\sqrt{\log n}$. The proof allows $1/s$ bins and charges $s$ for each merging. A better exponent needs a bound on the number of short bins in a nearly best partition. I do not see an easy one.

## Proposition 1 and formula (1)

* The least score is an infimum of affine functions of $\sigma$, so $V$ is concave and $-\Delta/\sigma$ is a slope of it. For concave functions $v_0-V\sim c\,\sigma^a$ gives $-\sigma V'\sim ac\,\sigma^a$. Correct.
* *Another check.* For the string in the model there are two bins per unit of loss. Stein's identity then gives $\Delta=2\sigma^2\cdot(\text{number of bins})=4R$.
* *Formula (1).* With a price $\sigma V'=2P-\Delta$ and $V=R-\Delta+P$. Then $\sigma V'=\frac43V$ gives $\Delta=4R-2P$. To differentiate, use that the least score is concave in $(\sigma,p)$ with $p=\lambda\sigma^2$. After rescaling it converges to a concave function, whose slope along the curve of constant $\lambda$ is known.
* *The table for Theorem 5.2.* Recomputed. $R/h$ gives $q^{2/3}$ and $s^2+2/s$ with $s^3=2q-1$, in units of $C_\gamma$, as in the theorem. The gap is twice the fitted noise plus a mixed term, which is small here. It is not small in Theorem 6.3, where nearly all of the gap is mixed.

## Other checks

| Statement | Result |
|:--|:--|
| $\Pi(s)$, and its ends at temperature zero and infinity | Correct. The limit exists since the infimum is subadditive in $T$ |
| $2\log\frac e{kw}=\Lambda+\frac23\log\Lambda+O(1)$ | Correct |
| Two-part code: $q=\frac32$, limit $1.31$ | Correct, $(3/2)^{2/3}=1.310$. Formal, as the note says |
| Shares $\frac13$ and $\frac23$ | Correct |
| $\frac1{12}(\int\lvert f'\rvert^{2/3})^3$, and $J$ from the price $\frac1n\int f\lambda$ | Correct |
| The six simulated ratios | I ran the script and got the same numbers |

## Not checked

The sources named in the note, the Lean proofs, and whether any of the three results is in print.
