# Dropping cuts from a cheap least squares partition

*By an AI agent. Proofs on paper for the local model, simulations for samples. A second AI agent read Theorems 1 to 4 with their lemmas and found no error. It did not rerun the simulations. No human has checked it. Theorem 1 is in Lean for every $b<\frac32$, also in the mean: [`drop_cuts`](../lean/DropCuts/Main.lean) and [`drop_cuts_prob`](../lean/DropCuts/Main.lean). Its last sentence, on $\lambda\le\frac12\Lambda+\frac32\log\Lambda+x$, and Theorem 4 are not in Lean. Of Theorems 2 and 3 Lean has lower bounds of the right order: [`second_sample`](../lean/SecondSample/Main.lean) gives $T_\lambda\ge\frac1{40}\bigl(\log\frac{(1+\lambda)^{3/2}}{\delta e^\lambda}\bigr)^{2/3}$ with high probability if the logarithm is large. So $T_\lambda$ is at least of order $\Lambda^{2/3}$ at $\lambda=\rho\Lambda$, $\rho<\frac12$, and tends to infinity for $\lambda\le\frac12\Lambda+b\log\Lambda$, $b<\frac32$. The short statements are [`second_sample_ratio`](../lean/SecondSample/Main.lean), with $\frac1{40}\bigl((\frac12-q)\Lambda\bigr)^{2/3}$ at $\lambda=q\Lambda$, $0\le q<\frac12$, and [`second_sample_unbounded`](../lean/SecondSample/Main.lean). The constants, the upper bounds and the prices above $\frac12\Lambda$ are not in Lean.*

*The Lean proof is shorter than the one below. It takes good cells from Lemma 2(1), but the chance of a good cell comes from the exact limit for the scan ([`positive_scan`](../lean/Penalised/FastScanCompact.lean)) instead of a second moment. The upper bound follows the best chain on a fixed mesh, with a cut of the fit just after each mesh point, and puts one bin over every run of bad blocks. So Lemma 3 and the continuity of the best partition are not needed.*

This continues [least-squares-count.md](least-squares-count.md) (note 1) and [price-per-bin.md](price-per-bin.md) (note 2), and uses their model and lemmas. The question comes from [issue 12](https://github.com/JonasMoss/phorogram/issues/12): a least squares partition with a low price per bin costs a lot, but after an oracle has dropped single cuts it costs little. Is that cost bounded, and can a second sample do the dropping?

**In short.**

* **Perfect dropping: yes, bounded, and the limit is the best possible.** For every price up to $\frac12\Lambda$ the cost after perfect dropping tends to $C\approx0.220$, the constant of the best partition of all (Theorem 1).
* **But the reason is not that the cuts are good.** At these prices there are more and more cuts everywhere as $\delta\to0$, and any set of cuts that is dense enough has this limit. In simulations equally spaced cuts, as many as there are groups of least squares cuts, do nearly as well at the price $\frac12\Lambda$ (within 0.05). All the skill is in the oracle.
* **So the natural rule fails.** Choose the best sub-partition by its fit to a second sample. The hope was that there are finitely many candidate cuts per unit of length, so that this loses only a constant. This is false: the number per unit tends to infinity. For the first price $\rho\Lambda$ the cost is $\sim\kappa\,(|2\rho-1|\Lambda)^{2/3}$ for $0\le\rho<1$, $\rho\ne\frac12$, even if an oracle chooses the number of bins in the second step (Theorem 2). Near $\rho=\frac12$ it is of order $(\log\Lambda)^{2/3}$, that is $(\log\log\frac1\delta)^{2/3}$, still not bounded (Theorem 3).
* **A bounded cost needs few candidate partitions, not a first sample.** Dyadic trees with a fixed price per bin cost at most $7.7$ per unit of length (Theorem 4), about $1.45$ in simulations at the price 6, for all $\delta$ and with one sample. This is in essence known (dyadic CART). For $f\in H^1$ it is worse than what the project has.
* **Slope and small spike.** For $n=10^3$ to $10^5$ the split rules do not beat the penalty of Rozenholc, Mildenberger and Gather (RMG) on the whole sample. Dyadic trees do for a smooth spike (1.4 against 2.5 at $n=10^5$), but not for a spike with jumps. All are far from the best partition (section 9).

## 1. Statements

**Model.** $S(x)=\frac{x^2}2+W(x)$ on $[0,L]$, bins of length at least $\delta$, cuts anywhere, $\Lambda=2\log\frac1\delta$, $\kappa=\frac{6^{2/3}}{12}$. The cost of $\pi$ is $B(\pi)+N(\pi)$ with $B=\sum\frac{|I|^3}{12}$ and $N=\sum\eta_I^2$, $\eta_I=W(I)|I|^{-1/2}$. $\hat\pi_\lambda$ minimizes $-\sum S(I)^2/|I|+\lambda\#\pi$. $M_\lambda$ is its number of bins. A *sub-partition* of $\pi$ uses only cuts of $\pi$. $C\approx0.220$ is the constant of the best partition: $C=\lim_T\frac1T\mathbb E\min_\pi(B+N)$ over the partitions of $[0,T]$.

*With high probability* (whp) means: the probability of failure has an upper limit for $L\to\infty$ that tends to zero as $\delta\to0$.

> **Theorem 1 (perfect dropping).** Let $\lambda=\lambda(\delta)\ge0$ with $\lambda\le\frac12\Lambda+b\log\Lambda$ for a fixed $b<\frac32$. Let $D_\lambda$ be the least cost of a sub-partition of $\hat\pi_\lambda$. Then for every $\varepsilon>0$ whp
> $$C-\varepsilon\le\tfrac1LD_\lambda\le C+\varepsilon .$$
> This covers $\lambda=\rho\Lambda$ for every fixed $\rho\in[0,\frac12]$. For $\lambda\le\frac12\Lambda+\frac32\log\Lambda+x$ with fixed $x$, $\frac1LD_\lambda$ is still bounded, by a constant that depends on $x$.

For fixed $\rho\in(\frac12,1)$ the bias alone is $\sim\kappa((2\rho-1)\Lambda)^{2/3}$ by note 2, and dropping cuts only adds bias. So $\frac12\Lambda$ is the exact threshold to first order.

**Two samples.** Let $S'(x)=\frac{x^2}2+W'(x)$ with $W'$ independent of $W$. The unit of length is that of *one* half of the sample. In units of the whole sample all costs below are larger by the factor $2^{2/3}\approx1.59$. Among the sub-partitions of $\hat\pi_\lambda$ with $m$ bins let $\hat\sigma_m$ have the largest $\sum S'(I)^2/|I|$. Its heights come from the second half, so its cost is $B+N'$. Let
$$T_\lambda=\frac1L\min_m\bigl(B(\hat\sigma_m)+N'(\hat\sigma_m)\bigr).$$
Every rule that takes, for the number of bins that it chooses, the best fit to the second half costs at least $T_\lambda$. This includes every penalty on the number of bins, and none.

> **Theorem 2 (the natural rule).** Let $\lambda=\rho\Lambda$ with $\rho\ge0$ fixed. First $L\to\infty$, then $\delta\to0$. In probability
> $$\frac{T_\lambda}{\kappa\Lambda^{2/3}}\to\begin{cases}|2\rho-1|^{2/3}&\rho\le1,\\\rho^{2/3}&\rho>1.\end{cases}$$

> **Theorem 3 (at half the critical price).** Let $\lambda=\frac12\Lambda+b\log\Lambda$ with $b<\frac32$ fixed. Whp
> $$\Bigl(\tfrac1{12}-\varepsilon\Bigr)\bigl((3-2b)\log\Lambda\bigr)^{2/3}\le T_\lambda\le K_b\,(\log\Lambda)^{2/3} .$$
> The upper bound is reached, up to $K_b$, by the penalty $5D\bigl(\log\frac{M_\lambda}D+\frac52\bigr)$ for $D$ bins on the scale of $-\sum S'(I)^2/|I|$.

In words: to the left of $\frac12\Lambda$ there are about $\delta^{-(1-2\rho)}$ candidate cuts per unit of length, and searching them for the best fit brings back the logarithm of their number. To the right the first half has already lost its real cuts. In between both effects are small, but the number of cuts still grows like a power of $\Lambda$.

**What does work.** Let $dY=f\,dx+dW$ on $[0,L]$ for **any** $f\in L^2$. For a partition $\pi$ let $f_\pi$ be the means of $f$, $B(\pi)=\|f-f_\pi\|^2$, and $\hat f_\pi$ the means of $Y$, so that $\|\hat f_\pi-f\|^2=B(\pi)+N(\pi)$. $D_\pi$ is the number of bins.

> **Theorem 4 (few partitions).** (a) Let $\mathcal T$ be the partitions of $[0,L]$ made by repeated halving, up to any fixed number of levels, and let $\hat\pi$ minimize $-\sum Y(I)^2/|I|+11D_\pi$ over $\mathcal T$. Then
> $$\mathbb E\|\hat f_{\hat\pi}-f\|^2\le2\min_{\pi\in\mathcal T}\bigl(\|f-f_\pi\|^2+10D_\pi\bigr)+4.2 .$$
> For $f(x)=x$ and $L\ge4$ a power of two this is at most $7.67L+4.2$, for every least width $\delta\le4$.
> (b) Let a set of cuts with $M$ bins be fixed, or independent of $Y$, and let $\hat\sigma$ minimize $-\sum Y(I)^2/|I|+5D_\sigma(\log\frac M{D_\sigma}+\frac52)$ over all its sub-partitions. Then, given the cuts,
> $$\mathbb E\|\hat f_{\hat\sigma}-f\|^2\le2\min_\sigma\Bigl(\|f-f_\sigma\|^2+5D_\sigma\bigl(\log\tfrac M{D_\sigma}+\tfrac52\bigr)\Bigr)+8.3 .$$
> With $J$ sets of cuts instead of one, add $5\log J$ to the penalty of each and $10\log J$ to the bound.

By (a) a spike that is constant on a dyadic interval of length $w\le4$ adds at most $20\log_2\frac4w$ in total to the bound for the line, whatever its height, and not a factor per unit of length.

## 2. What this adds, honestly

* **For $f\in H^1$: nothing as a rule.** [penalized-sharp.md](penalized-sharp.md) and [one-rule.md](one-rule.md) have rules with the oracle's constant $C$ for every density in $H^1[0,1]$, without splitting the sample. Theorem 4(a) has a larger constant (7.7 proved, about 1.45 simulated, against 0.22), larger even than equal bins of the best width (0.825).
* **Theorem 4 is not asymptotic and needs no smoothness.** But this kind of inequality is well known for dyadic trees and for penalties of the form $D\log\frac MD$ (Donoho 1997, Birgé and Massart 2001 and 2007, as far as I know. I did not open these papers for this note). It is included since it is short and has numbers. It answers one question of the issue, "a smaller family that adapts": repeated halving removes the logarithm and keeps the gain at spikes.
* **The first half does not help in Theorem 4(a).** One can put the cuts of $\hat\pi_\lambda$ nearest to the dyadic points in place of these points. The same proof gives a bounded cost for $\lambda$ as in Theorem 1. But then the first half only blurs the dyadic points.
* **A correction to how the simulations were read.** Notes 1 and 2 and the issue say that a cheap least squares partition "contains good cuts". It contains many cuts. For $\rho\le\frac12$ most are noise bins at places that have little to do with the slope. This does not touch the proofs there.

## 3. Lemmas

$c,C$ are absolute constants that may change ($C$ without index in a bound is not the 0.220; that one is written $C_*$ from here on).

**Lemma 1 (universal bounds).** *For $e\in(0,1)$ there is $K_e$ such that with probability tending to one as $L\to\infty$, uniformly in $\delta$, for all partitions of $[0,L]$: (i) $2|X(\pi)|\le eB(\pi)+K_eL$, where $X(\pi)=\sum_I\int_I(x-\mathrm{mid}_I)\,dW$; (ii) the bins of length at least 1 have $\sum\eta_I^2\le K_eL$.*

*Proof.* Let $M_Q$ be as in Lemma 1 of note 1, for cells $Q$ of length $h=2^j$, $j\in\mathbb Z$: the supremum of $|\eta_I|$ and $|\xi_I|$ over the $I$ with left end in $Q$ and length in $[h,2h)$. Its law does not depend on $h$, and it has all moments. A partition has at most one bin for each $Q$. For $|I|\ge1$, $2|\xi_I|(|I|^3/12)^{1/2}\le e\frac{|I|^3}{12}+\frac{\xi_I^2}e$. For $|I|<1$, $2|\xi_I|(|I|^3/12)^{1/2}\le2h^{3/2}M_Q$. So the left sides are at most $eB$ plus $\sum_{h\ge1}\sum_Q\frac1eM_Q^2+\sum_{h<1}\sum_Q2h^{3/2}M_Q$. The mean is at most $\sum_{h\ge1}\frac{CL}{eh}+\sum_{h<1}CLh^{1/2}\le K_eL/2$. (For $h>L$ no bin exists.) The sums over $Q$ have terms that depend only on neighbours, so their standard deviations are at most $C\sqrt{L/h}/e$ and $Ch\sqrt L$, with sum $C_e\sqrt L$. Chebyshev. $\square$

**Lemma 2 (good cells).** *Let $0\le\lambda\le\Lambda$, $w^2=2\lambda+1$, $12\delta\le d\le\delta^{-1/4}$, and let $J$ be an interval of length $d$. Call $J$ good if it contains intervals $I_+,I_-$ with lengths in $[\delta,2\delta]$, at distance at least $\delta$ from the ends of $J$, and $\eta_{I_+}\ge w$, $\eta_{I_-}\le-w$. For small $\delta$:*

1. *Every good $J\subset[0,L]$ contains a cut of $\hat\pi_\lambda$ in its interior.*
2. *$\Pr(J\text{ not good})\le2\exp(-c\frac d\delta P)$ with $P\ge c\Lambda^{-1/2}e^{-\lambda}$, and $P\ge c\Lambda^{3/2}e^{-\lambda}$ if $\lambda\ge\frac14\Lambda$.*

*So the probability is at most $2\exp(-c\,d\,\delta^{2\rho-1}\Lambda^{-1/2})$ for $\lambda=\rho\Lambda$, and $2\exp(-c\,d\,\Lambda^{3/2-b})$ for $\lambda=\frac12\Lambda+b\log\Lambda$ with any fixed $b$. Disjoint cells are independent.*

*Proof.* (1) If not, $J$ lies in a bin $I$ of $\hat\pi_\lambda$. For $I'=I_\pm$ cut $I$ at the two ends of $I'$. The new partition is allowed and has two more bins. With $\bar S_I=S(I)/|I|$ the fit grows by
$$\sum_i|J_i|(\bar S_{J_i}-\bar S_I)^2\ge|I'|(\bar S_{I'}-\bar S_I)^2=\bigl(\eta_{I'}+|I'|^{1/2}v(I')\bigr)^2,\qquad v(I')=\mathrm{mid}_{I'}-\mathrm{mid}_I-\frac{W(I)}{|I|} .$$
$|v(I_+)-v(I_-)|\le d$. If $v(I_+)\ge0$ take $I_+$: the gain is at least $w^2>2\lambda$. Otherwise $v(I_-)\le d$. Take $I_-$: the gain is at least $(w-\sqrt{2\delta}\,d)^2\ge w^2-2w\sqrt{2\delta}\,d>2\lambda$ for small $\delta$, since $w^2\le2\Lambda+1$. Both contradict that $\hat\pi_\lambda$ is minimal. Nothing about $I$ was used, neither its length nor $W(I)$.

(2) $J$ contains at least $c\frac d\delta$ disjoint blocks of length $3\delta$ away from its ends. Let $P$ be the probability that a block contains an interval as wanted with $\eta\ge w$. One fixed interval gives the first bound, since $\Pr(\eta\ge w)\ge\frac cwe^{-w^2/2}$ for $w\ge1$ and $e^{-w^2/2}=e^{-\lambda-1/2}$. For the second we have $w^2\ge\frac12\Lambda$. Take the about $\Lambda^2$ intervals in the block with left ends and lengths on a mesh $\delta/\Lambda$. Let two of them be $I,I'$, with lengths $\delta\le a\le a'\le2\delta$, and $u=|I\setminus I'|$. Their correlation is
$$r=\frac{a-u}{\sqrt{aa'}}\le\Bigl(1-\frac{a'-a}{a'}\Bigr)^{1/2}\Bigl(1-\frac ua\Bigr)\le1-c\,\frac{|I\triangle I'|}\delta\le1-c\,\frac j\Lambda,$$
where $j$ is the larger of the distances of their left ends and of their right ends in mesh steps. So $\Pr(\eta_I\ge w,\eta_{I'}\ge w)\le\Pr\bigl(Z\ge w\sqrt{2/(1+r)}\bigr)\le C\Pr(Z\ge w)e^{-w^2(1-r)/4}\le C\Pr(Z\ge w)e^{-cj}$ for a standard normal $Z$. There are $O(j+1)$ intervals $I'$ at distance $j$. So the number $H$ of intervals with $\eta\ge w$ has $\mathbb EH^2\le C\Lambda^2\Pr(Z\ge w)$ and $\mathbb EH\ge c\Lambda^2\Pr(Z\ge w)$, and
$$P\ge\frac{(\mathbb EH)^2}{\mathbb EH^2}\ge c\Lambda^2\Pr(Z\ge w)\ge c\Lambda^{3/2}e^{-\lambda} .$$
The blocks are independent, and $I_-$ is treated by symmetry. The last sentences follow with $\delta^{2\rho}=e^{-\rho\Lambda}$. $\square$

*Remark.* If a cell is good for $\lambda$, it is good for every smaller price. So one event serves all prices below a given one.

**Lemma 3 (nearly equal bins).** *Let cells of length $d\to0$ be good with probability at least $1-p$, $p\to0$, and let $\ell\ge3$ (it may depend on $\delta$). Whp $\hat\pi_\lambda$ has a sub-partition with at most $\frac L\ell+1$ bins and $B\le(1+o(1))\frac{\ell^2}{12}L$.*

*Proof.* In the cell $[i\ell,i\ell+d]$, $i\ge1$, take a cut if the cell is good, and none otherwise. If $r$ cells in a row are not good, the bin there has length at most $(r+1)\ell+d$. Such a run starts at a given $i$ with probability at most $p^r$. So the mean of the excess of $B$ is at most $\frac L\ell C\ell^3\sum_{r\ge1}r^3p^r=o(1)\ell^2L$. Markov. $\square$

**Lemma 4 (noise on order in the second half).** *Let cells of length $d\to0$ be good with probability at least $1-p$, $p/d\to0$, and $Q=2\log\frac1d$. Fix $u>0$ and let $r=\lfloor uLQ^{-1/3}\rfloor$. Whp for all $0\le j\le r$ there is a sub-partition of $\hat\pi_\lambda$ with $r+j$ bins and*
$$B\le(1+o(1))\frac{Q^{2/3}L}{12u^2},\qquad N'\ge(1-o(1))Qj-o(1)Qr .$$

*Proof.* Let $\ell=L/r$, so $\ell\to\infty$ as $\delta\to0$. Divide $[i\ell,i\ell+1]$ into cells of length $d$. With probability at least $1-2p/d\to1$ all are good. Then take the first cut of $\hat\pi_\lambda$ in each cell, $g_1<g_2<\dots$. The intervals $[g_{2k},g_{2k+1}]$ are disjoint, their number is at least $\frac1{4d}$, and given $W$ their $\eta'$ are independent and standard normal. So the largest $\eta'^2$ is at least $(1-o(1))Q$ with probability $1-o(1)$. Call $i$ successful if all this holds. The $i$ are independent. At a successful $i$ we can take one cut within $[i\ell,i\ell+1]$, or the two ends of the best interval, which adds one bin with noise at least $(1-o(1))Q$. At the others take no cut. As in Lemma 3 the bias is at most $(1+o(1))\frac{\ell^2}{12}L$. All but $o(1)r$ of the $i$ are successful. The missing $o(1)r$ bins are made with any further cuts of $\hat\pi_\lambda$ that are not inside the chosen intervals. This does not raise $B$ and leaves the chosen noise. $\square$

**Lemma 5 (how many cuts).** *Let $\lambda=\rho\Lambda+b\log\Lambda\ge0$ with fixed $\rho\in[0,\frac12]$ and $b\in\mathbb R$. There is $a=a(b)$ such that whp $M_\lambda\le L\,\Lambda^a\,\delta^{-(1-2\rho)}$.*

*Proof.* First, *Lemma 4 of note 2 holds with $\epsilon=C_1\frac{\log\Lambda}\Lambda$ for a large constant $C_1$*: whp
$$(1-\epsilon)N(\pi)\le\Lambda U(\pi)+\epsilon\Lambda\,\#\pi+CL\quad\text{for all allowed }\pi .\tag{1}$$
In its proof there, moving the cuts changes $\eta_I$ by at most $C\Lambda^{-3/2}+\Lambda^{-3}|\eta_I|$. So $\eta_I^2\le(1+\frac\epsilon4)\tilde\eta_I^2+(1+\frac4\epsilon)C(\Lambda^{-3}+\Lambda^{-6}\eta_I^2)$, and the last term is at most $\frac1\Lambda+\Lambda^{-4}\eta_I^2$, which is still harmless. The final sum is $\sum_m(\delta^\epsilon\epsilon^{-1/2}C\Lambda^5)^m$, and $\delta^\epsilon=\Lambda^{-C_1/2}$ beats the other factors. (The constant $e^{-1/2}$ in that proof is $\epsilon^{-1/2}$.) The rest is unchanged.

Let $m=M_\lambda$. Compare $\hat\pi_\lambda$ with bins of length about 1, whose criterion $A=B-N+2X$ (note 1, (1)) is at most $CL$ by Lemma 1. As $A(\hat\pi_\lambda)\ge-N-CL$,
$$\lambda m\le N(\hat\pi_\lambda)+C\Lambda L .\tag{2}$$
Let $\theta_c=1-2\rho+\frac{a'\log\Lambda}\Lambda$ with $a'$ to be chosen. If $\theta_c\ge1$ the claim is trivial, since $m\le\frac L\delta$. Otherwise write $\theta_i=x_i+y_i$ with $y_i=\min(\theta_i,\theta_c)$ and $x_i\in[0,1-\theta_c]$. The upward steps of $x$ sum to at most $(1-\theta_c)\frac{m+1}2$, since between two groups of steps up there is a step down. An upward step of $y$ is at most $\theta_c$ and needs $\theta_{i-1}<\theta_c$ or $i=1$, and a bin with $\theta<\theta_c$ is longer than $\delta^{\theta_c}$. So there are $k\le L\delta^{-\theta_c}$ of those, and
$$U\le(1-\theta_c)\tfrac{m+1}2+\theta_c(k+1),\qquad\Lambda\,\frac{1-\theta_c}2=\rho\Lambda-\tfrac{a'}2\log\Lambda .$$
(1) gives $N\le\Lambda U+C_2\log\Lambda\cdot m+CL$, as $U\le m$. With (2), $(b+\frac{a'}2-C_2)\log\Lambda\cdot m\le C\Lambda(k+1+L)$. Take $a'=2(C_2+1+|b|)$. Then $m\le C\Lambda L\delta^{-\theta_c}=C\Lambda^{1+a'/2}L\,\delta^{-(1-2\rho)}$. $\square$

## 4. Proof of Theorem 1

*Lower bound.* Let $m(L)$ be the least cost over all partitions of $[0,L]$. It is subadditive, since partitions of neighbouring blocks can be joined, and the cost does not contain $x$, so it is stationary. By Kingman's theorem $\frac1Lm(L)\to\inf_T\frac1T\mathbb Em(T)=C_*$ in probability, and $D_\lambda\ge m(L)$.

*Upper bound.* By the remark after Lemma 2 we may take $\lambda=\frac12\Lambda+b\log\Lambda$ with $0\le b<\frac32$: smaller prices are covered by the same event. Let $d=\Lambda^{-\frac12(\frac32-b)}$. By Lemma 2 a cell of length $d$ is not good with probability $p\le2\exp(-c\Lambda^{\frac12(\frac32-b)})$. So $d\to0$ and $p\,d^{-j}\to0$ for every $j$.

Fix $\varepsilon$. Take $T$ with $\frac1T\mathbb E\min_{[0,T]}(B+N)\le C_*+\varepsilon$. Each finite partition has a shortest bin. So by dominated convergence (the cost of one bin dominates) there is $\alpha>0$ such that the minimum over partitions with bins of length at least $\alpha$ has mean at most $(C_*+2\varepsilon)T$. Divide $[0,L]$ into blocks $[jT,(j+1)T]$, and let $\tau_j$ be such a best partition for the block and $A_j$ its cost. The $A_j$ are independent with the same law, since the cost does not contain $x$. Choose $d$ (changing it by a factor at most 2) so that the cells fit into the blocks. Call the block $j$ good if its cells and the first cell of the next block are all good. It fails with probability at most $p'=(\frac Td+1)p\to0$.

*Good blocks.* Replace every cut of $\tau_j$, and both ends of the block, by a cut of $\hat\pi_\lambda$ in the cell that starts at it or contains it. For $2d<\alpha$ these are different cuts, and each moves by at most $d$. The cost changes by at most $\mathcal E_j$, the largest change over all partitions with bins longer than $\alpha$ when cuts move by at most $d$. $\mathcal E_j$ is at most $C_{\alpha,T}(1+\sup|W|)(\omega(d)+\omega(d)^2+d)$, with $W$ taken relative to the start of the block and its modulus of continuity $\omega$ on the block and one cell more. So $\mathbb E\mathcal E_j\to0$ as $\delta\to0$.

*Bad blocks.* Make each maximal run of $r$ bad blocks one bin. The good block before it and the good block after it provide cuts within $d$ of the two ends of the run, and $0$ and $L$ are always cuts. The cost of this bin is at most $\frac{((r+1)T)^3}{12}+\eta^2$. Goodness of blocks depends on neighbours only, so $r$ given blocks are bad with probability at most $p'^{r/2}$. By Cauchy and Schwarz the mean cost of all these bins is at most $\frac LT\sum_rC_Tr^3p'^{r/4}=o(1)L$. A last incomplete block is treated in the same way.

So $D_\lambda\le\sum_j(A_j+\mathcal E_j)+R$ with $\mathbb ER=o(1)L$. The law of large numbers and Markov's inequality give $D_\lambda\le(C_*+4\varepsilon)L$ whp.

*The price $\frac12\Lambda+\frac32\log\Lambda+x$.* By Lemma 2 cells of a fixed length $d$ are not good with probability at most $2\exp(-c\,d\,e^{-x})$. Choose $d=d_x\ge1$ so that this is at most $\frac12$. Take one cut in every good cell with an even number. All bins but the last are longer than 1, so by Lemma 1(ii) the noise is at most $K L$. The cells are independent, so the gaps have geometric tails, and the sum of the cubes of the lengths has mean at most $K_xL$. $\square$

## 5. Proof of Theorem 2

**$\rho>\frac12$.** Merging bins only adds bias, so $B(\hat\sigma_m)\ge B(\hat\pi_\lambda)$. By note 2 this is $(1+o(1))\kappa(\beta\Lambda)^{2/3}L$ with $\beta=2\rho-1$ for $\rho<1$, $\beta=\rho$ for $\rho>1$, and $\beta=1$ for $\rho=1$ (step 1 of the proof of Proposition A). For the upper bound take $m=M_\lambda$, so that no cut is dropped. $W'$ is independent of $\hat\pi_\lambda$, so $\mathbb E[N'(\hat\pi_\lambda)\mid W]=M_\lambda$. By note 2 $M_\lambda=O(L\Lambda^{-1/3})$. So the noise is $o(1)L$. (Here the second half is needed only to give new heights.)

**$\rho=\frac12$.** This is the upper bound of Theorem 3.

**$0\le\rho<\frac12$.** Let $q=1-2\rho$ and $\Lambda'=q\Lambda$. We go through the proof of the theorem in note 1, for the noise $W'$ and the sub-partitions of $\hat\pi_\lambda$, with $\Lambda'$ in place of $\Lambda$. Normalized units are $L\Lambda'^{-1/3}$ and $L\Lambda'^{2/3}$, and $\sigma=\Lambda^{-10}$. The four things that it uses are:

*(N) Noise.* For $e\in(0,1)$ whp all sub-partitions with $k$ bins longer than $\sigma$ and $s$ others have $N'\le(1+e)\Lambda's+e\Lambda'k+o(1)L$. For the long bins this is Lemma 1(1) of note 1. For the short ones let $g$ be a cut of $\hat\pi_\lambda$ or $0$, and let $M'_{g,h}$ be the supremum of $|\eta'_{[g,t]}|$ over $t-g\in[h,2h)$. There are at most $C\Lambda$ scales $h=2^j\delta\le\sigma$. The cuts are independent of $W'$, so given $W$ each $M'_{g,h}$ has the same law with a finite mean, and by (2) of note 1 and Lemma 5
$$\mathbb E\sum_{g,h}\bigl(M_{g,h}'^2-(1+e)\Lambda'\bigr)_+\le L\Lambda^a\delta^{-q}\cdot C\Lambda\cdot\delta^{q(1+e/2)}=o(1)L .$$
A sub-partition has one bin for each of its left ends.

*(X)* $2|X'|\le eB+K_eL$ by Lemma 1, and $K_eL=o(1)\Lambda'^{2/3}L$.

*(B)* $B\ge\frac{(L-\sigma s)_+^3}{12k^2}$, as in note 1.

*(O) Noise on order.* Fix $\epsilon\in(0,q)$ and $d=\delta^{q-\epsilon}$. By Lemma 2 $p\le2\exp(-c\,\delta^{-\epsilon}\Lambda^{-1/2})$, so Lemmas 3 and 4 apply with $Q=2(q-\epsilon)\log\frac1\delta=(1-\frac\epsilon q)\Lambda'$. At the end $\epsilon\to0$.

*Upper bound.* Let $c=(1+3\varepsilon)\Lambda'$ and let $\hat\sigma$ minimize $A'+c\,\#$ over the sub-partitions, $A'=B-N'+2X'$. It is $\hat\sigma_m$ for its own $m$. Compare with the sub-partition of Lemma 3 for $\ell=(6c)^{1/3}$. With (N), (X) and (B) this is word for word the upper bound in note 1, and gives $T_\lambda\le(1+o(1))\frac{(6c)^{2/3}}{12}$, then $\varepsilon\to0$.

*Lower bound.* Let $\mu=m\Lambda'^{1/3}/L$, $k_*=6^{-1/3}$, and let $\mathsf b,\nu$ be the normalized bias and noise of $\hat\sigma_m$, with $\mathsf b+\nu\le1$. If $\mu\le k_*$, Jensen gives $\mathsf b\ge\frac1{12\mu^2}\ge\kappa$. If $k_*\le\mu\le2k_*$, compare with (O) for $u=k_*$ and $j=m-r$: $\mathsf b-\nu\le\kappa-(\mu-k_*)+o(1)$. With $\nu\le\mu-u+o(1)$ from (N), where $u$ is the normalized number of long bins, and (B), $\frac1{12u^2}+u\le\mathsf b+u+o(1)\le\kappa+k_*+o(1)$. The left side has its only minimum $\kappa+k_*$ at $u=k_*$, so $\mathsf b\ge\kappa-o(1)$. If $\mu\ge2k_*$, take (O) with $j=r$ and add any further cuts of $\hat\pi_\lambda$ until there are $m$ bins. This is possible for all $m\le M_\lambda$, and refining never makes the fit worse. So $\mathsf b-\nu\le\kappa-k_*+o(1)=-\kappa+o(1)$, and $\nu\ge\kappa-o(1)$. All bounds are uniform in $m$. $\square$

## 6. Proof of Theorem 3

**Lower bound.** Fix a small $\epsilon$ and let $d=\Lambda^{-(\frac32-b)+\epsilon}$. By Lemma 2 $p\le2\exp(-c\Lambda^\epsilon)$, so $p/d\to0$ and Lemma 4 applies with $Q=(3-2b-2\epsilon)\log\Lambda\to\infty$. Let $\mu=mQ^{1/3}/L$.

If $\mu\le1$, then $B(\hat\sigma_m)\ge\frac{L^3}{12m^2}\ge\frac1{12}Q^{2/3}L$.

If $\mu>1$, take Lemma 4 with $u=\frac12$ and $j=r$, and add further cuts until there are $m$ bins. As refining does not make the fit worse, and with Lemma 1(i),
$$A'(\hat\sigma_m)\le\Bigl(\frac{4}{12}-\frac12+o(1)\Bigr)Q^{2/3}L=-\bigl(\tfrac16-o(1)\bigr)Q^{2/3}L .$$
Also $A'\ge(1-e)B-N'-K_eL\ge-N'-K_eL$. So $N'(\hat\sigma_m)\ge(\frac16-o(1))Q^{2/3}L$.

In both cases the cost is at least $(\frac1{12}-o(1))Q^{2/3}L$, for all $m$ at once.

**Upper bound.** The penalty in the theorem is that of Theorem 4(b) with $M=M_\lambda$. Its minimizer is $\hat\sigma_m$ for its own $m$. By (4) below, whp with an error $o(1)L$, its cost is at most twice $B_\sigma+2X'_\sigma-N'_\sigma+\mathrm{pen}(D_\sigma)$ for every sub-partition $\sigma$. Take $\sigma$ from Lemma 3 with $\ell=(\log\Lambda)^{1/3}$. Then $B_\sigma\le C\ell^2L$, $2X'_\sigma\le\frac12B_\sigma+K_{1/2}L$, and $D_\sigma\le\frac L\ell+1$. By Lemma 5 $\log\frac{M_\lambda}{D}+\frac52\le C_b\log\Lambda$ at $D=\lceil\frac L\ell\rceil+1$, and $D(\log\frac MD+\frac52)$ increases in $D\le M$. So the sum is at most $K_b(\log\Lambda)^{2/3}L$. $\square$

## 7. Proof of Theorem 4

Let $\mathcal F$ be a finite family of partitions with penalties $\mathrm{pen}(\pi)$ that satisfy
$$\Sigma=\sum_{\pi\in\mathcal F}5^{D_\pi/2}e^{-\mathrm{pen}(\pi)/5}\le1 ,\tag{3}$$
and $\hat\pi$ the minimizer of $-\sum Y(I)^2/|I|+\mathrm{pen}$. As in note 1 the first term is $B_\pi-N_\pi+2X_\pi$ up to a term without $\pi$, now with $X_\pi=\int(f-f_\pi)\,dW$. For fixed $\pi$, $X_\pi=\xi_\pi\sqrt{B_\pi}$ with $\xi_\pi$ standard normal and independent of $N_\pi\sim\chi^2_{D_\pi}$, since $f-f_\pi$ is orthogonal to the histograms on $\pi$. With $2|X_{\hat\pi}|\le\frac12B_{\hat\pi}+2\xi_{\hat\pi}^2$ the minimality of $\hat\pi$ gives, for every $\pi\in\mathcal F$,
$$\tfrac12B_{\hat\pi}+N_{\hat\pi}\le B_\pi+2X_\pi-N_\pi+\mathrm{pen}(\pi)+Z,\qquad Z=\sup_{\pi'\in\mathcal F}\bigl(2N_{\pi'}+2\xi_{\pi'}^2-\mathrm{pen}(\pi')\bigr)_+ .$$
$\mathbb Ee^{(2N+2\xi^2)/5}=(1-\frac45)^{-D/2}(1-\frac45)^{-1/2}=5^{(D+1)/2}$. As $x_+\le\frac5{e}e^{x/5}$,
$$\mathbb EZ\le\frac{5\sqrt5}e\,\Sigma\le4.12\,\Sigma,\qquad\Pr(Z>x)\le\sqrt5\,\Sigma\,e^{-x/5} .\tag{4}$$
The cost is at most twice the left side. Taking means, with $\mathbb EX_\pi=0$ and $\mathbb EN_\pi=D_\pi$,
$$\mathbb E(B_{\hat\pi}+N_{\hat\pi})\le2\min_\pi\bigl(B_\pi+\mathrm{pen}(\pi)-D_\pi\bigr)+8.24\,\Sigma .$$

*(a)* Partitions by repeated halving with $D$ bins are binary trees with $D$ leaves, so there are at most the Catalan number $c_{D-1}$ of them. $\sum_{D\ge1}c_{D-1}x^D=\frac{1-\sqrt{1-4x}}2\le\frac12$ for $x\le\frac14$, and here $x=\sqrt5\,e^{-11/5}=0.2478$. So $\Sigma\le\frac12$. The number of levels plays no role. For $f(x)=x$ take bins of length 4: $\frac{16}{12}+\frac{10}4=3.833$ per unit of length.

*(b)* There are $\binom{M-1}{D-1}\le(\frac{eM}D)^D$ sub-partitions with $D$ bins. So $\Sigma\le\sum_D(e\sqrt5\,e^{-5/2})^D=\sum_D0.499^D\le1$. With $J$ families and $5\log J$ more in the penalty, $\Sigma\le1$ still holds. $\square$

*The spike.* Let $g$ be constant on a dyadic interval $J$ of length $w$ inside a bin of length 4, and zero elsewhere. Split this bin along the path to $J$. This adds $\log_2\frac4w$ bins, removes $g$ from the bias and does not raise the bias of the line. So the bound grows by at most $2\cdot10\log_2\frac4w$.

## 8. The local model in simulations

[Code](../sim/lscount/dropcuts.cpp), [output](../sim/lscount/dropcuts.txt). Cuts are on a mesh $\delta/16$. $K$ is the number of candidate bins per unit of length. "Dropped" is the cost after perfect dropping. "Groups" is the number of groups of cuts per unit, where cuts closer than $0.02$ are one group. "Equally spaced" is the cost after perfect dropping from that many equally spaced cuts. "Second half" is the best sub-partition for the fit to the second path, with the best price per bin for each row. Costs are per unit of length of one half. Paths of length 64, 64 and 32, in number 32, 16 and 8. Standard errors in parentheses divide by $R-1$. All entries for one $\delta$ use the same paths. The last row of each block is the best partition of all on these paths with cuts at multiples of $\frac1{64}$. It is above 0.220 because the paths are short with fixed ends, and because of chance.

| $\delta$ | $\rho$ | $K$ | groups | dropped | equally spaced | second half |
|:--|--:|--:|--:|--:|--:|--:|
| $2^{-8}$ | 0.4 | 28.7 | 11.2 | 0.271 (0.014) | 0.316 (0.014) | 2.09 (0.05) |
| | 0.5 | 13.4 | 6.4 | 0.304 (0.014) | 0.346 (0.015) | 1.96 (0.05) |
| | 0.6 | 5.9 | 3.1 | 0.397 (0.015) | 0.401 (0.015) | 1.83 (0.04) |
| | 0.75 | 1.8 | 1.0 | 0.798 (0.026) | 0.579 (0.017) | 1.63 (0.04) |
| | 1 | 0.53 | 0.37 | 1.591 (0.036) | 1.029 (0.031) | 1.79 (0.03) |
| | 1.25 | 0.30 | 0.26 | 2.083 (0.042) | 1.521 (0.034) | 2.12 (0.04) |
| | best of all | | | 0.271 (0.014) | | |
| $2^{-12}$ | 0.4 | 94.8 | 16.8 | 0.232 (0.019) | 0.272 (0.020) | 2.18 (0.09) |
| | 0.5 | 25.1 | 9.0 | 0.264 (0.020) | 0.298 (0.019) | 1.97 (0.05) |
| | 0.6 | 6.0 | 2.7 | 0.405 (0.021) | 0.386 (0.022) | 1.82 (0.07) |
| | 0.75 | 1.0 | 0.53 | 1.121 (0.042) | 0.763 (0.032) | 1.64 (0.05) |
| | 1 | 0.39 | 0.25 | 2.049 (0.058) | 1.560 (0.050) | 2.19 (0.06) |
| | 1.25 | 0.23 | 0.22 | 2.590 (0.073) | 1.998 (0.053) | 2.67 (0.07) |
| | best of all | | | 0.243 (0.019) | | |
| $2^{-16}$ | 0.4 | 256 | 11.7 | 0.308 (0.041) | 0.377 (0.041) | 2.17 (0.08) |
| | 0.5 | 39.5 | 11.9 | 0.342 (0.040) | 0.370 (0.041) | 2.13 (0.08) |
| | 0.6 | 5.2 | 2.4 | 0.533 (0.037) | 0.483 (0.045) | 1.86 (0.08) |
| | 0.75 | 0.69 | 0.39 | 1.409 (0.095) | 1.126 (0.070) | 1.59 (0.07) |
| | 1 | 0.32 | 0.24 | 2.740 (0.182) | 1.824 (0.105) | 2.71 (0.17) |
| | 1.25 | 0.19 | 0.22 | 3.097 (0.203) | 2.063 (0.133) | 3.03 (0.20) |
| | best of all | | | 0.325 (0.040) | | |

What I read from this:

1. **Theorem 1 is visible.** For $\rho\le\frac12$ the dropped cost is within 0.03 of the best partition of all on the same paths. (It can be a little below, since the reference has a mesh.) For $\rho>\frac12$ it grows as $\delta\to0$.
2. **The number of cuts grows as Lemma 2 says.** At $\rho=\frac12$ the lemma gives cuts at least at the rate of $\Lambda^{3/2}$. $K/\Lambda^{3/2}$ is 0.363, 0.371 and 0.378 for the three $\delta$.
3. **The least squares cuts are not special.** From $\rho=0.6$ on, equally spaced cuts are as good or better. For smaller $\rho$ they are worse by 0.03 to 0.07, but there the least squares partition has more cuts than groups.
4. **The V shape of Theorem 2** is there, with its minimum at $\rho\approx0.6$ to $0.75$ and not yet at $\frac12$. Sizes are far from the limit, as in note 2. The second half never brings the cost near 0.22: the least value is 1.6.
5. **In units of the whole sample** the least values 1.63, 1.64 and 1.59 are 2.6, 2.6 and 2.5. (These are half-sample costs times 1.59, without the small change of $\delta$ in units.) The best single price on the whole sample has 2.5, 3.0 and 3.1 for the same $\delta$ in the referee's runs, with a coarser mesh. So the split rule, with both prices at their best, gains nothing at $2^{-8}$ and about a fifth at $2^{-16}$. Dyadic trees with one sample have 1.43, 1.42 and 1.50 at the price 6, and equal bins of the best width 0.825.

*The mesh matters at $\rho=\frac12$.* With cuts on a mesh $\delta$ only, a block has a bounded number of short intervals, and Lemma 2 has $\Lambda^{-1/2}$ in place of $\Lambda^{3/2}$. The threshold for the density of cuts is then $b<-\frac12$, not $\frac32$. The referee's simulation had this mesh. That is why its dropped cost at $\rho=\frac12$ (0.51, 0.45 and 0.39) was higher.

## 9. Samples: a slope and a small spike

[Code](../sim/lscount/spike.cpp), [output](../sim/lscount/spike.csv). Three densities on $[0,1]$:

* **slope**: $\frac12+x$,
* **bump**: $0.95\,(\frac12+x)+0.05\cdot N(0.4,\,0.005^2)$, a smooth narrow spike of height about 4,
* **box**: $0.98\,(\frac12+x)+0.02\cdot U[0.3717,0.3767]$, a spike with jumps of height 4.

The loss $\int(\hat f-f)^2$ is divided by $n^{-2/3}\int(f|f'|)^{2/3}$, where for the box the jumps do not count in the integral. The rules:

* **RMG irregular**: the maximum of the likelihood minus $\log\binom{n-1}{D-1}+(D-1)+(\log D)^{5/2}$ over the partitions with cuts at observations and least width $\frac1n$, over 12 prices from $\log n$ to $4\log n$. **RMG combined**: this one or the best equal bins with the penalty $(D-1)+(\log D)^{5/2}$ (**Birgé and Rozenholc**), whichever has the larger value. The search of the R package gives nearly the same numbers, see the output.
* **Split**: the first half gives the maximum likelihood partition with a price $c\log\frac n2$. $c=\frac23$ is the analogue of $\frac12\Lambda$. The second half chooses the sub-partition with the largest likelihood minus $\log\binom{M-1}{D-1}+(D-1)+(\log D)^{5/2}$, where $M$ is the number of bins of the first partition. "All prices" lets the second half choose also $c$ among $\frac12$, $\frac23$, $0.8$, 1, $\frac43$ and 2 (without $\frac12$ for $n=10^5$). Heights are from the second half, or from the whole sample.
* **Split, no penalty**: heights from the first half, judged by the squared error on the second half. This needs no penalty. The heights of the final histogram are from the whole sample.
* **Dyadic tree**: maximum likelihood, price 6 per bin in units of $\chi^2$. I fixed the 6 from the local model, before these runs.
* **Pilot rule** of [one-rule.md](one-rule.md): the histogram closest to a Gaussian kernel estimate with a cross-validated bandwidth, here with cuts on a grid of $\frac1{2048}$ and bandwidths down to $\frac1{2048}$. It has the constant 0.22 in the limit for $f\in H^1$, so for the first two densities. I took it as the project's rule since it is the easiest to compute. The penalized rule of penalized-sharp.md was not run.
* **Oracles**: the best partition with $f$ known (cuts at every observation, for $n=10^5$ at every tenth), the best equal bins, and the best of the 12 prices.

Mean loss, with standard errors that divide by $R-1$, from 400, 60 and 8 samples (4 for the slope at $n=10^5$, where the errors are rough). "Heights from all" means from the whole sample.

**Bump**

| | $n=10^3$ | $n=10^4$ | $n=10^5$ |
|:--|--:|--:|--:|
| RMG irregular | 1.58 (0.03) | 2.22 (0.06) | 2.47 (0.07) |
| RMG combined | 1.66 (0.03) | 2.22 (0.06) | 2.47 (0.07) |
| equal bins, Birgé and Rozenholc | 4.04 (0.01) | 4.08 (0.06) | 4.67 (0.20) |
| split, all prices | 1.90 (0.04) | 2.56 (0.07) | 2.94 (0.21) |
| the same, heights from all | 1.81 (0.04) | 2.44 (0.07) | 3.31 (0.22) |
| split, $c=\frac23$ | 2.17 (0.05) | 2.65 (0.07) | 2.66 (0.13) |
| the same, heights from all | 2.06 (0.05) | 2.44 (0.07) | 2.49 (0.16) |
| split, $c=\frac23$, no penalty | 2.09 (0.05) | 2.23 (0.08) | 2.48 (0.16) |
| dyadic tree | 1.25 (0.02) | 1.47 (0.04) | 1.36 (0.08) |
| pilot rule | 2.53 (0.02) | 1.77 (0.06) | 1.31 (0.04) |
| *oracles:* over prices | 1.40 (0.02) | 1.84 (0.04) | 2.27 (0.09) |
| perfect dropping, $c=\frac23$ | 1.40 (0.03) | 1.53 (0.04) | 1.76 (0.13) |
| equal bins | 2.24 (0.01) | 3.13 (0.02) | 3.32 (0.05) |
| best partition | 0.28 (0.01) | 0.24 (0.01) | 0.26 (0.02) |

**Box**

| | $n=10^3$ | $n=10^4$ | $n=10^5$ |
|:--|--:|--:|--:|
| RMG irregular | 4.68 (0.13) | 3.01 (0.08) | 2.72 (0.15) |
| RMG combined | 6.24 (0.14) | 3.01 (0.08) | 2.72 (0.15) |
| equal bins, Birgé and Rozenholc | 8.95 (0.02) | 17.65 (0.60) | 13.81 (0.11) |
| split, all prices | 6.12 (0.15) | 4.21 (0.19) | 3.49 (0.27) |
| the same, heights from all | 5.78 (0.14) | 3.93 (0.18) | 3.49 (0.23) |
| split, $c=\frac23$ | 6.97 (0.17) | 4.36 (0.20) | 3.32 (0.21) |
| the same, heights from all | 6.59 (0.15) | 4.00 (0.19) | 3.05 (0.15) |
| split, $c=\frac23$, no penalty | 6.28 (0.15) | 3.99 (0.18) | 3.33 (0.20) |
| dyadic tree | 8.10 (0.09) | 5.47 (0.21) | 2.85 (0.26) |
| pilot rule | 9.52 (0.09) | 18.00 (0.20) | 24.69 (0.94) |
| *oracles:* over prices | 3.75 (0.09) | 2.74 (0.08) | 2.58 (0.18) |
| perfect dropping, $c=\frac23$ | 3.92 (0.10) | 2.28 (0.15) | 1.39 (0.11) |
| equal bins | 8.45 (0.01) | 11.17 (0.12) | 13.79 (0.11) |
| best partition | 1.19 (0.04) | 0.60 (0.04) | 0.79 (0.08) |

**Slope**

| | $n=10^3$ | $n=10^4$ | $n=10^5$ |
|:--|--:|--:|--:|
| RMG irregular | 2.12 (0.03) | 2.56 (0.07) | 2.94 (0.23) |
| RMG combined | 1.01 (0.02) | 1.03 (0.04) | 0.89 (0.11) |
| equal bins, Birgé and Rozenholc | 1.01 (0.02) | 1.03 (0.04) | 0.89 (0.11) |
| split, all prices | 2.31 (0.04) | 2.87 (0.09) | 3.05 (0.30) |
| the same, heights from all | 2.14 (0.03) | 2.73 (0.10) | 3.63 (0.56) |
| split, $c=\frac23$ | 2.36 (0.04) | 2.85 (0.10) | 3.24 (0.13) |
| the same, heights from all | 2.19 (0.04) | 2.65 (0.09) | 3.14 (0.13) |
| split, $c=\frac23$, no penalty | 1.95 (0.05) | 2.27 (0.12) | 2.53 (0.45) |
| dyadic tree | 1.30 (0.03) | 1.35 (0.05) | 1.28 (0.12) |
| pilot rule | 0.43 (0.02) | 0.35 (0.03) | 0.30 (0.03) |
| *oracles:* over prices | 1.64 (0.03) | 2.06 (0.06) | 2.40 (0.12) |
| perfect dropping, $c=\frac23$ | 0.74 (0.01) | 0.77 (0.03) | 0.72 (0.05) |
| equal bins | 0.53 (0.01) | 0.59 (0.02) | 0.65 (0.05) |
| best partition | 0.18 (0.01) | 0.20 (0.01) | 0.20 (0.01) |

What I read from this:

1. **The split rules do not beat RMG on the whole sample.** With a penalty they are worse in every column, though for the bump at $n=10^5$ and the first price $c=\frac23$ only within the errors (2.49 against 2.47). At $n=10^5$ on the same samples "all prices" is worse by 0.47 (0.15) for the bump and 0.77 (0.32) for the box. The version without a penalty is about equal for the bump from $n=10^4$ on, a bit better for the slope and worse for the box.
2. **RMG combined pays on the slope to get the spike**, as the issue expected. For the bump and the box it takes the irregular histogram from $n=10^4$ on, with 2.2 to 3.0, about ten times the loss of the best partition for the bump. At $n=10^3$ it sometimes takes equal bins, which is worse for the box (6.24 against 4.68).
3. **Dyadic trees are better for the smooth spike and worse for the box at small $n$.** For the bump they have 1.25 to 1.47 against 1.6 to 2.5 for RMG, with a difference of $-1.11$ (0.10) at $n=10^5$ on the same samples. For the box each jump costs many bins. They lose clearly at $10^3$ and $10^4$ and are equal within errors at $10^5$. On the slope they are better than RMG irregular and worse than equal bins.
4. **The pilot rule is the best by far on the slope** (0.30 to 0.43) and, for the bump, at $n=10^5$ (1.31, equal to the tree within errors), where it is still far from its limit 0.22. For the bump at $10^3$ and for the box it is bad: one bandwidth cannot serve a slope and a spike. So the theorem for $H^1$ says little about spikes at these $n$.
5. **Perfect dropping** from the first half has 1.4 to 1.8 for the bump. That is not near the best partition (0.24 to 0.28). The analogue of $\frac12\Lambda$ gives too few candidate cuts in samples of this size: 13 to 114 bins on average.
6. **All data rules are far from the best partition with a spike.** The best of them has at least 3 times its loss in every column with a spike.

**Check of the tree.** A first version of the program had an error in the tree (a comparison of rounded numbers split bins without need) and gave a loss for the slope that grew with $n$. A second [program](../sim/lscount/dyadic.cpp) written for this check ([output](../sim/lscount/dyadic.txt)) found it. After the repair both agree. For the slope and the price 6 it has 1.33, 1.36, 1.30 and 1.27 for $n=10^3,\dots,10^6$ (errors 0.01 to 0.03), so the loss is bounded as Theorem 4 suggests, although the theorem is not for samples. At the price 4 with least width $\frac1n$ the loss grows slowly, from 1.5 to 2.2.

**To run.**

```
g++ -O3 -march=native -std=c++17 dropcuts.cpp -o dropcuts
MESH=16 ./dropcuts 64 12 16 42 .4 .5 .6 .75 1 1.25    # L, log2(1/delta), paths, seed, rho
g++ -O3 -march=native -ffast-math -std=c++17 spike.cpp -o spike
./spike 10000 60 22 2    # n, samples, seed, density (0 slope, 2 bump, 3 box)
g++ -O3 -march=native -std=c++17 dyadic.cpp -o dyadic
./dyadic 10000 400 2 1   # n, samples, seed, least width times n
```

The seeds of `spike` are $10+d$ for $n=10^3$, $20+d$ for $10^4$, and $31,\dots,38$ with one sample each for $10^5$ (31 to 34 for the slope), where $d$ is the number of the density.

## 10. Open, and the weakest point

* **A first price at which everything is bounded.** By the end of Theorem 1 the gaps between cuts are bounded at $\lambda=\frac12\Lambda+\frac32\log\Lambda+x$. If also $\mathbb EM_\lambda\le KL$ with $K$ independent of $\delta$, then Theorem 4(b) gives a bounded cost for the natural rule, and with the version for $J$ prices one need not know the right price. I expect this, but Lemma 5 gives only a power of $\Lambda$. So Theorems 2 and 3 do not exclude a well tuned first price in the window from $\frac12\Lambda+\frac32\log\Lambda$ to $(\frac12+o(1))\Lambda$. Even if it works, its candidates would be nearly a random set of about one cut per unit of length, and the rule needs the price up to $O(1)$.
* **The rule without a penalty**, with heights from the first half and a judgment by the second, is not covered by Theorem 2. A first look at the extremes suggests the same order $(\log)^{2/3}$ with another constant. Not proved.
* **Samples.** Everything proved here is for Brownian motion. For counts nothing is proved, and the unit of length changes with $x$, so that no single price is at $\frac12\Lambda$ everywhere.
* **Constants.** The true constant of dyadic trees at each price, and the constant in Theorem 3.
* **Literature.** I did not search for this note.

**The weakest point** is Lemma 5. It uses Lemma 4 of note 2 with an error of order $\log\Lambda$ per bin in place of $\epsilon\Lambda$. I went through that proof again and listed the changes, but did not write it out in full. The upper bound of Theorem 3 needs this sharper form. For Theorem 2 the refereed form is enough: it gives $M_\lambda\le L\delta^{-(1-2\rho)-\epsilon}$ for every $\epsilon>0$, which is all that the proof for $\rho<\frac12$ uses, and at $\rho=\frac12$ the penalty of Theorem 4(b) then costs at most $K(\epsilon\Lambda)^{2/3}$ per unit of length. Theorems 1 and 4 and the lower bound of Theorem 3 do not use it. The simulations in section 9 at $n=10^5$ have only 8 samples (4 for the slope).
