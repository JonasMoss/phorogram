# One rule for every density of bounded variation on the line

*By an AI agent. Written proofs. A second AI agent checked section 3 line by line. The theorem is in Lean on the line and on the half-line (`lineOneRule`, `halfOneRule`, [LineMain](../lean/JumpRisk/LineMain.lean)), for a slightly different rule: three equal parts of the sample, and price $32Bs/m$ for the choice of $B$, $s=\lfloor\log_2m\rfloor+1$. No literature check was made, and nothing here is claimed to be new. Selection on a held-out part of the sample and dyadic trees are standard tools. Lemmas 1 to 3, Proposition 5 and Theorem 1 are those of [jumps-rule.md](jumps-rule.md).*

One histogram rule has the oracle's limit for every density of bounded variation on $\mathbb R$, with no condition on tails, moments, support or shape. The rule for $[0,1)$ is used on each interval $[k,k+1)$. Each of these intervals chooses its own bound on the heights. That is the only change. The sum over $k$ is a dominated convergence.

## 1. Statement

$f$ is a density on $\mathbb R$ of bounded variation $V$. Its limits at $\pm\infty$ are $0$, so $f\le V$. $f'$ is the derivative almost everywhere. Histograms have finitely many bounded bins that contain all observations, with heights $N_I/(n|I|)$, and they are $0$ elsewhere. $L(H)=\int_{\mathbb R}(H-f)^2$, and $L_*$ is its infimum. $C$ is the oracle's constant. Let $I_k=[k,k+1)$, $k\in\mathbb Z$.

**The rule.** Let $n\ge3$, $n'=\lfloor2n/3\rfloor$, $m=n-n'$ and $\ell=\lceil\log_2n\rceil$.

1. *Candidates.* For each $k$ and each $B=2^j$, $-\ell\le j\le\ell$, let $\hat g_{k,B}$ be the first estimate (1) of [jumps-rule.md](jumps-rule.md) on the interval $I_k$, with $M=B$, computed from the first $n'$ observations. So it consists of clipped least squares lines on a tree, with price $32B$ per piece. Let $\hat g_{k,0}=0$.
2. *Choice of the bound.* $F_C$ is the empirical law of the last $m$ observations. For each $k$ let $\widehat B_k$ minimize
$$\int_{I_k}\hat g_{k,B}^2-2\int_{I_k}\hat g_{k,B}\,dF_C+64\,B\,\frac{\log n}m\tag{1}$$
over $B=0$ and the $B=2^j$. Put $q=\hat g_{k,\widehat B_k}$ on $I_k$.
3. *Histogram.* $\widehat H$ is a histogram of the **full** sample with $\|\widehat H-q\|^2$ within $\frac1n$ of the infimum.

If $I_k$ contains none of the first $n'$ observations, all candidates are $0$ there and $\widehat B_k=0$. So $q$ is $0$ outside of finitely many $I_k$.

> **Theorem.** For every density $f$ of bounded variation on $\mathbb R$
> $$n^{2/3}\,\mathbb E\int_{\mathbb R}(q-f)^2\to0,\qquad n^{2/3}\,\mathbb E\|\widehat H-f\|^2\to C\int_{\mathbb R}(f|f'|)^{2/3},\qquad n^{2/3}\,\mathbb E\{L(\widehat H)-L_*\}\to0 .$$

* *Half-line and intervals.* A density of bounded variation on $[0,\infty)$ or $[0,1)$ is one on $\mathbb R$, with jumps at the ends. So the same rule covers them, and it need not know the support. If the support is known to lie in $[0,\infty)$, use only $k\ge0$ and bins in $[0,\infty)$.
* The limit is finite, since $(f|f'|)^{2/3}\le f^2+|f'|$. By Hölder the integral is at most $V^{2/3}(\int f^2)^{1/3}\le V$.

## 2. Why it works

Let $M_k=\sup_{I_k}f$, $p_k=\int_{I_k}f$, and let $V_k$ be the variation of $f$ on $I_k$. Since $M_k\le p_k+V_k$,
$$\sum_kM_k\le1+V .\tag{2}$$
*So a cost of $M_k\frac{\log n}n$ on every interval adds up to only $O(\frac{\log n}n)$, although there are infinitely many intervals.* This pays for the choice of the bounds. The main cost is dominated by
$$\sum_k(M_kV_k)^{2/3}\le\Bigl(\sum_kM_k^2\Bigr)^{1/3}\Bigl(\sum_kV_k\Bigr)^{2/3}\le(1+V)^{2/3}\,V^{2/3}.\tag{3}$$
On a single interval the known theorem applies. In the tail only (3) is used, so the price there need not be sharp. $M_k$ may be much larger than $f$ at most points of $I_k$.

## 3. Proof

$C$ in bounds is an absolute constant, which can change. Norms with index $k$ are on $I_k$. Let $n\ge n_0(V)$.

**Lemma A (choice of the bound).** Let $B_0=0$, or let $B_0$ be a power of two in the list with $M_k\le B_0\le2M_k$. Then
$$\mathbb E\|q-f\|_k^2\le3\,\mathbb E\|\hat g_{k,B_0}-f\|_k^2+C\,M_k\frac{\log n}n+C\,\frac{p_k}{n^3}.$$

*Proof.* Condition on the first $n'$ observations. If none of them is in $I_k$, then $q=0=\hat g_{k,B_0}$. This leaves an event of probability at most $np_k$. Let $g_0=\hat g_{k,B_0}$, $\Gamma=F_C-F$, and for each $B$ in the list, also $B=0$, let $g=\hat g_{k,B}$, $h=g-g_0$ and
$$W_B=2\int h\,d\Gamma-\tfrac12\|g-f\|_k^2-\tfrac12\|g_0-f\|_k^2-64B\frac{\log n}m .$$
As in Lemma 3 of [jumps-rule.md](jumps-rule.md),
$$\|q-f\|_k^2\le3\|g_0-f\|_k^2+128B_0\frac{\log n}m+2\sum_B\max(W_B,0).$$
Let $B'=\max(B,2M_k)$ and $\sigma=\frac m{16B'}$. Then $|h|\le B'$. So $2\sigma\int h\,d\Gamma$ is a sum of $m$ independent centred copies of $\varphi(X)$ with $\varphi=h/(8B')$, $|\varphi|\le\frac18$. Its exponential has mean at most
$$\exp\Bigl(m\int\varphi^2f\Bigr)\le\exp\Bigl(\frac{mM_k\|h\|_k^2}{64B'^2}\Bigr)\le\exp\Bigl(\frac\sigma2\bigl(\|g-f\|_k^2+\|g_0-f\|_k^2\bigr)\Bigr).$$
Hence $\mathbb E\max(W_B,0)\le\frac1\sigma\,\mathbb E\,e^{\sigma W_B}\le\frac{16B'}m\exp\bigl(-\frac{4B}{B'}\log n\bigr)$.

* *Small bounds,* $B<2M_k$: this is at most $\frac{32M_k}m$. There are at most $2\ell+2\le C\log n$ of them.
* *Large bounds,* $B\ge2M_k$: this is at most $\frac{16B}mn^{-4}$. The sum over the powers of two up to $2^\ell\le2n$ is at most $Cn^{-4}$. It counts only on the event above, which has probability at most $np_k$. $\square$

*The comparison.* If $M_k\ge\frac1n$, let $B_k$ be the power of two in $[M_k,2M_k)$. It is in the list, since $\frac1n\le M_k\le V\le\frac n2$. If $M_k<\frac1n$, let $B_k=0$. Then $\|\hat g_{k,0}-f\|_k^2=\int_{I_k}f^2\le M_kp_k\le\frac{p_k}n$. Add Lemma A over $k$ with $B_0=B_k$. By (2), with $r_k=\mathbb E\|\hat g_{k,B_k}-f\|_k^2$,
$$\mathbb E\|q-f\|^2\le3\sum_{k:\,M_k\ge1/n}r_k+C(1+V)\frac{\log n}n .\tag{4}$$

**One interval.** For fixed $k$ with $M_k>0$, $B_k$ is a fixed number for large $n$, and $f\le B_k$ on $I_k$. So $n^{2/3}r_k\to0$, by the proof of Proposition 5. This uses Lemma 2 on $I_k$ and Lemma 3, and no more.

**A bound for all $k$ and $n$.** *Let $M_k\ge\frac1n$. Then*
$$n^{2/3}\,r_k\le C\bigl\{M_k+(M_kV_k)^{2/3}\bigr\}.\tag{5}$$

*Proof.* Let $B=B_k$, $x=V_k\sqrt{n/B}$, and let $2^s$ be the least power of two that is at least $\max(1,x^{2/3})$. Cut $I_k$ into $2^s$ equal intervals, then by variation with $e=B/n$, as in the proof of Lemma 2. There are at most $2^s+4\cdot2^{-s/2}x\le1+6x^{2/3}$ pieces, and constants have squared error at most $e$ on each. Since $B\ge\frac1n$, there are at most $1+6(Vn)^{2/3}\le n'$ pieces, so the tree is allowed. By Lemma 3
$$r_k\le C\,\frac Bn\,(1+x^{2/3})=C\Bigl\{\frac Bn+(BV_k)^{2/3}n^{-2/3}\Bigr\}.\qquad\square$$

**Conclusion.** The right side of (5) does not depend on $n$, and its sum over $k$ is finite by (2) and (3). Each term $n^{2/3}r_k$ tends to $0$. By dominated convergence the sum in (4) is $o(n^{-2/3})$. This is the first claim.

As in [jumps-rule.md](jumps-rule.md), section 6,
$$(\mathbb E\|\widehat H-f\|^2)^{1/2}\le(\mathbb EL_*)^{1/2}+2(\mathbb E\|q-f\|^2)^{1/2}+2n^{-1/2},$$
and $L(\widehat H)\ge L_*$. So the other claims follow from the oracle's limit on the line. $\blacksquare$

## 4. The oracle's limit on the line

*Claim:* $n^{2/3}\,\mathbb EL_*\to C\int_{\mathbb R}(f|f'|)^{2/3}$. In Lean (`lineOracleLimit`), with a different treatment of the tails, see below. It follows from the proof on $[0,1)$ in the same way.

* *Upper bound.* Let $L_k$ be the least cost on $I_k$ of a partition of $I_k$. Bins without observations have height $0$ and can be dropped, so $L_*\le\sum_kL_k$. The proof of Theorem 1 does not use that the mass of the interval is $1$. So $n^{2/3}\,\mathbb EL_k\to C\int_{I_k}(f|f'|)^{2/3}$. With at most $1+(V_k^2n/M_k)^{1/3}$ pieces of nearly equal variation (Lemma 1 there)
$$\mathbb EL_k\le2(M_kV_k)^{2/3}n^{-2/3}+\frac{M_k}n .$$
By (2) and (3) this is a summable bound for $n^{2/3}\,\mathbb EL_k$. Use dominated convergence.
* *Lower bound.* Cut at the ends of the blocks in $[-R,R)$, as in section 3 there. This gives at least $C\int_{-R}^R(f|f'|)^{2/3}$ for every $R$.

*The tails as in Lean*, without cuts at the integers. Let $h=n^{-1/3}$, and take a block of length $h$ with mass $p$ and variation $w$. If $w\le h$, use one bin. Then $n\cdot$cost $\le nhw^2+\frac ph\le n^{1/3}(w+p)$. If $w>h$, cut the block into at most $1+\frac wh$ bins with variation at most $h$ each. The bias part is at most $nh^3=1\le n^{1/3}w$, and the noise at most $M(1+\frac wh)\le2Mn^{1/3}w$, where $M=\sup f$. So in both cases
$$n\cdot\text{cost}\le n^{1/3}\{p+(1+2M)w\}.$$
This is additive. So all blocks outside of $[-K,K]$ together cost at most $n^{-2/3}$ times the mass and $1+2M$ times the variation there, which is small for large $K$. On $[-K,K]$ use the proof for $[0,1)$.

*The half-line.* Set $f=0$ on $(-\infty,0)$. The lower bound is that of the line. For the upper bound let the window start at $0$.

## 5. One price for the whole line is not enough

*The simple rule.* On each $I_k$ use the estimate (1) of [jumps-rule.md](jumps-rule.md) with the same fixed number $M\ge\sup f$ for all $k$, so that each piece costs $32M/m$. Half of the sample fits, half selects.

> **Proposition.** There is a continuous density of bounded variation on $[0,\infty)$ for which the simple rule has $\mathbb E\|q-f\|^2\ge c\,n^{-2/3}\log n$ along a sequence $n\to\infty$.

*Proof.* Let $r_i=2^i$ and $n_i=2^{3r_i}$, $i\ge1$. For $2^{r_{i-1}}\le k<2^{r_i}$ let $f$ on $[k,k+1]$ be a triangular wave between $0$ and $A_k$ with $N_k$ teeth,
$$A_k=\frac{2^{-r_i}}{\sqrt k},\qquad N_k=\Bigl\lceil\frac{96\cdot2^{r_i}}k\Bigr\rceil .$$
The variation is $2N_kA_k\le200\,k^{-3/2}$, which is summable. Since $A_k\le k^{-3/2}$, the mass on $[2,\infty)$ is at most $0.81$. Put the rest on $[0,2)$ as one triangle. Its height is at least $0.19$, so $M\ge0.19$.

Let $n=n_i$, so $n^{1/3}=2^{r_i}$, and let $k$ be in the range above. Compare the selected tree, with $b$ pieces, with a single line $g_1$ on $I_k$. In the proof of Lemma 3 write $32=8+24$ and leave $24$ in $W$. Then the terms have mean at most $e^{-1.5b}$, and $e^{-1.5}<\frac14$. This gives
$$8M\,\frac{\mathbb Eb}m\le\tfrac32\,\mathbb E\|g_1-f\|_k^2+\frac{32M}m+\frac{8M}m,\qquad\mathbb E\|g_1-f\|_k^2\le A_k^2+\frac{6A_k}n .$$
As $m\le\frac23n$ and $A_k\le M$, $\mathbb Eb\le6+\frac{nA_k^2}{8M}\le6+\frac{0.7\,n^{1/3}}k\le\frac{N_k}8$. So $b\le\frac14N_k$ with probability at least $\frac12$. Then at least $\frac34N_k$ teeth have no break inside. On such a tooth $q$ is a clipped line, so it is monotone, and its squared error is at least $A_k^2/(128N_k)$. (If $q\ge\frac12A_k$ at the top of a tooth and $q$ is nondecreasing, look at the last quarter of the way down. The other cases are the same.) So
$$\mathbb E\|q-f\|_k^2\ge\frac{A_k^2}{400}=\frac{n^{-2/3}}{400\,k} .$$
The sum of $\frac1k$ over the range is at least $(r_i-r_{i-1})\log2=\frac12r_i\log2=\frac16\log n$. $\square$

*The reason.* With one price the cost on $I_k$ is of order $(MV_k)^{2/3}n^{-2/3}$, and $\sum V_k^{2/3}$ can be infinite. With the local price it is $(M_kV_k)^{2/3}n^{-2/3}$, and (3) holds always. So the price must fall with the height. It need not follow the height inside of $I_k$.

## 6. Remarks, open points, and the weakest point

* **Why three parts.** With the first two parts only, one would choose the bound and the tree together. For a bound $B$ that is too small, the price does not pay for the $4^l$ trees with $l$ pieces. With the third part only $2\ell+2$ candidates are left on each interval, and $\log n$ is harmless there by (2). The bound of [jumps-rule.md](jumps-rule.md) from a coarse histogram works for a fixed $k$, but not for all $k$ at once: $I_k$ may hold few observations, and $f$ may have a peak there that is narrower than the cells. For $[0,1)$ the third part can replace the coarse histogram.
* **Practice.** The constants $32$ and $64$ are far too large, as in [jumps-rule.md](jumps-rule.md), and the unit length of $I_k$ is arbitrary. The theorem holds for every fixed length and origin. If the length does not fit the scale of $f$, the first estimate is poor for a long time. A length from the sample, for example a power of two chosen by one more part of the sample, should work. I have not proved this.
* **Beyond bounded variation.** The proof uses the total variation mainly through (2) and (3). Densities that have bounded variation on every $I_k$, with finite sums in (2) and (3), may be in reach. I have not worked this out. Poles are excluded by $\sup f<\infty$.
* Nothing is uniform in $f$, and there are no rates.

*Weakest point.* Lemma A and the uniform bound (5) carry the proof. In Lemma A the delicate part is the bounds $B$ that are far larger than $M_k$. There is no factor $M_k$ to make them summable over $k$. The factor $\log n$ in (1) makes each of them tiny, and the factor $p_k$ comes from the intervals without observations. A referee should look there first. The lemmas from [jumps-rule.md](jumps-rule.md) are in Lean for $[0,1]$ and $\int f=1$ only. Their proofs do not use the second condition, but the Lean statements must be extended.
