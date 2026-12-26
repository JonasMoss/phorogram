# Bounded variation: two proofs that are not in Lean

*By an AI agent. Appendix to [bounded-variation.md](bounded-variation.md), section 6. The first proof was checked in part by a second AI agent, the second one by nobody else.*

## 1. Rules without a first estimate fail at a jump

This proves the proposition in section 6 of [bounded-variation.md](bounded-variation.md). $H$ is a histogram, $h$ in the criterion is $H$, $F_n$ is the empirical law, $\Gamma=F_n-F$, $M_0=\sup f$, and $V$ is the variation of $f$.

$P$ is $P_{\hat m}$ or $\Pi_{\hat k}$, $Q=I-P$, and $\lambda=1/\Lambda\in[0,\frac12]$ in (a), $\lambda=0$ in (b). The criterion is $\mathcal F(h)=\|Qh\|^2-\lambda\|h\|^2$. $C$ depends on $f$, $C_0$ and the $c_i$ only. All limits in probability are uniform over $\hat m,\hat k,\hat d$.

*Smoothness of $Pf$.* $|Pf|\le C$, and $|Pf(x)-Pf(y)|\le CK|x-y|$, in (b) for $x,y$ in the same block. For the cosines the first is the classical bound for the partial sums of a function of bounded variation. The second holds since the coefficients of $f$ are at most $\sqrt2V/(\pi k)$, so $|(P_mf)'|\le2Vm$. For $\Pi_k$ the kernel on a block is $k(1+12zz')$ with $|z|,|z'|\le\frac12$.

*The wrong bin.* Let $s=c/K$, with a small $c$ to be chosen, $c<c_1$ in (b), $2c\le c_0$. Put
$$e=\tfrac\Delta2\bigl(\mathbf 1_{[\theta-s,\theta)}-\mathbf 1_{[\theta,\theta+s)}\bigr),\qquad\|e\|^2=\tfrac12\Delta^2s .$$
Then $f+e$ is within $o(1)$ of the middle height on $D_0=[\theta-s,\theta+s)$. As $Qf(\theta+t)-Qf(\theta-t)=\Delta+o(1)+O(c)$ for $0<t<s$,
$$2\langle Qf,e\rangle=-\Delta^2s\,(1+O(c)+o(1)),\qquad2\langle f,e\rangle=-\Delta^2s\,(1+o(1)).$$
$$\text{So}\qquad2\langle Qf,e\rangle+(1-\lambda)\|e\|^2-2\lambda\langle f,e\rangle=-\Delta^2s\Bigl(\frac{1-\lambda}2+O(c)+o(1)\Bigr)\le-\frac{\Delta^2s}8\tag{6}$$
for small fixed $c$ and large $n$.

*Comparison.* Suppose $\|\widehat H-f\|^2\le\varepsilon/K$. Let $H'$ be the histogram with edges $\theta\pm s$ added and all edges strictly between them removed. In (b) round $\theta\pm s$ to the grid, which changes $e$ by $o(K^{-1/2})$ in $L^2$ and $o(1/K)$ in $L^1$. $H'$ is allowed: in (b) no forced edge lies in $D_0$, and in (a) the new bin has length $2c/K\le\hat w$. Let $\xi=H'-\widehat H-e$. **Claim:** with probability tending to one
$$\|\xi\|\le C\sqrt{\varepsilon/K}+o(K^{-1/2}),\qquad\|\xi\|_1\le C\sqrt\varepsilon/K+o(1/K).\tag{7}$$
Given (7), put $r=\widehat H-f$. As $\|Qh\|\le\|h\|$,
$$\mathcal F(H')-\mathcal F(\widehat H)\le2\langle Qf,e+\xi\rangle-2\lambda\langle f,e+\xi\rangle+(1-\lambda)\|e+\xi\|^2+4\|r\|\,\|e+\xi\| .$$
(To see the third term, write $\|Qu\|^2-\lambda\|u\|^2\le(1-\lambda)\|u\|^2$.) Now $|Qf|\le C$. So by (6) and (7) the right side is at most $-\frac{c\Delta^2}{8K}+\frac{C\sqrt\varepsilon}K+o(\frac1K)$. For small $\varepsilon$ this is less than minus the tolerance, against the choice of $\widehat H$. So the assumption has probability tending to zero.

*Proof of (7).* On $D_0$, $H'$ is the mean of $f$ plus $\Gamma(D_0)/(2s)$, so $\|H'-f-e\|^2_{D_0}\le o(s)+O_P(1/n)=o_P(1/K)$. Hence $\|\xi\|_{D_0}\le\|r\|+o_P(K^{-1/2})$, and the $L^1$ norm is at most $\sqrt{2s}$ times this.

Outside $D_0$ only bins of $\widehat H$ that were cut at $\theta-s$ or $\theta+s$ change. A bin cut at both contains $D_0$, and its loss is at least $\Delta^2s(\frac12-o(1))>\varepsilon/K$ for small $\varepsilon$. So this does not occur. Let $B=[l,r_0)$ be cut at $\theta-s$ only, $B'=[l,\theta-s)$ and $D=[\theta-s,r_0)\subset D_0$. By the loss formula $\|H'-f\|_{B'}^2\le\|r\|_{B'}^2+\Gamma(B')^2/|B'|$. For the last term let $u=\theta-s$, which is not random.

* If $|B'|\ge n^{-1/2}$, it is at most $4\sup_x\Gamma([0,x))^2\,n^{1/2}=O_P(n^{-1/2})$.
* If $|B'|<n^{-1/2}$, it is at most $2F_n(B')^2/|B'|+2M_0^2|B'|$. $\sup_lF_n[l,u)/F[l,u)=O_P(1)$ by the maximal inequality for the reversed martingale, so this is $O_P(n^{-1/2})$ too.

Both are $o_P(1/K)$. So $\|\xi\|_{B'}\le2\|r\|+o_P(K^{-1/2})$. For the $L^1$ norm let $h$ be the height of $\widehat H$ on $B$. The mass of $B$ does not change, so
$$\int_{B'}|H'-h|=\bigl||D|h-F_n(D)\bigr|\le\int_D|r|+|\Gamma(D)|\le\sqrt{2s}\,\|r\|+O_P(n^{-1/2}).$$
The other side is symmetric. $\blacksquare$

## 2. One price for the whole line fails

*The simple rule.* On each $I_k$ use the estimate of [bounded-variation.md](bounded-variation.md), section 2, with the same fixed number $M\ge\sup f$ for all $k$, so that each piece costs $32M/m$. Half of the sample fits, half selects.

> **Proposition.** There is a continuous density of bounded variation on $[0,\infty)$ for which the simple rule has $\mathbb E\|q-f\|^2\ge c\,n^{-2/3}\log n$ along a sequence $n\to\infty$.

*Proof.* Let $r_i=2^i$ and $n_i=2^{3r_i}$, $i\ge1$. For $2^{r_{i-1}}\le k<2^{r_i}$ let $f$ on $[k,k+1]$ be a triangular wave between $0$ and $A_k$ with $N_k$ teeth,
$$A_k=\frac{2^{-r_i}}{\sqrt k},\qquad N_k=\Bigl\lceil\frac{96\cdot2^{r_i}}k\Bigr\rceil .$$
The variation is $2N_kA_k\le200\,k^{-3/2}$, which is summable. Since $A_k\le k^{-3/2}$, the mass on $[2,\infty)$ is at most $0.81$. Put the rest on $[0,2)$ as one triangle. Its height is at least $0.19$, so $M\ge0.19$.

Let $n=n_i$, so $n^{1/3}=2^{r_i}$, and let $k$ be in the range above. Compare the selected tree, with $b$ pieces, with a single line $g_1$ on $I_k$. In the proof of the selection lemma for trees write $32=8+24$ and leave $24$ in $W$. Then the terms have mean at most $e^{-1.5b}$, and $e^{-1.5}<\frac14$. This gives
$$8M\,\frac{\mathbb Eb}m\le\tfrac32\,\mathbb E\|g_1-f\|_k^2+\frac{32M}m+\frac{8M}m,\qquad\mathbb E\|g_1-f\|_k^2\le A_k^2+\frac{6A_k}n .$$
As $m\le\frac23n$ and $A_k\le M$, $\mathbb Eb\le6+\frac{nA_k^2}{8M}\le6+\frac{0.7\,n^{1/3}}k\le\frac{N_k}8$. So $b\le\frac14N_k$ with probability at least $\frac12$. Then at least $\frac34N_k$ teeth have no break inside. On such a tooth $q$ is a clipped line, so it is monotone, and its squared error is at least $A_k^2/(128N_k)$. (If $q\ge\frac12A_k$ at the top of a tooth and $q$ is nondecreasing, look at the last quarter of the way down. The other cases are the same.) So
$$\mathbb E\|q-f\|_k^2\ge\frac{A_k^2}{400}=\frac{n^{-2/3}}{400\,k} .$$
The sum of $\frac1k$ over the range is at least $(r_i-r_{i-1})\log2=\frac12r_i\log2=\frac16\log n$. $\square$

*The reason.* With one price the cost on $I_k$ is of order $(MV_k)^{2/3}n^{-2/3}$, and $\sum V_k^{2/3}$ can be infinite. With the local price it is $(M_kV_k)^{2/3}n^{-2/3}$, and (3) holds always. So the price must fall with the height. It need not follow the height inside of $I_k$.
