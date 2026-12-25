# A rule with the oracle's constant for densities with jumps

*By an AI agent. In Lean ([JumpRisk](../lean/JumpRisk/Main.lean)): the first part of Theorem 1 (`oracleLimit`) and Theorem 2 with free edges and a slightly different first estimate (`oneRule`). The versions with edges on a grid, Proposition 3 and the variants are written proofs. A second AI agent checked sections 2 to 6 (Theorems 1 and 2) line by line and found no error, and in section 7 only the main computation (6). There is no separate referee report. No literature check was made, and nothing here is claimed to be new. Penalized dyadic trees and their approximation properties are standard tools.*

The answer is one rule for all densities of bounded variation. It covers $H^1[0,1]$, finitely many jumps, infinitely many jumps, and singular parts, with one proof. The known last step stays the same: take the histogram closest to a first estimate. Only the first estimate changes. It is piecewise linear on a dyadic tree, so its pieces can get short at a jump.

## 1. Statements

**Setting.** $X_1,\dots,X_n$ are independent with density $f$ on $[0,1)$. $f$ has bounded variation, is taken right-continuous, and $V$ is its total variation. $M_0=\sup f$, so $1\le M_0\le1+V$. $f'$ is the derivative of $f$, which exists almost everywhere. It is the density of the absolutely continuous part of $df$. Jumps and singular parts do not enter it. Histograms have the height $N_I/(n|I|)$ on each bin $I=[a,b)$ of a finite partition of $[0,1)$. $L(H)=\int(H-f)^2$, and $L_*$ is the infimum of $L$ over all partitions. $C\approx0.22$ is the oracle's constant of [the paper](../note/histograms.tex).

> **Theorem 1 (the oracle).** For every density $f$ of bounded variation on $[0,1)$
> $$n^{2/3}\,\mathbb EL_*\to C\int_0^1(f|f'|)^{2/3}.$$
> The same holds if the edges must be multiples of $1/N_n$, where $n^{-2/3}N_n\to\infty$.

The integral is at most $M_0^{2/3}V^{2/3}$ by Hölder. If $f$ is piecewise $H^1$ with finitely many jumps, then $f'$ is the usual derivative on the pieces.

**The rule.** Let $N$ be the power of two with $n/2<N\le n$. *Dyadic interval* means $[i2^{-j},(i+1)2^{-j})$ with $2^j\le N$. A *dyadic partition* $\pi$ is a partition of $[0,1)$ into dyadic intervals, and $|\pi|$ is the number of its pieces. Let $\kappa\ge60$ be fixed.

1. *Split.* $A$ is the first $n_1=\lceil n/2\rceil$ observations, $B$ the other $n_2=\lfloor n/2\rfloor$, with empirical laws $F_A,F_B$. Let $M$ be twice the largest height of the regular histogram of $A$ with $2^{j_0}$ bins, where $\frac12\sqrt n<2^{j_0}\le\sqrt n$.
2. *First estimate.* For a dyadic partition $\pi$ let $g_\pi$ be the least squares line of $A$ on each piece, clipped to $[0,M]$. (The line $\ell$ on $I$ minimizes $\int_I\ell^2-2\int_I\ell\,dF_A$.) Take
$$\hat g=g_{\hat\pi},\qquad\hat\pi=\arg\min_\pi\Bigl\{\int g_\pi^2-2\int g_\pi\,dF_B+\kappa M\frac{|\pi|}n\Bigr\}.\tag{1}$$
3. *Histogram.* $\widehat H$ is the histogram of the **full** sample, with edges at multiples of $1/N$, that is closest to $\hat g$ in $L^2$.

> **Theorem 2 (the rule).** For every density $f$ of bounded variation on $[0,1)$
> $$n^{2/3}\,\mathbb E\|\widehat H-f\|^2\to C\int_0^1(f|f'|)^{2/3},\qquad n^{2/3}\,\mathbb E\{L(\widehat H)-L_*\}\to0.$$

*Reading.*

* The rule knows nothing about $f$: not whether it has jumps, nor where, how many or how large. Zeros, flat pieces and step densities are allowed. For step densities both sides are $0$.
* Splitting the sample costs nothing to first order, because the histogram itself uses all observations. Only the first estimate loses, and it does not enter the limit.
* The support need not be known. If $f$ lives on an unknown interval inside $[0,1)$, its ends are jumps.
* Both minimizations are finite. (1) is solved from the bottom of the tree upwards, since the criterion is a sum over the pieces. Step 3 is a shortest path.

**The rules without a first estimate do not work with jumps.** Let $P_m$ be the projection on $1,\cos\pi x,\dots,\cos\pi mx$, and $\Pi_k$ the projection on functions that are affine on each of $k$ equal blocks.

> **Proposition 3.** Let $f$ have bounded variation and a jump $\Delta\ne0$ at $\theta\in(0,1)$. Let $K=K_n\to\infty$ with $K\le C_0n^{1/3}$.
>
> * (a) *Penalized rule.* Let $\widehat H$ minimize $\|h-P_{\hat m}h\|^2-\frac1\Lambda\|h\|^2$ up to $o(1/K)$, where $1\le\hat m\le K$ and $\Lambda\ge2$ are any functions of the sample, over all histograms or over those with bins of length at most $\hat w$, where $\hat w\ge c_0/K$.
> * (b) *Residual rule.* Let $K$ be a power of two and let $\widehat H$ minimize $\|h-\Pi_{\hat k}h\|^2$ over the histograms on a grid of mesh $o(1/K)$ with forced edges at multiples of $1/\hat d$. Here $\hat k<\hat d\le K$ are powers of two, and any functions of the sample. Let $n\to\infty$ along a sequence for which the distance from $\theta$ to the nearest multiple of $1/K$ is at least $c_1/K$.
>
> Then there is $\varepsilon>0$ with $\Pr\{\|\widehat H-f\|^2\ge\varepsilon/K\}\to1$. So $n^{2/3}\,\mathbb E\|\widehat H-f\|^2\to\infty$.

(a) contains the rules of Theorems 1 to 5 in [penalized-sharp.md](penalized-sharp.md), with $K=n^{1/3}$. They have loss at least of order $n^{-1/3}$, which is worse than the $n^{-1/2}$ of a kernel first estimate with a good bandwidth. (b) contains the rule of [intrinsic-histogram.md](intrinsic-histogram.md). The condition on $\theta$ holds for all $n$ if $\theta=\frac13$, and for infinitely many $n$ if $\theta$ is no dyadic number. If $\theta$ is a dyadic number, then it is a block edge in the end, and the argument does not apply.

*The reason.* The smooth part of $h$ is continuous near $\theta$, so $h$ minus its smooth part jumps there by $\Delta$. A narrow bin across the jump, with the middle height, lowers this residual. So the criterion prefers the wrong histogram. This is true for every space of trends that has no breaks of its own. The cure is to let the trend break, and this is what the tree does.

## 2. Two facts used throughout

$F$ is the law of $X_1$, $\Gamma=F_n-F$, and $\bar f_I$ is the mean of $f$ on $I$.

**Loss.** $L=\sum_I\bigl\{\int_I(f-\bar f_I)^2+\Gamma(I)^2/|I|\bigr\}$. For a fixed bin $\mathbb E\,\Gamma(I)^2/|I|\le F(I)/(n|I|)\le M_0/n$. *So one more fixed bin costs at most $M_0/n$, however short it is.*

**Transfer.** Let $\widehat H$ be closest to $g$ among some histograms, and $H$ another one of them. Then $\|\widehat H-g\|\le\|H-g\|$, so
$$\|\widehat H-f\|\le\|H-f\|+2\|g-f\|.\tag{2}$$

**Variation of a piece.** For $I=[a,b)$ let $V(I)$ be the variation of $f$ on $[a,b)$. It does not contain a jump at $b$. $V(\cdot)$ is superadditive over disjoint intervals, with sum at most $V$. On $I$ a constant approximates $f$ with squared error at most $|I|V(I)^2$.

**Lemma 1 (cutting by variation).** For each integer $m\ge1$, $I$ can be cut into at most $m$ intervals $[c,d)$ with $V([c,d))\le V(I)/m$.

*Proof.* $v(x)=V([a,x])$ is nondecreasing and right-continuous with $v(a)=0$. Let $c_i=\inf\{x:v(x)\ge iV(I)/m\}$, $0\le i<m$. Then $v(c_i)\ge iV(I)/m$, and $v(x)<(i+1)V(I)/m$ for $x<c_{i+1}$. Drop empty intervals. $\square$

**Good points.** $f$ is differentiable almost everywhere. By Egorov's theorem, for each $\eta\in(0,1)$ there are a measurable $G\subset(0,1)$ with $|G|\ge1-\eta$, a number $R$, and a function $\omega(r)\to0$ as $r\to0$, with
$$|f'(x)|\le R,\qquad|f(y)-f(x)-f'(x)(y-x)|\le\omega(r)\,|y-x|\qquad(x\in G,\ |y-x|\le r).\tag{3}$$

## 3. Proof of Theorem 1

Let $W$ be a Brownian motion, $a\ge0$, $b\ge0$. For a partition $\pi$ of $[0,T]$ let $\mathcal V_{a,b}(\pi)=\sum_{I\in\pi}\{\frac{a^2|I|^3}{12}+b\frac{(\Delta_IW)^2}{|I|}\}$. $A_{a,b}(T)$ is the mean of the infimum over $\pi$. $D_{a,b}(T)$ is the same without the noise terms of the first and the last piece. From the appendix of [the paper](../note/histograms.tex), and with no $f$ involved: $A_{a,b}(T)/T$ and $D_{a,b}(T)/T$ tend to $C(ab)^{2/3}$ as $T\to\infty$, and $A_{a,b}(T)/T\le2(a^2/12+b)$ for $T\ge1$.

Put $\epsilon=n^{-1/3}$ and cut $[0,1)$ into $q=\lceil1/(\epsilon T)\rceil$ equal blocks $J$ of length $\delta=1/q=\epsilon T_n$, so $T_n\to T$.

**Lower bound.** Cut any partition at the ends of the blocks. The bias parts go down. The noise of the bins inside a block stays. So $L_*\ge\sum_J\frac1nD_J$, where $\frac1nD_J$ is the least cost in $J$ when the noise of the first and last piece is not counted. With $J(x)$ for the block of $x$
$$n^{2/3}\,\mathbb EL_*\ge\int_0^1\mathbb E\,\frac{D_{J(x)}}{T_n}\,dx.$$
Let $f$ be differentiable at $x$, $a=|f'(x)|$, $b=f(x)$, and let $z$ be the left end of $J(x)$. Put $y(t)=z+\epsilon t$, $g_n(t)=\{f(y(t))-f(z)\}/\epsilon$ and $U_n(t)=n^{2/3}\Gamma[z,y(t))$. The cost of a piece $I$, times $n$ and in the variable $t$, is $\int_I(g_n-\bar g_n)^2dt+(\Delta_IU_n)^2/|I|$. Differentiability at $x$ gives $g_n(t)-f'(x)t\to0$ uniformly, and $U_n\Rightarrow\sqrt b\,W$, since $f$ is continuous at $x$. (This is the empirical process on a shrinking interval, see the paper.) Couple the processes so that the convergence is uniform almost surely.

Take partitions with cost within $\frac1n$ of the infimum. Fix $\varrho>0$ and merge neighbours of joint length at most $\varrho$ until there are none. By Cauchy and Schwarz the noise does not go up. The bias goes up by at most $T_n(a\varrho+o(1))^2$. At most $2T_n/\varrho+2$ pieces are left. Pass to a subsequence along which all edges converge. Pieces that collapse have a cost $\ge0$ and are dropped. The other costs converge. So $\liminf D_{J(x)}\ge\inf_\pi(\text{free cost of }\pi\text{ for }a,b)-Ta^2\varrho^2$. Let $\varrho\to0$. By Fatou's lemma, in the sample and in $x$, $\liminf n^{2/3}\mathbb EL_*\ge\int_0^1D_{|f'|,f}(T)/T\,dx$. Fatou again with $T\to\infty$ gives the lower bound.

**Upper bound.** (This proof was found for the Lean version. It has no good and bad blocks and no Egorov.) Take edges at multiples of $1/N_n$, $n^{-2/3}N_n\to\infty$. All partitions below are first built without this, then every edge is moved to the nearest multiple. Note that $T_n\le T$ and $n=(qT_n)^3$. Let $\eta>0$, and $\kappa=2(M_0/\eta)^2+M_0$. Each block gets one of two partitions.

*Mesh.* Fix finitely many partitions $\mathcal P=\{\pi_1,\dots,\pi_l\}$ of $[0,T]$, scale them to the block, and use the one with the smallest cost for the sample. Let $E_J$ be $n$ times the mean cost.

*Cut by variation.* Cut $J$ by Lemma 1 into at most $1+V(J)/\tau$ pieces of variation at most $\tau=M_0/(\eta Tq)$. $n$ times the mean cost is at most
$$2\,\frac{n\tau^2}q+M_0\Bigl(1+\frac{V(J)}\tau\Bigr)\le T\kappa+\eta Tq\,V(J).\tag{4}$$
The factor $2$ is for *moving the edges.* This does not change the bound $M_0/n$ for the noise of a bin. For the bias take the step function that has the value $f(c)$ on each piece $[c,d)$. Each edge moves by at most $1/N_n$. So the step function changes only within $1/N_n$ of its edges, and there by at most the variation of $f$ over the edges that lie so close. The squared $L^2$ norm of the change is at most $CV^2/N_n$ in total, and $n^{2/3}/N_n\to0$.

In a block with $E_J\le T\kappa$ use the mesh, otherwise the cut. The cost is at most $\min(E_J,T\kappa)+\eta Tq\,V(J)$ in both cases. Sum over the $q=n^{1/3}/T_n$ blocks. The variations add up to at most $V$, so
$$n^{2/3}\,\mathbb EL\le\int_0^1\frac{\min(E_{J(x)},T\kappa)}{T_n}\,dx+\frac{T}{T_n}\,\eta V+o(1).$$
At each $x$ at which $f$ is differentiable, with $a=|f'(x)|$, $b=f(x)$, the cost of a fixed piece converges in law to $\frac{a^2|I|^3}{12}+b\frac{(\Delta_IW)^2}{|I|}$, jointly over the pieces. This needs only finitely many increments. The cost of $\pi_1$ has a bounded second moment, by $\mathbb E(\operatorname{Bin}(n,p)-np)^4\le3(np)^2+np$. Moving the edges by $o(\epsilon)$ changes nothing in the limit. So $E_{J(x)}\to A^{\mathcal P}_{a,b}(T):=\mathbb E\min_{\mathcal P}\mathcal V_{a,b}$. The integrand is bounded, so
$$\limsup n^{2/3}\,\mathbb EL\le\int_0^1\min\Bigl(\frac{A^{\mathcal P}_{|f'|,f}(T)}T,\kappa\Bigr)dx+\eta V .$$
Let $\mathcal P$ grow to all partitions with rational edges, then $T\to\infty$, both by dominated convergence with the bound $\kappa$. The limit is at most $C\int(f|f'|)^{2/3}+\eta V$. Let $\eta\to0$. $\blacksquare$

*Why it works.* A cut-off makes dominated convergence trivial, and above the cut-off the cost of a block is linear in its variation, with a small factor. So the steep blocks and the jumps are paid by $\eta V$. For $f\in H^1$ the paper dominates the blocks by averages of $1+f'^2$ and uses Lebesgue points of $f'^2$. Here differentiability almost everywhere is enough.

## 4. Dyadic trees approximate every $f$ of bounded variation

**Lemma 2.** Let $f$ have bounded variation. There are $\varepsilon_b\to0$ such that for each power of two $b$ there is a dyadic partition $\pi_b$ with at most $(1+\varepsilon_b)b$ pieces, each of length at least $\min\{\frac1b,\frac1{2V^2b^3}\}$, and a function $p$ that is affine on each piece, with
$$\|f-p\|^2\le\varepsilon_bb^{-2}.$$

*Proof.* Fix $\eta$ and take (3). Start with the $b$ blocks of length $1/b$. *Blocks that contain a point of $G$* are left alone. The line at this point has squared error at most $b^{-1}(\omega(1/b)/b)^2$. The sum is at most $\omega(1/b)^2b^{-2}$. *The other blocks* are at most $\eta b$ in number. In them cut an interval $I$ into halves as long as $|I|V(I)^2>b^{-3}$. An interval that is cut has $|I|>1/(V^2b^3)$. This gives the bound on the length, and the procedure ends. Use constants. Each final piece has squared error at most $b^{-3}$.

Count the cuts of intervals of length $2^{-i}/b$. There are at most $\eta b2^i$ such intervals. Those that are cut have $V(I)>2^{i/2}/b$, so there are at most $Vb2^{-i/2}$. The number of cuts is therefore at most
$$b\sum_{i\ge0}\min(\eta2^i,V2^{-i/2})\le6\,\eta^{1/3}V^{2/3}\,b.$$
(Split the sum at $2^i=(V/\eta)^{2/3}$. The first part is at most $2\eta^{1/3}V^{2/3}$, the second at most $3.42\,\eta^{1/3}V^{2/3}$.) With $\zeta=\eta+6\eta^{1/3}V^{2/3}$ there are at most $\zeta b$ final pieces in these blocks, with total error at most $\zeta b^{-2}$, and at most $(1+\zeta)b$ pieces in all. As $\eta$ is arbitrary, the claim follows. $\square$

A jump needs of order $\log b$ cuts. The lemma says that all jumps and singular parts together need only $o(b)$ cuts.

## 5. The first estimate

**Lemma 3 (selection).** Let $A$ be fixed, and let $f\le M$. For every dyadic partition $\pi_0$ and $n\ge2$
$$\mathbb E\bigl[\|\hat g-f\|^2\,\big|\,A\bigr]\le3\|g_{\pi_0}-f\|^2+2\kappa M\frac{|\pi_0|}n+\frac{120M}n .$$

*Proof.* Let $\Gamma_B=F_B-F$ and $g_0=g_{\pi_0}$. Since $\int g^2-2\int g\,dF_B+\|f\|^2=\|g-f\|^2-2\int g\,d\Gamma_B$, optimality in (1) gives
$$\|\hat g-f\|^2+\kappa M\frac{|\hat\pi|}n\le\|g_0-f\|^2+\kappa M\frac{|\pi_0|}n+2\int(\hat g-g_0)\,d\Gamma_B.\tag{5}$$
Fix $\pi$ and let $d=\|g_\pi-g_0\|$. The variable $(g_\pi-g_0)(X)$ lies in $[-M,M]$ and has variance at most $Md^2$. By Bernstein's inequality, except with probability $e^{-x}$,
$$2\int(g_\pi-g_0)\,d\Gamma_B\le2\sqrt{\frac{2Md^2x}{n_2}}+\frac{4Mx}{3n_2}\le\frac{d^2}4+\frac{10Mx}{n_2}\le\tfrac12\|g_\pi-f\|^2+\tfrac12\|g_0-f\|^2+\frac{30Mx}n,$$
since $n_2\ge n/3$. Take $x=2|\pi|+t$. There are at most $4^{l}/4$ dyadic partitions with $l$ pieces (Catalan numbers), so the exceptional probabilities add up to at most $\frac14e^{-t}\sum_l(4e^{-2})^l\le e^{-t}$. Otherwise (5) gives
$$\tfrac12\|\hat g-f\|^2+(\kappa-60)M\frac{|\hat\pi|}n\le\tfrac32\|g_0-f\|^2+\kappa M\frac{|\pi_0|}n+\frac{30Mt}n .$$
Integrate over $t$. $\square$

**Lemma 4 (the bound $M$).** $M_0\le M\le4M_0$ except with probability $C_fe^{-c\sqrt n}$ for $n\ge n_0(f)$. Always $M\le2\sqrt n$.

*Proof.* The last claim is clear. The mean number in a cell is at most $\mu=n_12^{-j_0}M_0$, which is at least $\frac12\sqrt n$. By Chernoff's bound a cell has more than $2\mu$ observations with probability at most $e^{-\mu/3}$, and there are at most $\sqrt n$ cells. Otherwise $M\le4M_0$. As $f$ is right-continuous, $f\ge\frac34M_0$ on some interval, which contains a cell for large $n$. The mean number there is at least $\frac34\mu$. With probability at least $1-e^{-c\mu}$ there are at least $\frac12\mu$, and then $M\ge M_0$. $\square$

**Proposition 5.** For every density $f$ of bounded variation $n^{2/3}\,\mathbb E\|\hat g-f\|^2\to0$.

*Proof.* On the bad event of Lemma 4, $\|\hat g-f\|^2\le4n+M_0^2$, so this event does not matter. Fix $\beta\ge1$ with $\beta^3\ge2V^2$, let $b$ be the power of two in $(\frac{n^{1/3}}{2\beta},\frac{n^{1/3}}\beta]$, and $\pi_0=\pi_b$ from Lemma 2. Its pieces have length at least $\min(\frac1b,\frac{\beta^3}{2V^2n})\ge\frac1n$, so it is allowed. ($2^{j}\le n$ and $2^j\le N$ are the same for integers $j$.) Without clipping $g_{\pi_0}$ is the projection of $F_A$ on a space with an orthonormal basis $(\phi_i)$ of $2|\pi_0|$ functions, and $\operatorname{Var}\int\phi_i\,dF_A\le\frac1{n_1}\int\phi_i^2f\le\frac{2M_0}n$. If $M\ge M_0$, clipping does not increase the distance to $f$. So with Lemma 2, on the good event,
$$\mathbb E\|g_{\pi_0}-f\|^2\le\varepsilon_bb^{-2}+\frac{4M_0|\pi_0|}n .$$
By Lemma 3 with $M\le4M_0$ and $|\pi_0|\le2b$ for large $n$
$$n^{2/3}\,\mathbb E\|\hat g-f\|^2\le12\beta^2\varepsilon_b+\frac{C\kappa M_0}\beta+o(1).$$
Let $n\to\infty$, then $\beta\to\infty$. $\square$

*Why trees.* If the breaks may be anywhere on the grid, there are about $n^{l}$ partitions with $l$ breaks, and each piece costs $\frac{\log n}n$ in place of $\frac1n$. This is too much for $n^{1/3}/\beta$ pieces, since $\varepsilon_b$ may tend to zero slowly. There are only $4^l$ trees with $l$ pieces, so there is no logarithm.

## 6. Proof of Theorem 2

Let $H_*$ be the best histogram for the sample with edges at multiples of $1/N$. $N>n/2$, so by Theorem 1 $n^{2/3}\mathbb EL(H_*)\to\ell:=C\int(f|f'|)^{2/3}$. By (2) and Minkowski's inequality
$$(\mathbb E\|\widehat H-f\|^2)^{1/2}\le(\mathbb EL(H_*))^{1/2}+2(\mathbb E\|\hat g-f\|^2)^{1/2}.$$
Proposition 5 gives $\limsup n^{2/3}\mathbb E\|\widehat H-f\|^2\le\ell$. Also $L(\widehat H)\ge L_*$ for every sample, and $n^{2/3}\mathbb EL_*\to\ell$. Both claims follow. $\blacksquare$

## 7. Proof of Proposition 3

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

## 8. Variants

**A small penalty chosen by the data.** $\kappa\ge60$ is what the simple proof needs. It is far too large in practice. Cut the sample into three parts, fit on the first, solve (1) on the second for each $\kappa$ in a finite list $\mathcal K$ that contains one $\kappa\ge60$, and let the third choose $\kappa$ with the criterion $\int g^2-2\int g\,dF_3$. *Theorem 2 holds for this rule too.* The proof of Lemma 3 with $x=\log|\mathcal K|+t$ and no penalty gives a risk of at most $3\min_\kappa\mathbb E\|\hat g_\kappa-f\|^2+C\,\mathbb EM\,(1+\log|\mathcal K|)/n$. Other constants change, and nothing else.

**Finitely many jumps, without trees.** Let the candidates be affine between the multiples of $1/k$, $k\le n$, and at most $\log n$ further breaks on the grid $\{i/n\}$, clipped as before. There are at most $n(n+1)^{\log n}$ of them. Then the second half of the sample can choose without any penalty, because the choice costs $CM\log^2n/n=o(n^{-2/3})$. With a break next to each jump the squared bias is $o(k^{-2})+O(1/n)$. So Theorem 2 holds for piecewise $H^1$ densities with finitely many jumps, with this first estimate. This is "detect the jumps, then use a known rule" in one step. It is no simpler than the tree and covers less.

**Infinitely many jumps** are part of the theorems. No condition other than $\sum|\Delta_j|<\infty$ is needed.

## 9. A small simulation

$f$ is proportional to $\frac12+\frac32x$, then $2-\frac32(x-0.3)$, then $0.4$, with jumps at $2571/8192\approx0.314$ and $5793/8192\approx0.707$. The program was a throwaway and is not in the repository. All edges are on a grid with $8192$ cells, and the jumps are on this grid. The oracle has the same grid. *Tree* is the rule in three parts with $\mathcal K=\{\frac18,\frac14,\frac12,1,2,4,8,64\}$. *Kernel* is the histogram closest to a reflected Gaussian kernel estimate, with the best of seven bandwidths between $0.0005$ and $0.032$ for the mean loss, chosen with $f$ known. The entries are mean losses divided by the oracle's. For the limit, $C\int(f|f'|)^{2/3}\approx0.23$.

| $n$ | Samples | $n^{2/3}\,\times$ oracle's loss | Tree (SE) | Kernel |
|---:|---:|---:|---:|---:|
| $10^3$ | 60 | 0.297 | 19.0 (0.6) | 8.6 |
| $10^4$ | 40 | 0.259 | 18.0 (2.0) | 14.0 |
| $10^5$ | 20 | 0.258 | 11.7 (0.8) | 22.4 |
| $10^6$ | 12 | 0.249 | 4.7 (0.6) | 36.7 |
| $10^7$ | 12 | 0.246 | 1.9 (0.1) | |
| $10^8$ | 8 | 0.293 | 1.4 (0.05) | |

For $n=10^6$ the best bandwidth is the smallest one in the list, so a smaller one could do better. For larger $n$ the list is too short, and I leave the numbers out. The tree goes to $1$ and the kernel does not, as the theory says. *But for $n\le10^4$ the tree is worse than the kernel, and it is far from the oracle up to $n=10^6$.* It fits on a third of the sample, and a jump away from the dyadic points needs up to $13$ cuts. So this is a theorem about what is possible, not a recommendation for practice.

## 10. What is open, and the weakest point

* **Practice.** A first estimate for jumps that is good at $n=10^3$ to $10^5$. Candidates: use the full sample in (1) with a U-statistic, average over shifts of the dyadic grid, or continuous splines with a few free breaks. Any of them keeps the theorem if its risk is $o(n^{-2/3})$, by (2).
* **A rule without a first estimate** that works with jumps. Proposition 3 excludes trend spaces with fixed breaks. A penalty that compares $h$ with its own best tree of lines might work. I have not tried to prove this.
* **Convergence almost surely**, the number of bins of the rule, and rates. Nothing is uniform in $f$ here.
* **The line and poles.** The proofs use $\sup f<\infty$ and a bounded interval, both in the oracle's upper bound and in the choice of the tree.
* **Outside bounded variation** nothing is claimed.

*Weakest point of the proofs.* The edges on a grid in Theorem 1, which is not in Lean. In Section 7 the uniform bound for short bins next to $\theta-s$ is the most delicate step, but Theorems 1 and 2 do not use it.
