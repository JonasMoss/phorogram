# Second order on $[0,1]$, $[0,\infty)$ and $\mathbb R$

**Lean status.** Parts 1 and 2 of the theorem are in Lean (`hindsight_line`, `limit_points_line`, see [regular-second-order-lean.md](regular-second-order-lean.md)), by the proof in [regular-formula-line.md](regular-formula-line.md). Lean also proves part 3 on [the unit interval](../lean/RegularSecond/Counter/Unit.lean) and [both unbounded domains](../lean/RegularSecond/Counter/Line.lean). The general pilot claim in part 5 is proved in Lean on [the unit interval](../lean/RegularSecond/Pilot/Unit.lean) and [both unbounded domains](../lean/RegularSecond/Pilot/Line.lean). The spline claim uses a separate argument.

Two AI referees checked an earlier version, which assumed $\int|x|^\epsilon f<\infty$. Two more checked the weaker tail condition (Q3, Q4, Q6, Q7, Q9, Q10), found no error in the theorem, and their repairs are included. The endpoint $\theta=\frac14$ in Q3 comes from one of them and has been read only once since. Lean verifies [both tail thresholds and their sharpness](regular-second-order-lean.md) up to constants on the line. No human has refereed any of it. It extends [regular-second-order.md](regular-second-order.md), whose steps are cited as P1 to P8.

## Setting

$\Omega$ is $[0,1]$, $[0,\infty)$ or $\mathbb R$, and $f\in H^1(\Omega)$ is a density, not uniform (automatic on the unbounded domains). The grids $G$ are

- $[0,1]$: $m$ equal bins, $h=1/m$.
- $[0,\infty)$: bins from $0$, any width $h>0$. Here $f(0)>0$ is allowed.
- $\mathbb R$: any width $h>0$, and either the origin $0$ or any origin $a\in[0,h)$.

$\hat f_G$ is the histogram, $f_G$ the bin averages, $L(G)=\|\hat f_G-f\|_2^2$, $M(G)=\mathbb EL(G)$. With $A=\int f'^2$ and $h_0=(6/(An))^{1/3}$, $m_0=1/h_0$, put
$$\Gamma_n=\inf_GM(G)-\mathbb E\inf_GL(G),\qquad\gamma_n=\frac{\|f\|_2\sqrt{m_0\log m_0}}n.$$

- **(S)** the $L^2$ modulus of $f'$ on $\Omega$ is $O(\delta^{1/2})$. It holds for $f\in H^{3/2}(\Omega)$, and when $f'$ has bounded variation.
- **(T$_\theta$)** $\int(\log^+|x|)^\theta f\,dx<\infty$. Empty on $[0,1]$.

## Theorem (all three domains)

1. Let (T$_\theta$) hold with $\theta=\frac14$. Then $\limsup\Gamma_n/\gamma_n\le2/\sqrt3$ for every such $f\in H^1(\Omega)$.
2. Let (S) hold, and (T$_\theta$) with $\theta=\frac14$. Then $\Gamma_n/\gamma_n\to1$, and $(\inf M-\inf L)/\gamma_n\to1$ in probability. On $\mathbb R$ the constant is the same with a fixed and with a free origin. The lower bound $\liminf\Gamma_n/\gamma_n\ge1$ needs no tail condition.
3. For every $s<3/2$ there are $f\in H^s(\Omega)$ with compact support and $n_j\to\infty$ with $\Gamma_{n_j}/\gamma_{n_j}\to0$.
4. **The $\frac14$ is sharp.** On $[0,\infty)$ and $\mathbb R$, for every $\theta<\frac14$ some $f\in H^1(\Omega)$ satisfies (T$_\theta$) and has $\Gamma_n\ge n^{-5/6+c}$ for all large $n$, with $c=c(\theta)>0$. For every $\theta<\frac16$ there is such an $f$ in $H^{3/2}(\Omega)$.
5. **Pilots, no tail condition.** Let $\hat G$ minimize $\|\hat f_G-g\|^2$ over the finite menu of grids with origin $0$ and $1/h$ an integer in $[n^{1/3}/\log n,\,n^{1/3}\log n]$. Let (S) hold.
   - If $g\in H^1(\Omega)$ depends on the sample in any way and $\|g'-f'\|=o_p(n^{-1/6}\sqrt{\log n})$, then $L(\hat G)\le\inf M-(1-o_p(1))\gamma_n$.
   - The same holds when $g$ is the least squares linear spline on $\Omega$ with equal knot spacing $\delta\asymp n^{-1/4}$, from the same sample. The knots start at $0$ on $[0,\infty)$ and divide $[0,1]$ into equal cells. On an infinite knot set this means the minimizer of $\|g\|^2-2P_ng$ over the splines in $L^2(\Omega)$.

   With (T$_{1/4}$) this is the full gain of the oracle over all grids, by part 2.

So the three domains share one answer. A tail condition enters only to cap what the oracle over *all* grids can do, and the power $\frac14$ of $\log|X|$ is enough.

**Why tails matter.** All bins have the same width, but the position of the grid at a point $x$ is $x/h$ mod $1$. For enormous $x$ this can be changed at will by an invisible change of $h$. Far-out pieces of the density give the oracle extra free choices, one each. The rule in part 5 is asymptotic and not scale equivariant: for a very narrow or very wide $f$ the menu contains $m_0$ only for huge $n$. Measuring $1/h$ in units of a preliminary scale would repair this. It has a menu of about $n^{1/3}$ grids and cannot use them, but it does not need them to gain $\gamma_n$.

**Why $\frac14$.** A far piece of mass $p$ and slope energy $a^2$ is worth about $(\int f^2)^{1/2}\le Cp^{2/3}a^{1/3}$ to the oracle, in units of $\sqrt{m_0}/n$. Within distance $e^s$ about $s$ pieces can be chosen freely. By Hölder their total is at most $Cs^{1/6}(\text{mass})^{2/3}$, and this bound stays bounded exactly when the mass is $O(s^{-1/4})$.

## Proofs

**Q1. Bias.** P1 is done bin by bin, so uniformly in the origin $\big|\|f-f_G\|^2-\frac{Ah^2}{12}\big|\le Ch^2(\|f'\|\omega(h)+\omega(h)^2)$. Hence $M(G)=\frac1{nh}+\frac{Ah^2}{12}-\frac{\|f\|^2}n+$ error, with error $O(n^{-5/6})$ under (S) and relative error $o(1)$ on $H^1$. Also $M(G)\ge\|f-f_G\|^2\ge c\min(h^2,1)$.

**Q2. Noise.** $L-M=D(G)$ is
$$D(G)=\frac1{nh}\Big(\frac1n\sum_j(N_j-np_j)^2-1+\sum_jp_j^2\Big).$$
Up to $O(\sqrt{\log n/n}/(nh))$ it is a degenerate U-statistic with kernel $h^{-1}1\{\text{same bin}\}$, centered. For kernels of this kind the inequality of Giné, Latała and Zinn has parameters (sup norm $1/h$, squared row norm $n\|f\|_\infty/h$, operator norm $n\|f\|_\infty$, Hilbert-Schmidt norm $n\|f\|/\sqrt h$ on the sum scale). At $h\asymp n^{-1/3}$ and level $n^{-C}$ the Hilbert-Schmidt term dominates. So over any deterministic list of polynomially many pairs $(G,B)$, with $B$ a set of whole bins of $G$,
$$\sup|D_B(G)|\le C\,\Big(\int_Bf^2\Big)^{1/2}\frac{\sqrt{m_0\log n}}n+o\Big(\frac{\sqrt{m_0}}n\Big)$$
off an event of probability $n^{-C}$. No tail condition is used here. The same holds for differences $D(G)-D(G')$, with their own standard deviation times $\sqrt{\log n}$ in front and the same remainder $o(\sqrt{m_0}/n)$. For $n^{-1/3}/\log n\le h\le$ a small constant the same inequality gives $|D|=o(\frac1{nh}+h^2)$ over a list.

**Q3. Far bins.** Only a lower bound on $D$ is needed in parts 1 and 2, and it has a better tail than Q2.

*One-sided bound.* Let a deterministic list contain at most $e^s$ pairs $(G,B)$ with $h\asymp n^{-1/3}$ and $B$ a set of whole bins, $s\ge C\log n$. Off an event of probability $e^{-s}$,
$$-D_B(G)\le C\sqrt s\Big[\frac{\sqrt{m_0}}n\Big(\int_Bf^2\Big)^{1/2}+n^{-7/6}P(B)^{1/2}\Big]\quad\text{on the list.}$$
Here $D_B=\frac1{n^2h}\sum_{j\in B}[(N_j-np_j)^2-np_j(1-p_j)]$. Indeed $-D_B(G)\le\frac1{n^2h}\sum_{j\in B}(\lambda_j-Y_j)$ with $\lambda_j=np_j$, $Y_j=(N_j-\lambda_j)^2$. For independent Poisson counts the $Y_j\ge0$ are independent with $\mathbb EY_j=\lambda_j$ and $\mathbb EY_j^2=3\lambda_j^2+\lambda_j$, and sums of independent nonnegative variables have lower tail $\exp(-t^2/(2\sum\mathbb EY_j^2))$. Conditioning on the total costs a factor $O(\sqrt n)$ and the union a factor $e^s$, so use the tail at level $2s+\frac12\log n+C\le C's$. Finally $\sum\lambda_j^2\le n^2h\int_Bf^2$ and $\sum\lambda_j=nP(B)$.

*From grids to a list.* For bins meeting $\{|x|\le e^{s}\}$, take a mesh of $e^{C's}$ grids, $C'$ large. The edges move by at most $e^{-cs}$ within a mesh cell, so off an event of probability $e^{-s}$ at most a constant number $r$ of observations change bins in any cell. By a uniform bound on $|N_j-\lambda_j|$ this changes $D$ by at most
$$\frac{C}{n^2h}\big(\sqrt{\lambda s}+s\big),\qquad\lambda=\max\lambda_j,$$
which is $O(n^{-1})$ for $s\le n^{2/3}$. A bin belongs to the piece, and to the shell, that contains its left edge. Whole bins can change owner inside a mesh cell, many at once near $h=1/m$. So refine the mesh by the $e^{O(s)}$ lines $\{a+jh=i\}$ in the $(h,a)$ plane. On each face of the arrangement all owners are constant, and there are still $e^{O(s)}$ faces. If the bins considered lie in a given interval of length one, wherever it is, a grid matters only through $h$ and its first edge there. Then $s=C\log n$ is enough.

*Pieces.* Divide $\Omega$ into unit intervals $i$, and let $P_i$, $x_i=(\int_if^2)^{1/2}$, $a_i^2=\int_i(f'^2+f^2)$ and $\varphi_i=\max_if$ (over slightly enlarged intervals, so that each bin belongs to one). By Gagliardo-Nirenberg $x_i\le CP_i^{2/3}a_i^{1/3}$ and $\varphi_i\le Ca_i$. Here $\sum a_i^2<\infty$.

*Shells.* Let $s_k=2^kC\log n$, let shell $k$ be the pieces in $e^{s_k}<|x|\le e^{s_{k+1}}$, and stop at the first $s_k\ge n^{2/3}$. Let $Q_k$ be the mass of shell $k$ and $A_k=\sum_{i\in k}a_i^2$. By (T$_{1/4}$),
$$\sum_ks_k^{1/4}Q_k\le C\,\mathbb E\big[(\log|X|)^{1/4};\,|X|>n^C\big]\to0.$$
- *Beyond the last shell* the mass is $o(n^{-1/6})$ for the same reason, and since squares are nonnegative $-D\le\text{mass}/(nh)=o(\sqrt{m_0}/n)$.
- *Norms.* By Hölder $\big(\sum_{i\in k}x_i^{6/5}\big)^{5/6}\le CQ_k^{2/3}A_k^{1/6}$.
- *The $\lceil s_k/\log n\rceil$ largest $x_i$ in shell $k$.* These are determined by $f$. Bound each by itself with $s=C\log n$. There are $O(n^{2/3})$ such pieces in all shells together, so the union costs a power of $n$. The sum of the bounds is at most
$$C\sqrt{\log n}\,\frac{\sqrt{m_0}}n\sum_ix_i+C\sqrt{\log n}\,n^{-7/6}\sum_iP_i^{1/2}+\frac{Cn^{1/3}}{n^2}\sum_i\Big(\sqrt{n^{2/3}\varphi_i\log n}+\log n\Big).$$
Hölder gives $\sum x_i\le C(s_k/\log n)^{1/6}Q_k^{2/3}A_k^{1/6}$. The second term is at most $Cn^{-7/6}s_k^{1/2}Q_k^{1/2}$. In the third $\sum\sqrt{\varphi_i}\le(s_k/\log n)^{3/4}(\sum\varphi_i^2)^{1/4}$.
- *The other pieces of shell $k$.* Bound them together with $s=Cs_k$. Their $x_i$ have $\ell^2$ norm at most $C(s_k/\log n)^{-1/3}Q_k^{2/3}A_k^{1/6}$.

The first terms of both kinds are at most
$$C(\log n)^{1/3}\big(s_k^{1/4}Q_k\big)^{2/3}A_k^{1/6}\frac{\sqrt{m_0}}n.$$
There are $O(\log n)$ shells. Hölder with exponents $6,\frac32,6$ bounds the sum by
$$C(\log n)^{1/3+1/6}\Big(\sum_ks_k^{1/4}Q_k\Big)^{2/3}\Big(\sum_kA_k\Big)^{1/6}\frac{\sqrt{m_0}}n=o(\gamma_n).$$
The remaining terms are geometric in $k$ and largest at $s_k\asymp n^{2/3}$, where they are $O(n^{-5/6})$. So the total is $o(\gamma_n)$.

So uniformly over all grids with $h\asymp n^{-1/3}$, the bins beyond $n^C$ contribute at least $-o(\gamma_n)$ to $D$, off an event of probability $n^{-C}$. Within $|x|\le n^C$ a mesh of polynomial size serves for Q2 as well.

*Measurability of $\inf L$ with a fixed origin.* Almost surely no $X_i$ is $0$ and no ratio $X_i/X_k$, $i\ne k$, is rational, so at most one observation lies on an edge. A small change of $h$ of the right sign moves the edge off it without changing any count. Rational $h$ then give the same infimum.

**Q4. Localization.** No tail condition is needed. Since squares are nonnegative, $L(G)\ge\|f-f_G\|^2+\frac1{nh}Q(G)$, where $Q(G)=\frac1n\sum(N_j-np_j)^2$ over the bins in a fixed $[-R,R]$. Given $\eta>0$ take $R$ with $P(|X|>R)<\eta$. For $n^{-1/3}/\log n\le h\le n^{-1/3}\log n$, Q2 and a polynomial mesh give $Q(G)\ge1-2\eta$ off an event of probability $n^{-C}$. For smaller $h$ group successive bins as in [regular-grid.tex](../note/regular-grid.tex), and for larger $h$ use $L\ge\|f-f_G\|^2\ge c\min(h^2,1)$, which is at least $cn^{-2/3}\log^2n$. (The bound on $Q$ fails for fixed $h$, where $Q$ stays random.) So near-minimizers have $h=h_0(1+o(1))$ off an event of probability $n^{-C}$, which costs at most $\inf M\cdot n^{-C}$ in $\Gamma_n$.

**Q5. Correlation.** Write $\theta$ for the difference of $1/h$ and $b$ for the difference of the phases at $0$. For $\theta=o(m_0)$ the correlation of two noise terms tends to
$$\rho(\theta,b)=\int f^2\,v(\theta x-b)\,dx\Big/\int f^2,\qquad v(u)=u^2+(1-u)^2\ \text{on }[0,1],\text{ periodic}.$$
Here $f^2\in L^1$, so by Riemann-Lebesgue $\rho\to\frac23$ as $|\theta|\to\infty$, uniformly in $b$. Also $1-\rho\le2\int f^2\min(|\theta x-b|,1)/\int f^2\to0$ as $(\theta,b)\to0$. So the noise is a process in $(1/h,b)$ with correlation length of order one in each. The phase $b$ lives on a circle of length one, so a free origin multiplies the number of effective choices by a constant only.

**Q6. Parts 1 and 2, upper bounds.** Fix $\epsilon>0$. Cover the grids with $|1/h-m_0|\le w$ by $C_\epsilon w$ grids such that each grid has correlation at least $1-\epsilon$ with one of them. Three pieces:
- On the cover, restricted to bins in a fixed $[-R,R]$, P2 (KMT) applies since there are finitely many bins per unit length. P3 and P4 give a maximum of at most $\sigma\sqrt{2\log(C_\epsilon w)}(1+o(1))$ with $\sigma^2=\frac{2m_0\|f\|^2}{3n^2}$, after removing the average of these noise terms over the cover. That average is deterministic in its weights, has mean $0$ and standard deviation $O(\sqrt{m_0}/n)$, so restricting to a good event changes its mean negligibly.
- To $-D$, the bins between $R$ and $n^C$ contribute at most $C(\int_{|x|>R}f^2)^{1/2}\sqrt{m_0\log n}/n$ by Q2, and those beyond $n^C$ at most $o(\gamma_n)$ by Q3. This is the only use of (T$_\theta$).
- Within $[-R,R]$, passing from the cover to the polynomial list costs at most $C\sqrt\epsilon\sqrt{m_0\log n}/n$ by Q2 for differences.

Let $n\to\infty$, then $R\to\infty$ and $\epsilon\to0$. Constants $C_\epsilon$ vanish in the logarithm. On $H^1$ we have $w\le m_0$, giving $2/\sqrt3$. Under (S) the shells of P4 leave $w=m_0^{3/4+o(1)}$, giving $1$.

**Q7. Part 2, lower bound.** Use origin $0$ and $1/h=m_0+Tk$ within $m_0^{3/4-\eta}$ of $m_0$. P5 applies to the bins in $[-R,R]$, with pairwise correlations at most $\frac23+o(1)$ as $T\to\infty$. All bins outside $[-R,R]$, however far, contribute at most $C(\int_{|x|>R}f^2)^{1/2}\sqrt{m_0\log n}/n$ on this finite list by Q2, so no tail condition is used. A free origin can only add, and Q6 caps it at the same constant under (T$_\theta$). $\inf M$ differs between fixed and free origin by $O(n^{-5/6})=o(\gamma_n)$.

**Q8. Part 3.** In [Counter.sharp_line](../lean/RegularSecond/Counter/Line.lean) each wave is the derivative of a compactly supported primitive, so it preserves the total mass exactly. One density works on both unbounded domains for all $1<s<3/2$. For each grid family, including anchored integer grids, Lean proves the subsequence claim $\Gamma_{n_j}=o(\gamma_{n_j})$ by bounding the number of near-optimal inverse-width cells. The finer estimate $o(\sqrt{m_0}/n)$ below remains on paper.

Let $f_0$ be a smooth compactly supported density with $f_0,f_0'>0$ on the support of a smooth bump $0\le\chi\le1$. Take $s\in(1,\frac32)$, which is enough. With $s-1<\beta<\frac12$, let
$$f=f_0+\sum_jw_j,\qquad w_j=\gamma_j\chi(x)\frac{\sin(2\pi N_jx)}{2\pi N_j},\quad\gamma_j=N_j^{-\beta},$$
corrected by a tiny multiple of a fixed smooth bump so that $\int f=1$. Take $N_{j+1}\ge N_j^2$, and $N_1$ so large that $f>0$ on the support of $\chi$ and $\sum\gamma_i(1+\|\chi'\|_\infty/N_i)<\frac12\min_{\mathrm{supp}\chi}f_0'$. Let $u_j$ be the slope of $f_0+\sum_{i<j}w_i$, so $u_j\ge\frac12f_0'-o(1)$ on the support of $\chi$. For a grid with $1/h=N_j+t$ and phase $b$, the sawtooth of the slope meets wave $j$ in the bias term
$$-\frac{\gamma_j}{2\pi^2N_j^2}\int u_j\chi\cos(2\pi(tx-b))\,dx.$$
Since $u_j\chi\ge0$ this has its only minimum at $t=0$, $b=0$, and exceeds the minimum by at least $c\gamma_jN_j^{-2}\min(t^2+b^2,1)$, uniformly in $j$. The other terms are as in P6. Choose $n_j$ so that $m_0=N_j$ for the smooth part.

The well has depth $\gamma_jN_j^{-2}\gg\gamma_n$, so grids with $t^2+b^2\ge1$ are excluded off probability $n^{-C}$. Inside, the noise increments have standard deviation $O(\sqrt{|t|+|b|}\sqrt{m_0}/n)$ because $f$ has compact support. (This is a finite sample bound, not the limit in Q5: the edges move by at most $Ch(|t|+|b|)$, so the squared $L^2$ norm of the difference of the two kernels is $O((|t|+|b|)/h)$.) Balancing against $\gamma_jN_j^{-2}(t^2+b^2)$ confines the minimizer to $|t|+|b|=O_p(N_j^{-(1-2\beta)/3})$, and a union bound over polynomially many grids in each shell gives $\Gamma_{n_j}=o(\sqrt{m_0}/n)$. $\square$

This also explains the condition in P6: the interactions between waves are the oscillation of $u_j$, and all that is needed is that the total slope keeps its sign. (With continuous $h$ the gain is $o(\sqrt{m_0}/n)$ and not smaller than every power, unlike on $[0,1]$.)

**Q9. Part 4.** Let
$$f=\sum_k\frac{p_k}{w_k}\psi\Big(\frac{x-x_k}{w_k}\Big),\qquad\psi\text{ a density in }C_c^\infty(0,1),\quad p_k\propto k^{-1-\theta'},\quad\frac{x_{k+1}}{x_k}=e^{\log^2(k+2)},$$
with $\theta<\theta'$. Take $x_1=1$. Then the bumps are disjoint and $\log x_k\le Ck\log^2k$, so (T$_\theta$) holds. Take widths as follows, with $0<\epsilon<1-4\theta'$ in the first case and $0<\epsilon<(1-6\theta')/3$ in the second.
- *For $H^1$, $\theta'<\frac14$:* $w_k^3=p_k^2k^{1+\epsilon}$, so $\|f'\|^2\asymp\sum p_k^2w_k^{-3}<\infty$. Then $p_kw_k^{-1/2}\asymp k^{-5/6-2\theta'/3-\epsilon/6}$.
- *For $H^{3/2}$, $\theta'<\frac16$:* $w_k^4=p_k^2k^{1+\epsilon}$, so $\sum p_k^2w_k^{-4}<\infty$. This controls the $H^{3/2}$ seminorm, whose cross terms are summable because the distances grow fast. Then $p_kw_k^{-1/2}\asymp k^{-7/8-3\theta'/4-\epsilon/8}$.

In both cases $\sum_{k\le K}p_kw_k^{-1/2}\ge K^{c'}$ with $c'>0$ for small $\epsilon$. Fix a small $\alpha>0$, let $K=n^{1/2}$, and consider bumps $n^\alpha\le k\le K$. There $w_k\ge n^{-1/4}$. Start from a grid $G^*$ with $M(G^*)\le\inf M+n^{-2}$.

- *Free phases.* Go through $k\ge n^\alpha$ in increasing order. Changing $1/h$ by at most $1/x_k$ gives bump $k$ any phase. For $k\le K$ let the data choose between the phase in $G^*$ and that phase plus $\frac12$, and **for every $k>K$ restore the phase in $G^*$**. The changes are summable, so $1/h$ converges. All changes after step $k$ alter the phase of bump $k$ by $O(e^{-\log^2k})$, and bumps $k<n^\alpha$ move by less than any power of $n^{-1}$. Off an event of probability smaller than any power of $n^{-1}$, summed over all bumps, no observation is close enough to an edge to notice these errors. Since $L\le2(1/h+\|f\|^2)$ always, that event does not matter for $\mathbb EL$ either.
- *Gain.* Bump $k\le K$ has about $w_km_0\ge n^{1/12-o(1)}$ bins with $np_k/(w_km_0)\ge n^{1/4}$ observations each. Its noise $D_k$ at the two phases differs by a variable of standard deviation $s_k\asymp\frac{p_k}{\sqrt{w_k}}\frac{\sqrt{m_0}}n$ with fourth moment $O(s_k^4)$. Hence the expected larger of the two values of $-D_k$ is $\frac12\mathbb E|D_k(\varphi)-D_k(\varphi+\tfrac12)|\ge cs_k$. Choosing each phase by the data gives at least $c\,n^{c'/2}\sqrt{m_0}/n$ in total, up to the part $k<n^\alpha$ of the sum, which is smaller by a power when $\alpha<\frac12$.
- *Bias.* For $k\le K$ the bias of a bump depends on its phase only through aliasing. Since $\psi\in C_c^\infty$ this is smaller than any power of $(w_km_0)^{-1}$, hence of $n^{-1}$. So $M$ stays within $O(n^{-2})$ of $\inf M$. Condition (S) is not used.
- *Rest.* The bumps $k<n^\alpha$ and $k>K$ see the fixed partition $G^*$, so their noise has mean $0$. (Without the adjustments beyond $K$ this fails: $x_{K+1}/x_K$ is large, so the phases of later bumps would depend on the data in an uncontrolled way.) $\square$

Only $h$ was changed, so the origin may be fixed. On $[0,\infty)$ the same density works.

[Lean also proves divergence in probability](../lean/RegularSecond/Variance/Sharp.lean) for $0<\theta<1/4$ in $H^1$ and $0<\theta<1/6$ in $H^{3/2}$. For these examples $(\inf M-\inf L)/\gamma_n\to\infty$ in probability. The [variance of the least loss](../lean/RegularSecond/Variance/Line.lean) is $O(m_0/n^2)$ without any tail assumption.

**Q10. Part 5.** The identity P7 holds on $\Omega$ with $e=g-f\in H^1(\Omega)$, and so does the integration by parts. In a bin with probability $p$, $\mathrm{Var}(H-H^{\rm lin})\le Cp/n$, so $\mathbb E\|H-H^{\rm lin}_G\|^2\le Ch/n$ with no tail condition. This is the norm of a mean of independent Hilbert space elements bounded by $\sqrt h$ with weak variance $O(h^2)$. Talagrand's inequality makes it uniform over the menu, which is a deterministic list of $O(n^{1/3}\log n)$ grids. First localize. On the whole menu both error terms are $o_p(\frac1{nh}+h^2)$, because $\sqrt{h/n}\le\frac12(\frac1{nh}+h^2)$, and $L=M(1+o_p(1))$ uniformly by Q1 and Q2. So $\hat G$ and the best grid on the menu both have $h=h_0(1+o_p(1))$. There the errors are $o_p(\gamma_n)$, so $L(\hat G)-\min_{\rm menu}L=o_p(\gamma_n)$. The menu contains the grids $1/h=m_0+Tk$ of Q7 (rounded to integers), so $\min_{\rm menu}L\le\inf M-(1-o_p(1))\gamma_n$ by Q7, which has no tail condition. This gives the first claim.

*In Lean.* The [score bound](../lean/RegularSecond/Pilot/Refine.lean) uses the nested grids $m,4m,16m,\ldots$ and [a fourth-moment estimate](../lean/RegularSecond/Pilot/Noise.lean). With the stated slope error, [every minimizer](../lean/RegularSecond/Pilot/Selection.lean) has $o_p(\gamma_n)$ regret against **all** anchored positive integers already for $f\in H^1$. Under (S), the gain relative to the best deterministic risk divided by $\gamma_n$ tends to one in probability for each benchmark, including continuous widths, without a tail assumption. With (T$_{1/4}$), [continuous_regret](../lean/RegularSecond/Pilot/Main.lean) gives $o_p(\gamma_n)$ regret against continuous hindsight too. The statements use outer probability and allow the pilot to depend on the whole sample.

For the spline, let $\delta\asymp n^{-1/4}$ be the knot spacing and $\phi_l$ an orthonormal basis of the splines in $L^2(\Omega)$, with projection kernel $k(x,y)=\sum_l\phi_l(x)\phi_l(y)$. It decays exponentially in $|x-y|/\delta$, with $\int k(x,y)^2dy\le C/\delta$ and $\int(\partial_xk)^2dy\le C/\delta^3$. So:
- $\mathbb E\sum_l\xi(\phi_l)^2\le C/(n\delta)$, and the slope noise is $O_p(\delta^{-3/2}n^{-1/2})=O_p(n^{-1/8})$, the order of the bias $\omega(\delta)$.
- $\mathbb E\sum_l\xi(\phi_l-(\phi_l)_G)^2\le C\frac{h^2}{\delta^3n}$.

These are the bounds used in P8 with $K=1/\delta$, and they are free of the length of $\Omega$. The rest of P8 carries over: a bin holds at most one knot since $h\ll\delta$, the squared jumps of $g'$ still sum to $O_p(1)$, and all stochastic terms are needed only on the menu. $\square$

## Checks

[line.py](../sim/regular/line.py): gain in units of $\gamma_n$ (s.e.), over a mesh of widths and 8 origins. The pilot is the spline with knot spacing $n^{-1/4}$. The mesh slightly understates the gain.

| density | $m_0$ | $n$ | fixed origin: hindsight | pilot | free origin: hindsight | pilot |
|---|---|---|---|---|---|---|
| normal, $\mathbb R$ | 20 | 3.4e5 | 0.81 (0.04) | 0.40 | 1.15 (0.04) | 0.66 |
| | 60 | 9.2e6 | 0.97 (0.05) | 0.64 | 1.02 (0.04) | 0.57 |
| | 150 | 1.4e8 | 1.03 (0.14) | 0.88 | 1.12 (0.11) | 0.83 |
| Laplace, $\mathbb R$ | 20 | 1.9e5 | 0.80 (0.03) | 0.54 | 1.15 (0.03) | 0.76 |
| | 60 | 5.2e6 | 0.89 (0.05) | 0.67 | 1.06 (0.05) | 0.82 |
| | 150 | 8.1e7 | 0.79 (0.18) | 0.53 | 1.37 (0.14) | 1.11 |
| exponential, $[0,\infty)$ | 20 | 9.6e4 | 0.89 (0.04) | 0.64 | | |
| | 60 | 2.6e6 | 0.84 (0.05) | 0.66 | | |
| | 150 | 4.0e7 | 0.90 (0.06) | 0.80 | | |

The rows with $m_0=150$ on $\mathbb R$ rest on 8 samples each. The table is consistent with the limit $1$ but does not pin it down.

The pilot in this table chooses from the same mesh as the oracle, not from the integer menu in part 5. The mesh is centred on $m_0$, which flatters the pilot. A referee's simulation of the integer menu itself (cut to $0.4m_0$ to $2.2m_0$), gains in units of $\gamma_n$:

| density | $m_0$ | $\delta n^{1/4}$ | oracle on the menu | rule |
|---|---|---|---|---|
| normal | 20 | 1 | 0.62 (0.02) | -0.38 (0.03) |
| normal | 20 | 2 | 0.61 (0.03) | 0.45 (0.03) |
| normal | 20 | 4 | 0.60 (0.03) | 0.58 (0.03) |
| Beta(2,2) | 20 | 1 | 0.602 (0.003) | 0.552 (0.003) |
| Beta(2,2) | 60 | 1 | 0.69 (0.01) | 0.66 (0.01) |
| Beta(2,2) | 150 | 1 | 0.84 (0.08) | 0.82 (0.08) |

**The constant in $\delta$ matters in practice.** For the normal density with $\delta=n^{-1/4}$ the rule does worse than the best fixed grid at $m_0=20$.

[tail.py](../sim/regular/tail.py): the one-sided bound in Q3 holds in simulation for $\lambda$ from $0.05$ to $200$. For one $C_c^\infty$ bump the bias varies with the phase by a relative 5e-5, 2e-8 and 2e-12 at 16, 32 and 64 bins, as used in Q9.

[far.py](../sim/regular/far.py): the sum over bumps in Q9 for $p_k\propto k^{-1.02}$, $w_k=k^{-1/4}$, in units of $\|f\|\sqrt{m_0}/n$, with $K=\sqrt n$. Only the last rows illustrate the argument, since for $n\le10^6$ the $K$th bump has at most 3 bins. It should beat $\sqrt{\log m_0}$, the scale of $\gamma_n$.

| $n$ | far gain | $\sqrt{\log m_0}$ |
|---|---|---|
| 1e4 | 1.75 | 1.15 |
| 1e6 | 3.85 | 1.69 |
| 1e8 | 6.34 | 2.09 |
| 1e10 | 9.24 | 2.43 |

## Open

- (S) with (T$_{1/6}$) but without $f\in H^{3/2}$. For $f\in H^{3/2}$ the condition (T$_{1/6}$) suffices and is sharp, and in $H^\sigma$ the order is $\frac1{4\sigma}$ for every $\sigma\ge1$, see [regular-second-order-tails.md](regular-second-order-tails.md).
- The size of the gain for heavier tails.
- A human referee.
