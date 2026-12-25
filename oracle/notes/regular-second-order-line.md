# Second order on $[0,1]$, $[0,\infty)$ and $\mathbb R$

Status: paper proof, nothing in Lean. Two AI referees checked it and this version includes their repairs, the main one in Q9. No human has refereed it. It extends [regular-second-order.md](regular-second-order.md), whose steps are cited as P1 to P8.

## Setting

$\Omega$ is $[0,1]$, $[0,\infty)$ or $\mathbb R$, and $f\in H^1(\Omega)$ is a density, not uniform (automatic on the unbounded domains). The grids $G$ are

- $[0,1]$: $m$ equal bins, $h=1/m$.
- $[0,\infty)$: bins from $0$, any width $h>0$. Here $f(0)>0$ is allowed.
- $\mathbb R$: any width $h>0$, and either the origin $0$ or any origin $a\in[0,h)$.

$\hat f_G$ is the histogram, $f_G$ the bin averages, $L(G)=\|\hat f_G-f\|_2^2$, $M(G)=\mathbb EL(G)$. With $A=\int f'^2$ and $h_0=(6/(An))^{1/3}$, $m_0=1/h_0$, put
$$\Gamma_n=\inf_GM(G)-\mathbb E\inf_GL(G),\qquad\gamma_n=\frac{\|f\|_2\sqrt{m_0\log m_0}}n.$$

- **(S)** the $L^2$ modulus of $f'$ on $\Omega$ is $O(\delta^{1/2})$. It holds for $f\in H^{3/2}(\Omega)$, and when $f'$ has bounded variation.
- **(T)** $\int|x|^\epsilon f<\infty$ for some $\epsilon>0$. Empty on $[0,1]$.

## Theorem (all three domains)

1. Under (T), $\limsup\Gamma_n/\gamma_n\le2/\sqrt3$ for every such $f\in H^1(\Omega)$.
2. Under (S) and (T), $\Gamma_n/\gamma_n\to1$, and $(\inf M-\inf L)/\gamma_n\to1$ in probability. On $\mathbb R$ the constant is the same with a fixed and with a free origin.
3. For every $s<3/2$ there are $f\in H^s(\Omega)$ satisfying (T) and $n_j\to\infty$ with $\Gamma_{n_j}/\gamma_{n_j}\to0$.
4. On $[0,\infty)$ and $\mathbb R$, (T) cannot be dropped: some $f\in H^{3/2}(\Omega)$ has $\Gamma_n\ge n^{-5/6+1/20}$ for all large $n$.
5. **Pilots.** Assume (T). Let $\hat G$ minimize $\|\hat f_G-g\|^2$ within $1/n$ over $n^{-1/3}/\log n\le h\le n^{-1/3}\log n$.
   - If $g\in H^1(\Omega)$ depends on the sample in any way and $\|g'-f'\|=o_p(n^{-1/6}\sqrt{\log n})$, then $L(\hat G)-\inf L=o_p(\gamma_n)$.
   - Under (S) this conclusion holds when $g$ is the least squares linear spline on $\Omega$ with equal knot spacing $\delta\asymp n^{-1/4}$, from the same sample. The knots start at $0$ on $[0,\infty)$ and divide $[0,1]$ into equal cells. On an infinite knot set this means the minimizer of $\|g\|^2-2P_ng$ over the splines in $L^2(\Omega)$.

So the three domains share one answer, except that the unbounded ones need (T).

**Why (T).** All bins have the same width, but the position of the grid at a point $x$ is $x/h$ mod $1$. For enormous $x$ this can be changed at will by an invisible change of $h$. Far-out pieces of the density give the oracle extra free choices, one each. With a small moment there are too few of them to matter.

## Proofs

**Q1. Bias.** P1 is done bin by bin, so uniformly in the origin $\big|\|f-f_G\|^2-\frac{Ah^2}{12}\big|\le Ch^2(\|f'\|\omega(h)+\omega(h)^2)$. Hence $M(G)=\frac1{nh}+\frac{Ah^2}{12}-\frac{\|f\|^2}n+$ error, with error $O(n^{-5/6})$ under (S) and relative error $o(1)$ on $H^1$. Also $M(G)\ge\|f-f_G\|^2\ge c\min(h^2,1)$.

**Q2. Noise.** $L-M=D(G)$ is
$$D(G)=\frac1{nh}\Big(\frac1n\sum_j(N_j-np_j)^2-1+\sum_jp_j^2\Big).$$
Up to $O(\sqrt{\log n/n}/(nh))$ it is a degenerate U-statistic with kernel $h^{-1}1\{\text{same bin}\}$, centered. For kernels of this kind the inequality of Giné, Latała and Zinn has parameters (sup norm $1/h$, squared row norm $n\|f\|_\infty/h$, operator norm $n\|f\|_\infty$, Hilbert-Schmidt norm $n\|f\|/\sqrt h$ on the sum scale). At $h\asymp n^{-1/3}$ and level $n^{-C}$ the Hilbert-Schmidt term dominates. So over any deterministic list of polynomially many pairs $(G,B)$, with $B$ a set of whole bins of $G$,
$$\sup|D_B(G)|\le C\,\Big(\int_Bf^2\Big)^{1/2}\frac{\sqrt{m_0\log n}}n+o\Big(\frac{\sqrt{m_0}}n\Big)$$
off an event of probability $n^{-C}$. No tail condition is used here. The same holds for differences $D(G)-D(G')$, with their own standard deviation times $\sqrt{\log n}$ in front and the same remainder $o(\sqrt{m_0}/n)$. For $n^{-1/3}/\log n\le h\le$ a small constant the same inequality gives $|D|=o(\frac1{nh}+h^2)$ over a list.

**Q3. From all grids to a list.** By (T) choose $L=n^{C}$ with $P(|X|>L)\le n^{-2}$.
- *Beyond $L$.* Squares are nonnegative, so bins beyond $L$ contribute at least $-P(|X|>L)/(nh)$ to $D$. This is negligible in the only direction that helps the oracle.
- *Within $L$.* Take a mesh of grids (in $h$ and $a$) of spacing $n^{-C'}$, $C'$ large. A given mesh cell moves the edges in $[-L,L]$ by at most $n^{-C''}$, so the chance that $r$ observations change bins is at most $n^{-cr}$. With $r$ a large constant and a union bound, off an event of probability $n^{-C}$ at most $r$ observations change bins in any mesh cell. That changes $D$ by $O(r\,n^{1/3}\sqrt{\log n}/n)/(nh)=o(\sqrt{m_0}/n)$.

So for all grids with $h\asymp n^{-1/3}$ at once, $D(G)\ge D_B(G')-o(\sqrt{m_0}/n)$, where $G'$ is the mesh grid near $G$ and $B$ its bins meeting $[-L,L]$. This lower bound is all that Q4 and Q6 need. Since no observation lies beyond $L$ with probability tending to one, statements in probability may use the reduction in both directions. The rounding step also works for the wider range of $h$ in Q2.

*Measurability of $\inf L$ with a fixed origin.* Almost surely no $X_i$ is $0$ and no ratio $X_i/X_k$, $i\ne k$, is rational, so at most one observation lies on an edge. A small change of $h$ of the right sign moves the edge off it without changing any count. Rational $h$ then give the same infimum.

**Q4. Localization.** As in P4: for $h$ between $n^{-1/3}/\log n$ and a small constant, Q2 and Q3 bound $D$ by $o(M)$. For smaller $h$ group successive bins as in [regular-grid.tex](../note/regular-grid.tex), and for larger $h$ use $L\ge\|f-f_G\|^2\ge c$. So near-minimizers have $h=h_0(1+o(1))$ off an event of probability $n^{-C}$, which costs at most $\inf M\cdot n^{-C}$ in $\Gamma_n$.

**Q5. Correlation.** Write $\theta$ for the difference of $1/h$ and $b$ for the difference of the phases at $0$. For $\theta=o(m_0)$ the correlation of two noise terms tends to
$$\rho(\theta,b)=\int f^2\,v(\theta x-b)\,dx\Big/\int f^2,\qquad v(u)=u^2+(1-u)^2\ \text{on }[0,1],\text{ periodic}.$$
Here $f^2\in L^1$, so by Riemann-Lebesgue $\rho\to\frac23$ as $|\theta|\to\infty$, uniformly in $b$. Also $1-\rho\le2\int f^2\min(|\theta x-b|,1)/\int f^2\to0$ as $(\theta,b)\to0$. So the noise is a process in $(1/h,b)$ with correlation length of order one in each. The phase $b$ lives on a circle of length one, so a free origin multiplies the number of effective choices by a constant only.

**Q6. Parts 1 and 2, upper bounds.** Fix $\epsilon>0$. Cover the grids with $|1/h-m_0|\le w$ by $C_\epsilon w$ grids such that each grid has correlation at least $1-\epsilon$ with one of them. Three pieces:
- On the cover, restricted to bins in a fixed $[-R,R]$, P2 (KMT) applies since there are finitely many bins per unit length. P3 and P4 give a maximum of at most $\sigma\sqrt{2\log(C_\epsilon w)}(1+o(1))$ with $\sigma^2=\frac{2m_0\|f\|^2}{3n^2}$, after removing the average of these noise terms over the cover. That average is deterministic in its weights, has mean $0$ and standard deviation $O(\sqrt{m_0}/n)$, so restricting to a good event changes its mean negligibly.
- The bins outside $[-R,R]$ contribute at most $C(\int_{|x|>R}f^2)^{1/2}\sqrt{m_0\log n}/n$ by Q2.
- Passing from the cover to the polynomial list costs at most $C\sqrt\epsilon\sqrt{m_0\log n}/n$ by Q2 for differences.

Let $n\to\infty$, then $R\to\infty$ and $\epsilon\to0$. Constants $C_\epsilon$ vanish in the logarithm. On $H^1$ we have $w\le m_0$, giving $2/\sqrt3$. Under (S) the shells of P4 leave $w=m_0^{3/4+o(1)}$, giving $1$.

**Q7. Part 2, lower bound.** Use origin $0$ and $1/h=m_0+Tk$ within $m_0^{3/4-\eta}$ of $m_0$. P5 applies to the bins in $[-R,R]$, with pairwise correlations at most $\frac23+o(1)$ as $T\to\infty$. The rest is bounded as in Q6. A free origin can only add, and Q6 caps it at the same constant. $\inf M$ differs between fixed and free origin by $O(n^{-5/6})=o(\gamma_n)$.

**Q8. Part 3.** Let $f_0$ be a smooth compactly supported density with $f_0,f_0'>0$ on the support of a smooth bump $0\le\chi\le1$. Take $s\in(1,\frac32)$, which is enough. With $s-1<\beta<\frac12$, let
$$f=f_0+\sum_jw_j,\qquad w_j=\gamma_j\chi(x)\frac{\sin(2\pi N_jx)}{2\pi N_j},\quad\gamma_j=N_j^{-\beta},$$
corrected by a tiny multiple of a fixed smooth bump so that $\int f=1$. Take $N_{j+1}\ge N_j^2$, and $N_1$ so large that $f>0$ on the support of $\chi$ and $\sum\gamma_i(1+\|\chi'\|_\infty/N_i)<\frac12\min_{\mathrm{supp}\chi}f_0'$. Let $u_j$ be the slope of $f_0+\sum_{i<j}w_i$, so $u_j\ge\frac12f_0'-o(1)$ on the support of $\chi$. For a grid with $1/h=N_j+t$ and phase $b$, the sawtooth of the slope meets wave $j$ in the bias term
$$-\frac{\gamma_j}{2\pi^2N_j^2}\int u_j\chi\cos(2\pi(tx-b))\,dx.$$
Since $u_j\chi\ge0$ this has its only minimum at $t=0$, $b=0$, and exceeds the minimum by at least $c\gamma_jN_j^{-2}\min(t^2+b^2,1)$, uniformly in $j$. The other terms are as in P6. Choose $n_j$ so that $m_0=N_j$ for the smooth part.

The well has depth $\gamma_jN_j^{-2}\gg\gamma_n$, so grids with $t^2+b^2\ge1$ are excluded off probability $n^{-C}$. Inside, the noise increments have standard deviation $O(\sqrt{|t|+|b|}\sqrt{m_0}/n)$ because $f$ has compact support. (This is a finite sample bound, not the limit in Q5: the edges move by at most $Ch(|t|+|b|)$, so the squared $L^2$ norm of the difference of the two kernels is $O((|t|+|b|)/h)$.) Balancing against $\gamma_jN_j^{-2}(t^2+b^2)$ confines the minimizer to $|t|+|b|=O_p(N_j^{-(1-2\beta)/3})$, and a union bound over polynomially many grids in each shell gives $\Gamma_{n_j}=o(\sqrt{m_0}/n)$. $\square$

This also explains the condition in P6: the interactions between waves are the oscillation of $u_j$, and all that is needed is that the total slope keeps its sign. (With continuous $h$ the gain is $o(\sqrt{m_0}/n)$ and not smaller than every power, unlike on $[0,1]$.)

**Q9. Part 4.** Let $f=\sum_k\frac{p_k}{w_k}\psi\big(\frac{x-x_k}{w_k}\big)$ with $\psi$ a density in $C_c^\infty(0,1)$, $0<\epsilon<\frac1{40}$, $p_k\propto k^{-1-\epsilon}$, $w_k=k^{-1/4}$. The squared $H^{3/2}$ seminorm is of order $\sum p_k^2w_k^{-4}\asymp\sum k^{-1-2\epsilon}<\infty$ (the cross terms of this nonlocal norm are summable because the distances grow exponentially). So (S) holds. Let $x_{k+1}/x_k\ge e^{k+1}$. Fix a small $\alpha>0$, and consider bumps $n^\alpha\le k\le K=n^{1/2}$.

- *Free phases.* Go through $k\ge n^\alpha$ in increasing order. Changing $1/h$ by at most $1/x_k$ gives bump $k$ any phase. For $k\le K$ let the data choose the phase in $\{0,\frac12\}$, and **for every $k>K$ set it to $0$**. The changes are summable, so $1/h$ converges, with $|1/h-m_0|\le1$. All changes after step $k$ alter the phase of bump $k$ by $O(e^{-k})$, and bumps $k<n^\alpha$ move by $O(e^{-n^\alpha})$. Off an event of probability $O(ne^{-n^\alpha})$, summed over all bumps, no observation is close enough to an edge to notice these errors.
- *Gain.* Bump $k$ has about $w_km_0\to\infty$ bins with $np_k/(w_km_0)\ge n^{1/4}$ observations each. Its noise $D_k$ at the two phases differs by a variable of standard deviation $s_k\asymp\frac{p_k}{\sqrt{w_k}}\frac{\sqrt{m_0}}n$ with fourth moment $O(s_k^4)$. Hence $\mathbb E\max(-D_k(0),-D_k(\frac12))=\frac12\mathbb E|D_k(0)-D_k(\tfrac12)|\ge cs_k$. Choosing each phase by the data gives in total
$$c\,\frac{\sqrt{m_0}}n\sum_{n^\alpha\le k\le K}k^{-1-\epsilon+1/8}\ge c'\,\frac{\sqrt{m_0}}n\,n^{(1/8-\epsilon)/2}.$$
- *Rest.* The bumps $k<n^\alpha$ and $k>K$ therefore see one fixed deterministic partition, and their noise has mean $0$. (Without the adjustments beyond $K$ this fails: $x_{K+1}/x_K$ is huge, so the phases of later bumps would depend on the data in an uncontrolled way, and those bumps hold a share $K^{-\epsilon}$ of the mass.) By (S) and Q1 the bias varies by $O(n^{-5/6})$, which also covers the comparison with $\inf M$. The exponent $\frac1{16}-\frac\epsilon2$ exceeds $\frac1{20}$. $\square$

Only $h$ was changed, so the origin may be fixed. On $[0,\infty)$ the same density works.

**Q10. Part 5.** The identity P7 holds on $\Omega$ with $e=g-f\in H^1(\Omega)$, and so does the integration by parts. In a bin with probability $p$, $\mathrm{Var}(H-H^{\rm lin})\le Cp/n$, so $\mathbb E\|H-H^{\rm lin}_G\|^2\le Ch/n$ with no tail condition. This is the norm of a mean of independent Hilbert space elements bounded by $\sqrt h$ with weak variance $O(h^2)$. Talagrand's inequality makes it uniform over a polynomial list, and Q3 over all grids: the $r$ observations that move change it by $O(\sqrt h/n)$, and with probability tending to one no observation lies beyond $L$, where $H-H^{\rm lin}$ is then negligible. This gives the first claim.

For the spline, let $\delta\asymp n^{-1/4}$ be the knot spacing and $\phi_l$ an orthonormal basis of the splines in $L^2(\Omega)$, with projection kernel $k(x,y)=\sum_l\phi_l(x)\phi_l(y)$. It decays exponentially in $|x-y|/\delta$, with $\int k(x,y)^2dy\le C/\delta$ and $\int(\partial_xk)^2dy\le C/\delta^3$. So:
- $\mathbb E\sum_l\xi(\phi_l)^2\le C/(n\delta)$, and the slope noise is $O_p(\delta^{-3/2}n^{-1/2})=O_p(n^{-1/8})$, the order of the bias $\omega(\delta)$.
- $\mathbb E\sum_l\xi(\phi_l-(\phi_l)_G)^2\le C\frac{h^2}{\delta^3n}$.

These are the bounds used in P8 with $K=1/\delta$, and they are free of the length of $\Omega$. The rest of P8 carries over: a bin holds at most one knot since $h\ll\delta$, the squared jumps of $g'$ still sum to $O_p(1)$, and in the stochastic terms an observation that changes bins under Q3 costs $O(\sqrt h/n)$ for the bias of the pilot and $O(h\delta^{-3/2}/n)$ in the second factor above. With a free origin the leading term $-\kappa h^2/6$ does not depend on the origin. $\square$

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

[far.py](../sim/regular/far.py): the sum over bumps in Q9, in units of $\|f\|\sqrt{m_0}/n$, with $K=\sqrt n$. It should beat $\sqrt{\log m_0}$, the scale of $\gamma_n$.

| $n$ | far gain | $\sqrt{\log m_0}$ |
|---|---|---|
| 1e4 | 1.75 | 1.15 |
| 1e6 | 3.85 | 1.69 |
| 1e8 | 6.34 | 2.09 |
| 1e10 | 9.24 | 2.43 |

## Open

- **Weakening (T).** For parts 1 and 2 it seems enough that $\mathbb E\log^+|X|<\infty$ (suggested by a referee, exponents checked, not written out). Split the tail into shells $e^{s_k}<|x|\le e^{2s_k}$ with $s_k=2^kC\log n$, up to $s_k\approx n^{1/6}$, and use a separate mesh of $e^{O(s_k)}$ grids for each. Q2 at level $e^{-s_k}$ bounds shell $k$ by about $\sqrt{s_km_0P(\text{shell }k)}/n$. There are $O(\log n)$ shells and $\sum_ks_kP(\text{shell }k)\to0$, so the total is $o(\gamma_n)$. The density in Q9 has $\mathbb E\log^+|X|=\infty$. Part 5 has not been examined under this condition.
- The size of the gain for heavier tails.
- A human referee, or Lean.
