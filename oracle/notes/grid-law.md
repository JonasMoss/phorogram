# The bin count on a uniform grid, for general densities

It settles the grid conjecture of [theorems.md](theorems.md), section F, except for the limit when $G\gg n^{1/3}$.

**Status.** [Refereed](../reviews/grid-law-referee.md): correct, with one gap in Proposition 4 and eight minor issues. All are repaired here. The repairs and the new Corollary 5 are listed in section 11 and were reread (section 7 of the report). In Lean are the limit of Theorem 1 in mean ([`grid_critical_count`](../lean/GridGeneral/Count.lean)) and the order of both means for $n^{1/3}\le G\le n^{3/4}$ and every positive nonuniform density in $H^1[0,1]$ ([`grid_count_order`](../lean/GridH1/CountOrder.lean)). The rest is not formalized. Section 9 says what is quoted, what is heuristic and what is open.

$X_1,\dots,X_n$ iid with density $f$ on $[0,1]$. $H$ runs over histograms with empirical bin masses and knots in $\{i/G\}$, $L=\int(H-f)^2$, and
$m_G^-\le m_G^+$ are the extreme numbers of occupied bins among exact minimizers. $T=n^{1/3}$, $h=1/G$, $F_J=\int_J f'^2$. $f\in H^1[0,1]$ throughout. $C,c$ are absolute unless indexed.

## 1. Results

**The lattice problem.** Let $\xi_i$, $i\in\mathbb Z$, be iid $N(0,1)$ and $\theta>0$. A bin $I$ of $k$ consecutive sites costs $\theta k^3/12+(\sum_I\xi_i)^2/k$. Call $K\subset\mathbb Z$ *optimal* if it is unbounded in both directions and
$K\cap[p,q]$ has least cost among the partitions of $[p,q]$, for all $p<q$ in $K$.

**Theorem 0.** Almost surely there is exactly one optimal set $K_\theta$. Put $\psi(\theta)=\Pr(0\in K_\theta)$ and $\psi(0)=0$. Then $\psi$ is continuous on $[0,\infty)$, $0<\psi(\theta)\le1$ for $\theta>0$, $\psi(\theta)\to1$ as $\theta\to\infty$, and
$$c\,\theta^{4/15}\le\psi(\theta)\le C\,\theta^{4/15}\qquad(0<\theta\le1).$$

So the universal function of the conjecture is $\varphi(u)=\psi(u^3)/u$, and $\varphi(u)\asymp u^{-1/5}$ as $u\to0$.

**Theorem 1 (critical grids).** Let $G/n^{1/3}\to\lambda\in(0,\infty)$ and $\Psi(\lambda)=\lambda\int_{\{f>0\}}\psi\bigl(\tfrac{f'^2}{\lambda^3f}\bigr)dx$.

* *(a)* If $|\{f=0\}|=0$ then $m_G^\pm/n^{1/3}\to\Psi(\lambda)$ almost surely and in every $L^p$. More precisely, for $0<\lambda_1<\lambda_2$ and $\epsilon>0$,
$$\Pr\Bigl\{\sup_{\lambda_1T\le G\le\lambda_2T}\Bigl|\frac{m_G^\pm}T-\Psi\Bigl(\frac GT\Bigr)\Bigr|>\epsilon\Bigr\}\le Ce^{-cn^{1/3}},\qquad C,c\text{ depending on }f,\lambda_i,\epsilon.$$
* *(b)* In general $\Psi(\lambda)\le\liminf m_G^-/T\le\limsup m_G^+/T\le\Psi(\lambda)+\lambda|\{f=0\}|$ almost surely.

Since $\ell=(f/(nf'^2))^{1/3}$ gives $(h/\ell)^3=nf'^2/(G^3f)$, (a) is the conjectured formula $\int\varphi(1/(G\ell))\,dx/(\ell n^{1/3})$. Flat pieces with $f>0$ contribute nothing, for $m^-$ and $m^+$ alike. The phase of the grid never enters: the limit lives on the grid itself.

**Theorem 2 (order).** Let $G/n^{1/3}\to\infty$ and $G\le C_0n^{3/4}$. Put $\mathcal I(f)=\int_{\{f>0\}}\bigl(\frac{f'^2}f\bigr)^{4/15}dx\in[0,\infty]$.

* *(a) Lower bound, every $f\in H^1[0,1]$.* For every $M<\infty$: $\ \Pr\{m_G^-\ge c\min(\mathcal I(f),M)\,n^{4/15}G^{1/5}\}\to1$.
* *(b) Upper bound, $\inf f>0$.* $\ \Pr\{m_G^+\le(C\,\mathcal I(f)+o(1))\,n^{4/15}G^{1/5}\}\to1$, and the same bound holds for $\mathbb E m_G^+$.

$c,C$ are absolute if $G=o(n^{3/4})$. If only $G\le C_0n^{3/4}$ they depend on $C_0$ and $f$, and in (b) the bound is $C_{f,C_0}n^{4/15}G^{1/5}$.
So $m_G^\pm\asymp n^{4/15}G^{1/5}$ for every non-uniform $f\in H^1[0,1]$ with $\inf f>0$. No regularity of $f'$ is needed. With Theorem 1 this covers $n^{1/3}\le G\le C_0n^{3/4}$.

**Theorem 3 (zeros can ruin the order).** The condition $\inf f>0$ in Theorem 2(b), and $|\{f=0\}|=0$ in Theorem 1(a), cannot be dropped.

* *(a)* There is $f\in H^1[0,1]$ with $|\{f=0\}|>0$ such that for every $s>0$, uniformly for $\lambda_1n^{1/3}\le G\le n^{2/5-s}$, almost surely $m_G^-\ge(|\{f=0\}|-o(1))\,G$. For $G\sim\lambda n^{1/3}$, $m_G^\pm/T\to\Psi(\lambda)+\lambda|\{f=0\}|$: the upper bound in Theorem 1(b) is attained.
* *(b)* For each $\beta\in(\frac13,\frac12)$ there is $f\in H^1[0,1]$ with $m_G^-\ge c_fG$ for infinitely many $n$, with $G\sim n^\beta$ and probability tending to one along them.
* *(c)* Let $f$ consist of adjacent tents of base and height proportional to $w_k=1/(k\log^2k)$, $k\ge2$. Then $f\in H^1$, $f>0$ almost everywhere, $\mathcal I(f)=\infty$, and for $G\sim n^\beta$, $\frac13<\beta<\frac12$: $\ m_G^-\ge c_\beta\,G/\log n$ with probability tending to one.

For $G$ of order $n^{5/12}$ the count in (c) is at least of order $n^{5/12}/\log n$, not $n^{7/20}$.

**Proposition 4 (normal density, expanding core).** Let $\varphi_0$ be the standard normal density. Take the grid of mesh $1/G$, $G\asymp n^{5/12}$, on $[-M_n,M_n]$, with $\pm M_n$ on the grid and forced to be knots, $M_n\to\infty$, $M_n\le n$. Then
$m_G^\pm\asymp n^{4/15}G^{1/5}\int_{\mathbb R}(x^2\varphi_0)^{4/15}dx\asymp n^{7/20}$ with probability tending to one, and $\mathbb E\,m_G^\pm\asymp n^{7/20}$. The constants depend only on those in $G\asymp n^{5/12}$.

**Corollary 5 (the grid of [the paper draft](../note/histograms.tex)).** Let $M=\lceil2n^{1/12}\rceil$, $k=\lceil4n^{5/12}\rceil$. Allow any subset of the interior points of $[-M,M]$ with spacing $1/k$, keep $\pm M$, and use fixed bins of width $n^{-1/3}$ outside. For a standard normal sample let $H$ minimize $\int(H-\varphi_0)^2$ over these partitions.
Then the number of occupied bins in the core and the total number of occupied bins, smallest or largest over all minimizers, are of order $n^{7/20}$, with probability tending to one and in mean.
So the count divided by $n^{1/3}$ diverges, like $n^{1/60}$. **This concerns the oracle that knows $\varphi_0$. Nothing is proved here for a pilot estimate in its place.**

## 2. Exact identities

For adjacent intervals of lengths $a,b$ let $\bar f_i$ be the means of $f$ and $D_i=(P_n-P)(I_i)/|I_i|$. $L=\sum_I\{\int_I(f-\bar f_I)^2+|I|D_I^2\}$. Splitting one bin into two changes $L$ by
$$\frac{ab}{a+b}\bigl[(D_1-D_2)^2-(\bar f_1-\bar f_2)^2\bigr].\tag{1}$$
So a grid point inside a bin of a minimizer has $|D_1-D_2|\ge|\bar f_1-\bar f_2|$, and
$$\textbf{adjacent bins of a minimizer satisfy }\ |D_1-D_2|\le|\bar f_1-\bar f_2|.\tag{2}$$
Refining a partition raises the noise term by at most the noise of the new pieces, and lowers the bias by $\|\mathrm{Proj}_{\rm new}f-\mathrm{Proj}_{\rm old}f\|^2$.

*Poisson model.* Counts in disjoint sets independent, $N(I)\sim\mathrm{Poi}(nP(I))$, and $D_I=(N(I)-nP(I))/(n|I|)$. Conditioning on $N=n$ costs a factor $C\sqrt n$ in probability, and a constant factor for variables that look only at a set of mass at most $\frac12$.

## 3. The lattice problem: Theorem 0

**Forced sites.** Let $S$ be the walk, $S(i,j)=\sum_{i<l\le j}\xi_l$. Site $i$ is *forced* if
$$|S(i,i+j)|<\tfrac12\sqrt\theta\,j\quad\text{and}\quad|S(i-j,i)|<\tfrac12\sqrt\theta\,j\qquad\text{for all }j\ge1.$$
A bin with $k_1$ sites left and $k_2$ sites right of $i$ has mean contrast below $\sqrt\theta\le\frac12\sqrt\theta(k_1+k_2)$. By (1) with $\bar f_1-\bar f_2=\frac12\sqrt\theta(k_1+k_2)$, **splitting at a forced site is always a strict gain.** So every optimal set, and every minimizer on an interval, contains all forced sites in it.

*Positive density.* By the law of large numbers the condition holds for $j\ge j_0$ with probability near one, and the first $j_0$ variables can be small. So $\Pr(0\text{ forced})>0$, and forced sites occur infinitely often in both directions, by ergodicity.

*Uniqueness.* Two different partitions of $[p,q]$ have costs differing by a nonzero quadratic polynomial in the Gaussians, since the projections differ. So minimizers on all $[p,q]$ are unique, almost surely. Then $K_\theta$ must be the union of the minimizers between consecutive forced sites.
This union is optimal: a minimizer between two forced sites contains the forced sites between them, so it is the concatenation.

*Continuity.* Fix $\theta_0<\theta$. Forced sites for $\theta_0$ are forced for all larger parameters. On the finite interval between two of them the unique minimizer is locally constant in the parameter. Use dominated convergence.
$\psi\to1$ since $\Pr(0\text{ forced})\to1$. $\psi(\theta)\to0$ as $\theta\to0$: if $[0,R]$ contains four knots, two adjacent bins lie in it, and by (1) one of finitely many nondegenerate Gaussian contrasts is at most $C\theta R^3$. So $\limsup_{\theta\to0}\psi\le3/R$ for every $R$.
*Mean cost.* Comparing with single sites, $\mathbb E(\text{bias per site})\le1+\theta/12$. So a site lies in a bin longer than $M$ with probability at most $C(1+\theta)/(\theta M^2)$. $\square$ (The bounds $\theta^{4/15}$ are in section 7.)

## 4. Proof of Theorem 1

Work in the Poisson model. $N_i$ is the count of cell $i$, $\zeta_i=(N_i-np_i)/\sqrt{nh}$. A bin of cells $I$, $|I|=k$, costs $c_n(I)=n\int_I(f-\bar f_I)^2+(\sum_I\zeta_i)^2/k$ in $nL$. $G\in[\lambda_1T,\lambda_2T]$, so $nh^3$ is bounded above and below.

**Good points.** For small $\eta$ let $\mathcal G$ be the set of $x$ with $f(x)\ge\eta$, $\eta\le|f'(x)|\le1/\eta$ and
$|\int_x^y|f'-f'(x)||\le\eta'|y-x|$ for $|y-x|\le\delta$. Let $\mathcal G^0$ be the same with $f'(x)=0$. By Lebesgue's theorem and Egorov, for given $\eta'$, as $\eta\to0$ and then $\delta\to0$, $\mathcal G$ and $\mathcal G^0$ exhaust $\{f>0,f'\ne0\}$ and $\{f>0,f'=0\}$ up to null sets.

Cut the grid into blocks of $R$ cells, $M=\lceil\sqrt R\rceil$. A block is *regular* if it meets $\mathcal G$ (choose $x_b\in\mathcal G$ in it), *flat* if it meets $\mathcal G^0$ but not $\mathcal G$. The other blocks lie in the complement of $\mathcal G\cup\mathcal G^0$, so they have at most $(|\{f=0\}|+o(1))G+R$ cells. There use $0\le\#\text{knots}\le\#\text{cells}$.

**Regular blocks.** Within $3R$ cells of $x_b$, $f=f(x_b)+f'(x_b)(y-x_b)+O(\eta'|y-x_b|)$. So uniformly over the finitely many partitions concerned
$$c_n(I)/f(x_b)=\theta_bk^3/12+\Bigl(\sum_I\zeta_i\Bigr)^2\big/(kf(x_b))+O_R(\eta'/\eta),\qquad\theta_b=\frac{nf'(x_b)^2}{G^3f(x_b)},$$
and $(\zeta_i/\sqrt{f(x_b)})_i$ converges in law to iid $N(0,1)$, uniformly in $b$, because $nh\to\infty$.

* A cell boundary $d$ is *$M$-forced* if for all $k_1,k_2\le M$ splitting the bin with $k_1$ cells left and $k_2$ right of $d$ is a strict gain. This looks at $2M$ cells only. Let $E_b$: there are $M$-forced boundaries within $R^{3/4}$ cells of either end of the block, at distance at least $M$ from the ends. Let $d_1$ be the first and $d_2$ the last.
* **If $E_b$ holds and no bin of length above $M$ meets the block, then $d_1,d_2$ are knots, and between them the minimizer solves the local problem.** It then has between $m_b^-$ and $m_b^+$ bins there, the extreme numbers for that problem.
* *Limits.* As $n\to\infty$ and then $\eta'\to0$: $\Pr(E_b)\to p_R$ with $p_R\to1$ as $R\to\infty$, since forced sites are $M$-forced. $\Pr(m_b^-\ne m_b^+)\to0$, since the limit problem has a unique minimizer with a strict gap. And $\mathbb E[m_b^\pm\mathbf 1_{E_b}]=R\,\psi(\theta_b)+O(R\,\epsilon_R)$, $\epsilon_R\to0$, uniformly for $\theta_b$ in compact subsets of $(0,\infty)$. For the last claim note that in the limit problem bins of $K_\theta$ longer than $M$ meet the block with probability $O(RM^{-3}+M^{-2})=O(R^{-1/2})$.

*Long bins, pathwise.* Compare a minimizer with the partition into single cells: the total bias is at most $\mathcal K=\sum_i\{n\int_{\rm cell}(f-\bar f)^2+\zeta_i^2\}$. A bin longer than $M$ that meets a regular block contains $M$ consecutive cells within $3R$ cells of $x_b$, though perhaps not $x_b$. On them $f$ is affine with slope $f'(x_b)$ up to an error of at most $3\eta'Rh$, so by $\|a+b\|^2\ge\frac12\|a\|^2-\|b\|^2$ the bias of the bin is at least $c\,nh^3(\eta^2M^3-C\eta'^2R^2M)\ge c_\eta M^3$, because $\eta'$ is chosen after $R$. It is also at least $c_\eta R^3$ for each regular block inside the bin. Here bias grows with the interval. So it meets at most $C_\eta(\text{bias})/M^3$ regular blocks, and
$$\#\{\text{regular blocks met by bins longer than }M\}\le C_\eta\,\mathcal K\,R^{-3/2}.\tag{3}$$
$\mathcal K\le C_fG$ except with probability $e^{-cG}$: by Bernstein's inequality $\Pr(\zeta_i^2>t)\le2e^{-ct}$ for $t\le nh$, and $\max\zeta_i^2\le nh$ except with probability $Ge^{-cn^{2/3}}$. These blocks have at most $C_\eta GR^{-1/2}$ cells.

**Flat blocks.** Here $n\int_b(f-\bar f)^2\le C\eta'^2R^3$. If the block contains four knots, two adjacent bins lie in it, and by (2) one of finitely many contrasts $\frac{kk'}{k+k'}(\text{mean}-\text{mean}')^2$ of the $\zeta_i$ is at most $C\eta'^2R^3$.
For fixed $R$ this has limiting probability $o(1)$ as $\eta'\to0$. So flat blocks hold at most $3G/R+R\cdot\#\{\text{exceptional flat blocks}\}$ knots. Ties do not matter, (2) being a weak inequality.

**Conclusion.** The sums over blocks of $m_b^\pm\mathbf 1_{E_b}$, $\mathbf 1_{E_b^c}$, $\mathbf 1\{m_b^-\ne m_b^+\}$ and of the exceptional flat events have independent summands bounded by $R$, about $G/R$ of them. By Hoeffding each is within $\epsilon G$ of its mean except with probability $2e^{-c\epsilon^2G/R}$. So with such failure probability
$$\Bigl|\#\text{knots of }H-\sum_{b\text{ regular}}R\,\psi(\theta_b)\Bigr|\le\epsilon G\quad\text{on regular and flat blocks, for all minimizers }H\text{ at once.}$$
If $x_b,y\in\mathcal G$ lie in one block, $|f'(x_b)-f'(y)|\le2\eta'$. Also regular blocks lie in $\mathcal G$ up to a small share. On such a block $f\ge\eta/2$, so it does not meet $\{f=0\}$. Since $|f'(x_b)|\ge\eta$ and $\int_b|f'-f'(x_b)|\le2\eta'Rh$, the points with $f'=0$ fill at most a share $2\eta'/\eta$ of it. The rest of the block outside $\mathcal G$ lies in the complement of $\mathcal G\cup\mathcal G^0\cup\{f=0\}$, which has small measure.
So the sum is $G\int_{\mathcal G}\psi(nf'^2/(G^3f))dx$ up to $\epsilon G$. Order of choice: $\epsilon$, then $\eta$ (first pass, to fix the measure of the good set), $R$, then $\eta'$, $\delta$, then $n$.
Cells with $f\ge\eta/2$ are all occupied except with probability $Ge^{-c\eta nh}$, so knots and occupied bins agree there. Union over the $O(T)$ values of $G$, and pass to the sample at the cost $C\sqrt n$. This is the exponential bound, and Borel–Cantelli gives the rest, as $m_G/G\le1$. $\square$

*Convergence is uniform in $\lambda$ on compacts* because $\psi$ is uniformly continuous there and $\psi\to0$, $\psi\to1$ at the two ends.

## 5. Two uniform lemmas on rare time sets

$N$ has rate $\varepsilon^{-2}$ on $[0,1]$, $Z=\varepsilon N-t/\varepsilon$, $e(u)=\int(u')^2$, $X=Z-u$. $R$ denotes variables whose moments are all bounded by absolute constants, uniformly in $\varepsilon$, $a$ and the sets. $Q$ is the tube variable of the [draft](../note/count-growth.tex).

**Lemma 1 (the tube cannot hover over a rare set).** Let $S\subset[0,1]$ be Borel and deterministic, $\max(|S|,\varepsilon^2)\le\mu\le1$, $\varepsilon\le a\le1$. Then
$$\sup_{e(u)\le1}\int_S\mathbf 1_{\{|X|\le a\}}dt\le R\,a\,\mu^{1/7}.$$

*Reduction to $a=\varepsilon$.* $\mathbf 1_{|X|\le a}\le\varepsilon^{-1}\int_{-2a}^{2a}\mathbf 1_{|X-y|\le\varepsilon}dy$, and $u+y$ has the energy of $u$. So a bound $R\varepsilon\mu^{1/7}$ at width $\varepsilon$, uniform in $u$, gives $4Ra\mu^{1/7}$.

*Width $\varepsilon$.* This sharpens Proposition 9 of [limit-theorem.md](limit-theorem.md), which has exponent $\frac1{13}$. The exponent must exceed $\frac1{10}$ below. Take over its reduction to continuous $q$, $0\le q\le1$, $\int q\le2\mu$, its kernel $k$, $G_r$, the potential $\psi(t,x)=\int_t^1q(s)G_{s-t}(x)ds$ and the identity
$$\int_0^1q\,k(X)dt=\psi(0,X_0)-\int\psi_x(t,X)u'dt+\int g_1(t,X_-)dZ,\qquad g_1=\varepsilon^{-1}[\psi(t,x+\varepsilon)-\psi(t,x)].$$
Cut the $s$ integral at $s-t\in[b^2,4b^2)$, $b=2^i\varepsilon$, with $s-t<\varepsilon^2$ added to $b=\varepsilon$: $g_1=\sum_bd_b$. The bounds for $G_r,G_r'$ listed there give
$$|d_b|\le C\theta_b(t)\chi(x/b),\quad|\partial_xd_b|\le Cb^{-1}\theta_b(t)\chi(x/b),\quad\chi(y)=(1+|y|)^{-7},\quad\theta_b\le1,\quad\int\theta_bdt\le C\mu,\tag{4}$$
with $\theta_b(t)$ the mean of $q$ over $[t,t+4b^2]$ up to a constant. The same holds for the pieces of $\psi_x$.

* $\psi\le C\sqrt\mu$.
* *Energy.* $\|d_b(\cdot,X)\|_{L^2(dt)}^2\le C\min(\mu,Qb)$ by (4) and the tube lemma. Summing norms over $b$: at most $C(Q\mu)^{1/2}(1+\log\frac1\mu)$.
* *Martingale.* Fix $b$ and chain as in Lemma 1 of [mean-constant.md](mean-constant.md), with step functions $v_j$, $\|u-v_j\|_\infty\le a_j=2^{-j}$, from $a_j\asymp b$ to $a_j\le\varepsilon^3$. That proof uses only the size of the integrand, its support and its Lipschitz constant. Dependence on $t$ through a deterministic factor is harmless.
  The first sum, at $a_j\asymp b$, has integrand at most $C\theta_b$, squared integral at most $CV$ and at most $QR(1+j)^2b^{-2/3}$ active cells. So it obeys the bound below with $a_j=b$.
  An increment is at most $C\theta_ba_j/b$, so its squared integral is at most $C(a_j/b)^2V$, $V=\min(\mu,Qb)$. The active cells number at most $QR(1+j)^2(b^{1/2}/a_j+a_j^{-2/3})$, as there. The shells $|Z-v_j|\asymp2^ib$ cost factors at most $2^{-7i}2^{2i}$, which sum. Bernstein over lists gives
$$R(1+j)^C\Bigl\{V^{1/2}\Bigl(\frac{a_j^{1/2}}{b^{3/4}}+\frac{a_j^{2/3}}b\Bigr)+\varepsilon\Bigl(b^{-1/2}+\frac{a_j^{1/3}}b\Bigr)\Bigr\}.$$
  Over $j$ the first part sums to $R(1+\log\frac1b)^CV^{1/2}b^{-1/3}$, that is at most $R(1+\log\frac1b)^C\min(\mu^{1/2}b^{-1/3},b^{1/6})$. Over dyadic $b$ this is at most $R\mu^{1/6}(1+\log\frac1\mu)^C$.
  The second part sums over $j$ and $b\ge\varepsilon$ to at most $R\varepsilon^{1/3}(1+\log\frac1\varepsilon)^C\le R\varepsilon^{2/7}\le R\mu^{1/7}$. $\square$

**Lemma 2 (visited cells).** Let $S$ be a union of disjoint intervals with lengths in $[a^2,C_1a^2]$, $\varepsilon\le a\le1$, $\mu=|S|>0$. For all $e(u)\le1$ at once, at most $R\,a^{-1}\mu^{1/7}$ of them contain a zero of $X$ or $X(\cdot-)$. ($R$ depends on $C_1$.)

*Proof.* Let $S'$ be the union of the intervals $[l-a^2,l)$ over the intervals $[l,r)$ of $S$, except one or two at the start. They are disjoint, so $|S'|\le\mu$. If $[l,r)$ contains a zero then every $t\in[l-a^2,l)$ has $|X_t|\le C(O_t+a)$, $O_t=\sup_{r\le(C_1+1)a^2}|Z_{t+r}-Z_t|$.
Sort by the least $k\ge0$ with $O_t\le2^ka$. This $k$ has probability $p_k\le Ce^{-c2^k}$. By the predictable counting argument of Lemma 2 in [tolerance.md](tolerance.md), restricted to $S'$ and with $\theta=1$, the time in $S'$ with $|X_t|\le C2^ka$ and this $k$ is at most
$Cp_k\int_{S'}\mathbf 1_{|X|\le C'2^ka}dt+Ra^2(2^ka)^{-2/3}(1+\log\frac1a)^4$. Use Lemma 1, sum over $k$ and divide by $a^2$. (Radii above one have probability $Ce^{-c/a}$.) The error $a^{-2/3}(1+\log\frac1a)^4$ is at most $Ca^{-1}\mu^{1/7}$, since $\mu\ge a^2$. $\square$

## 6. Theorem 2(b): the upper bound

Partition $[0,1]$ into finitely many fixed intervals $U$ with $P(U)\le\frac12$ and $\sup_Uf\le2\inf_Uf=:2f_U$. "Dyadic" means dyadic relative to $U$. $J_n=n^{4/15}G^{1/5}$. $\nu>0$ is small and fixed. All $o(\cdot)$ are for fixed partition and $\nu$.

**Blocks.** Bisect $U$ while $|B|\ge8h$ and ($n|B|^2F_B>f_U$ or $|B|>1/(\nu T)$). Call the final intervals $\mathcal B_U$. A final block with $n|B|^2F_B>f_U$ has length below $8h$. Call it *singular*.

*Number.* If $B(x)$ is the block at $x$ then $|B(x)|^{-1}\le2(n\bar g/f_U)^{1/3}+2\nu T+|U|^{-1}$, where $\bar g$ is the mean of $f'^2$ over the parent. So $|B(x)|^{-1}/T$ is dominated by $C(\mathcal M(f'^2)/f_U)^{1/3}+C_\nu$ with the maximal function $\mathcal M$, which is integrable because $\mathcal M(f'^2)$ is in weak $L^1$. Its upper limit is at most $2(f'^2/f_U)^{1/3}+2\nu$ almost everywhere: either the blocks at $x$ shrink and $\bar g\to f'(x)^2$, or $|B(x)|^{-1}$ stays bounded. Hence
$$|\mathcal B_U|=\int_U\frac{dx}{|B(x)|}\le(b_U+o(1))T,\qquad b_U=2f_U^{-1/3}\int_U|f'|^{2/3}dx+2\nu|U|.\tag{5}$$
*No sum over blocks of a disjoint family of parents is used, since parents can be nested.* On singular blocks $\mathcal M(f'^2)\ge cf_UG^3/n\to\infty$. As $\lambda|\{\mathcal M(f'^2)>\lambda\}|\to0$, there are $o(G\cdot n/G^3)=o(T)$ of them.

**Energy.** $\mathcal E_J=n\int_J(H-f)^2/f$. For all minimizers at once, $\mathcal E_U\le C(|\mathcal B_U|+o(T))R$.
*Proof.* Change $H$ as follows. Put knots at the grid points on either side of each end of $U$, and between them use one bin per block, with ends snapped to the grid. For the new bias inside, nonsingular blocks cost at most $Cf_U$ each, and singular ones and the slivers from snapping together at most $CnF_U/G^2=o(T)$.
The noise is a sum of variables with all moments at most $C_pf_U$. The pieces of the old bins outside $U$ keep at most their old bias, and by Bernstein's inequality the noise of a piece $I$ is at most $R\,C\{\sup_If\,\log n+\frac{\log^2n}{n|I|}\}$. As $|I|\ge1/G$ the second term is at most $\frac Gn\log^2n\to0$. Compare the costs on everything that changed. $\square$
(**The second term matters when $f$ is small.** Relative to $f_U$ it is $\frac G{nf_U}\log^2n$. See the proof of Proposition 4.)

**Cells.** $\kappa=c_0/(G^2n)$. For $Y\ge1$ let $\mathcal Q_Y$ be the maximal dyadic $Q\subset U$ with
$$|Q|^4F_Q\le\kappa Y^5f_U,\qquad|Q|\le c_1Y\,nf_U/G^2 .$$
Both conditions pass to subintervals, so $\mathcal Q_Y$ partitions $U$ and coarsens as $Y$ grows. For constant $f'$ the cells have length about $Y(G^2nf'^2/f)^{-1/5}$. All cells satisfy $n|Q|\ge n^{c}$.
Let $v_Y$ be the number of cells of $\mathcal Q_Y$ in $U$ that contain a knot.

**Lemma 3 (visited cells, variable size).** There is $K_U$, with moments bounded by absolute constants for large $n$, such that for all minimizers and all $Y=2^k$, $k\ge0$,
$$v_Y\le9\min(|\mathcal B_U|,|\mathcal Q_Y|)+K_UY^{-3/8}J_U,\qquad J_U=J_n\,c_0^{-1/10}|U|^{1/5}b_U^{4/5}+C_\nu c_1^{-1/2}Gn^{-1/3}f_U^{-1/2}.$$

*Proof.* Singular blocks have at most 9 grid points each. Let $B$ be another block. If it lies in one cell it adds at most one. Otherwise bisect it while the node $B'$ has $\mathcal E_{B'}>1$ and lies in no single cell.

*(i) Final node with energy at most one, in no single cell.* In the coordinate $\tau=(F(x)-F(l))/P(B')$, with $\varepsilon=(nP(B'))^{-1/2}$, this is the setting of section 5. A cell $Q\subset B'$ of length $w$ has a parent $\tilde Q\subset B'$ violating one of the two conditions.
Let $w_0^5=|B'|\kappa Y^5f_U/F_{B'}$. If the first is violated, parents of equal length are disjoint, so there are at most $Cw^4F_{B'}/(\kappa Y^5f_U)$ such cells. They cover a share $\mu\le C\min(1,(w/w_0)^5)$ of $B'$. By Lemma 2 those visited number at most
$$R\Bigl(\frac{|B'|}w\Bigr)^{1/2}\min\Bigl(1,\frac w{w_0}\Bigr)^{5/7}.$$
**Since $\frac57>\frac12$ this sums over dyadic $w\le|B'|$ to at most $R(|B'|/w_0)^{1/2}$.** If the second is violated, $w$ is within a factor two of $c_1Ynf_U/G^2$: only one size. In total at most $R_{B'}\Phi(B')Y^{-1/2}$ cells are visited, with
$$\Phi=\Phi_1+\Phi_2,\quad\Phi_1(B')=|B'|^{2/5}\Bigl(\frac{F_{B'}}{\kappa f_U}\Bigr)^{1/10},\quad\Phi_2(B')=|B'|^{1/2}\frac G{(c_1nf_U)^{1/2}} .$$
*(ii) Final node inside one cell.* It adds at most one, and its parent $B''$ lies in no cell. So $B''$ violates one of the conditions, which says exactly $\Phi(B'')Y^{-1/2}\ge c$. Charge it there.

*Sum.* The nodes used at depth $i$ number at most $C(\mathcal E_U+|\mathcal B_U|)$. Over **all** nodes at depth $i$, $\sum\Phi_1^4\le2^{-i}\sum_B\Phi_1(B)^4$ by Hölder ($2^{-8i/5}2^{3i/5}$), and $\sum\Phi_2^4=2^{-i}\sum_B\Phi_2(B)^4$. By Hölder with exponents $\frac34,\frac14$ the total is at most
$$C\,Y^{-1/2}\sum_i(\mathcal E_U+|\mathcal B_U|)^{3/4}\Bigl(\sum_{\text{depth }i}R_{B'}^4\Phi(B')^4\Bigr)^{1/4}.$$
On nonsingular blocks $\Phi_1(B)\le(n\kappa)^{-1/10}|B|^{1/5}=c_0^{-1/10}(G|B|)^{1/5}$, so $\sum_B\Phi_1^4\le CG^{4/5}|\mathcal B_U|^{1/5}|U|^{4/5}$. With (5) this gives $CY^{-1/2}c_0^{-1/10}G^{1/5}(b_UT)^{4/5}|U|^{1/5}$, and $T^{4/5}=n^{4/15}$. For $\Phi_2$ use $|B|\le1/(\nu T)$, so $\sum\Phi_2^4\le C(G^2/(c_1nf_U))^2/(\nu T)$, which gives the second term.
Replacing $Y^{-1/2}$ by $Y^{-3/8}$ lets one variable serve all $k$. $\square$

*Concentration.* The $R_{B'}$ at one depth are independent, and $\max|B|\le1/(\nu T)$. By Chebyshev's inequality at each depth and each $k$ the inner sums are at most twice their mean bounds, with total failure probability $O_\nu(T^{-c})$. The same holds for $\mathcal E_U$. So **$K_U\le K_0$, absolute, with probability tending to one.**

**Levels.** Take three consecutive knots $p<e<e'$ of a minimizer, that is two adjacent bins $I=[p,e)$, $I'=[e,e')$. If all lie in one $U$ let the *level* be the least $k\ge0$ such that they lie in one cell of $\mathcal Q_{2^k}$. The triples of level at least $k\ge1$ number at most $2(v_{2^{k-1}}-1)_+$ in $U$. By Lemma 3 the sum of all levels is at most
$$\sum_i k_i\le2\sum_U\sum_{k\ge0}(v_{2^k}-1)_+\le C\sum_UK_UJ_U+o(J_n).\tag{6}$$
For the $o(J_n)$: $|\mathcal Q_Y|\le1+C_fY^{-1}\{(G^2n)^{1/5}+G^2/n\}$ by the maximal function again, so $\sum_k\min(|\mathcal B_U|,|\mathcal Q_{2^k}|-1)\le C_fT\log(2+G/T)=o(T(G/T)^{1/5})$. Also $J_n=T(G/T)^{1/5}$.

**The first moment.** By (2) consecutive bins satisfy $|D_{I'}-D_I|\le|\bar f_I-\bar f_{I'}|\le(|Q|F_Q)^{1/2}$ if they lie in $Q$. Given $I$, its count and $e'$, this restricts $N(I')$ to an interval of length $2n|I'|(|Q|F_Q)^{1/2}$, and each value has probability at most $C(n|I'|f_U)^{-1/2}$. So the sum over $e'\in Q$, $Q\in\mathcal Q_Y$, of the conditional probabilities is at most
$$C\,G|Q|\Bigl\{(|Q|F_Q)^{1/2}\Bigl(\frac{n|Q|}{f_U}\Bigr)^{1/2}+(n|Q|f_U)^{-1/2}\Bigr\}\le C\bigl(c_0^{1/2}Y^{5/2}+c_1^{1/2}Y^{1/2}\bigr).\tag{7}$$
**The scales $G^2n|Q|^4F_Q$ and $G^2|Q|/n$ in the definition of the cells are exactly these two terms.** The second one pays for ties. Choose $c_0,c_1$ absolute so that level $0$ has weight at most $\frac1{16}$. Level $k$ has weight at most $C2^{5k/2}$. Triples meeting two different $U$ number at most $C_f$ and have weight at most $G$.

Consider chains of knots and counts that satisfy (2), have $m$ bins and $\sum k_i\le s$. There are at most $2^{s+m}$ level sequences, at most $s$ entries are nonzero, and so in the Poisson model
$$\mathbb E\#\{\text{such chains}\}\le G^{C_f}\,2^{s+m}\,16^{-(m-s)}\,C^s2^{5s/2}\le G^{C_f}e^{Cs}2^{-3m}.\tag{8}$$
For $m\ge\Lambda s$ with $\Lambda$ absolute this is at most $G^{C_f}e^{-m}$, which beats $C\sqrt n$ once $s\ge cJ_n$. With (6), and $K_U\le K_0$ with probability tending to one, $m_G^+\le C\sum_UJ_U+o(J_n)$.
For the mean apply (8) with $s$ running through $2^i\sum J_U$, so $\mathbb Em_G^+\le C\,\mathbb E\sum_UK_UJ_U+o(J_n)$.

**The integral.** If $G=o(n^{3/4})$ then $Gn^{-1/3}=o(J_n)$, so $\limsup m_G^+/J_n\le C\sum_U|U|^{1/5}b_U^{4/5}$. Let $\nu\to0$. As the partition is refined, $\sum_U|U|(|U|^{-1}\int_U(f'^2/f_U)^{1/3})^{4/5}\to\int(f'^2/f)^{4/15}$, by martingale convergence and uniform integrability.
For $G\le C_0n^{3/4}$ the second term of $J_U$ is $O(J_n)$. $\square$

## 7. Theorem 2(a): the lower bound, and Theorem 0 completed

**Localization.** Let $\varpi$ be a small absolute constant. By Lebesgue's theorem, Egorov and Vitali there are finitely many disjoint intervals $U$, with numbers $f_U>0$, $s_U\ne0$, such that $f\in[f_U,2f_U]$ on $U$ and:

* a set $\mathcal G_U\subset U$ with $|U\setminus\mathcal G_U|\le\varpi|U|$ has $|f'(x)/s_U-1|\le\varpi$ and $|\int_x^y|f'-f'(x)||\le\varpi|s_U||y-x|$ for $x\in\mathcal G_U$, $|y-x|\le\delta$, and $\int_{U\setminus\mathcal G_U}f'^2\le\varpi s_U^2|U|$,
* $\sum_U|U|(s_U^2/f_U)^{4/15}\ge c\min(\mathcal I(f),M)$.

Fix one $U$ and drop the index. $\ell=(f_U/(ns^2))^{1/3}$, $w_U=(G^2ns^2/f_U)^{-1/5}$, $J=|U|(\ell w_U)^{-1/2}=|U|J_n(s^2/f_U)^{4/15}$. It suffices that **every minimizer has at least $\eta J$ knots in $U$, with probability tending to one, $\eta$ absolute** (depending on $C_0,f$ if only $G\le C_0n^{3/4}$).
Lemma 3 and the energy bound use $f\ge f_U$ on $U$ only, so they hold here, with $\nu=(s^2/f_U)^{1/3}$. Below $w=Mw_U$, with $M$ a large constant. $X=Z-u=(N-nA)/T$ in the coordinate $t=TF(x)$, and $a^2=Tf_Uw$. So $w/\ell\to0$ and $Gw\to\infty$.

**Step 1 (tube mass).** *With probability tending to one all minimizers have $|\{x\in\mathcal G_U:|X|\le a\}|\ge c_2|U|(w/\ell)^{1/2}$, $c_2$ absolute.*

* *Fixed width.* Let $a_0$ be a fixed small multiple of the natural unit $(f_UT\ell)^{1/2}$. The local limit, Proposition 5 of limit-theorem.md, holds on our grid: near a random place of $\mathcal G_U$ the pair (path, fit) converges to Brownian motion and its ground state. Its proof needs two changes. The energy bound is the one of section 6. In the optimality step the inner points of the finite partition are rounded to the grid, whose mesh in $t$ is $O(T/G)\to0$. The end points are knots of $H$, so they are on the grid.
  Proposition 5 also asks that the error in (2.1) there vanish uniformly on the set of places, while $\mathcal G_U$ has the fixed error $\varpi$. So apply it to a compact $\mathcal G'\subset\mathcal G_U$ with $|\mathcal G_U\setminus\mathcal G'|\le\varpi|U|$ on which $\sup_{0<|y-x|\le r}|f(y)-f(x)-f'(x)(y-x)|/|y-x|\to0$ uniformly as $r\to0$ (Egorov). The integral over $\mathcal G_U$ is not smaller.
  (Pass to subsequences along which the exceptional probabilities are summable, then argue path by path as there.) Hence $\frac1T\int_{TF(\mathcal G')}\rho_{a_0}(X)dt$ tends in probability to its Brownian value, which is at least half the value with density $\kappa$, for $a_0$ small.
* *From $a_0$ to $a$.* Corollary 4 of mean-constant.md at the two widths, on the leaves of its Theorem 2, gives $|\int_U\rho_a(X)-\int_U\rho_{a_0}(X)|\le Ca_0^{1/14}$ in natural units per unit length. The other error $1/(Ta)$ tends to zero because $nw\ge n^c$.
* *Off $\mathcal G_U$.* On leaves use Lemma 1 with $S=U\setminus\mathcal G_U$. At each depth at most a share $2\sqrt\varpi$ of the leaves has more than a share $\sqrt\varpi$ of $S$. The Hölder sum gives tube time at most $C\varpi^{1/30}|U|(w/\ell)^{1/2}$, which is small against $c_2$ for $\varpi$ small. $\square$

**Step 2 (removals).** Suppose a minimizer has at most $\eta J$ knots in $U$. Remove from the set of step 1

* points within $8w$ of a knot or of the middle of a bin: measure at most $C\eta Jw=C\eta\sqrt M\,|U|(w/\ell)^{1/2}$,
* points in bins longer than $R\ell$, $R$ a large constant. Such a bin of length $l$ that meets $\mathcal G_U$ costs at least $cns^2l^3$ (and $l\le\delta$ for large $n$). By the energy bound these bins meet at most $C|U|/(\ell R^2)$ pieces of length $\ell$. The pieces are chosen by the data, so their leaf constants need not be typical, and Hölder's inequality has to run over all candidates. With pieces of length $\ell$ as roots, the leaves used at depth $i$ number at most $C\frac{|U|}\ell\min(1,2^iR^{-2})$. So the tube time is at most
$$C|U|\Bigl(\frac w\ell\Bigr)^{1/2}\sum_i2^{-i/2}\min(1,2^iR^{-2})^{3/4}\,2^{i/4}\le C R^{-1/2}|U|\Bigl(\frac w\ell\Bigr)^{1/2},$$
  by fourth moments of the leaf constants (largest term at $2^i\asymp R^2$),
* points whose window $[x-w,x+w]$ has energy above one: measure at most $C|U|w/\ell$, which is of smaller order,
* points of $U$ before its first or after its last knot. There a chain (step 4) does not determine $u$. If such a point lies in a bin longer than $R\ell$ it is already removed. The others have measure at most $2R\ell=o(|U|(w/\ell)^{1/2})$, since $w\gg\ell^3$. If $U$ has no knot, one bin covers it, and the second item removes everything.

For $R$ large and $\eta\sqrt M$ small, half remains. Call these points *active*. An active $x$ lies in the left or right half of a bin of length between $16w$ and $R\ell$, and its forward (left half) or backward (right half) window stays in that half. For fixed knots and counts, whether $x$ in a left half is active depends on the past $\mathcal F_x$ only.

**Step 3 (profitable points).** Let $x$ be active, left half, and let $y\in[x+\frac w2,x+w]$ be a grid point. Put $z=A(y)-P_n[0,y)$, $\sigma=\operatorname{sgn}s$. The bin contains $x\in\mathcal G_U$, so $|\bar f_{\rm right}-\bar f_{\rm left}|\ge\frac{|s|}2(1-C\varpi)|{\rm bin}|$ with sign $\sigma$.
By the split formula a split at $y$ pays if $0<\sigma z<|s|w^2$. So for a minimizer no such $y$ exists.
In counts the strip has length $n|s|w^2=M^2n|s|w_U^2$, which is at least $2$ for all large $n$ if $G=o(n^{3/4})$, and for $M\ge M(C_0,f)$ if $G\le C_0n^{3/4}$. Given $\mathcal F_x$, $N[x,y)$ is Poisson with mean of order $nf_Uw$, and the target lies within $C(nf_Uw)^{1/2}$ of the mean, by $|X_x|\le a$ and the window energy. By the local limit theorem the number $\mathcal N$ of profitable $y$ has
$$\mathbb E[\mathcal N|\mathcal F_x]\ge c\,Gw\frac{n|s|w^2}{(nf_Uw)^{1/2}}=cM^{5/2},\qquad\mathbb E[\mathcal N^2|\mathcal F_x]\le\mathbb E[\mathcal N|\mathcal F_x](1+CM^{5/2}).$$
So $\Pr(\mathcal N>0|\mathcal F_x)\ge p_0>0$, absolute.

**Step 4 (union bound).** Fix a chain: knots in $U$ and counts between them. Suppose at least half of the active set is in left halves. On each lattice $x_0+w\mathbb Z$, $\mathbb E\prod(1-\mathbf 1_{\rm active}\mathbf 1_{\mathcal N>0})e^{p_0\mathbf 1_{\rm active}}\le1$. Averaging over $x_0$ with Jensen's inequality,
$$\Pr\{\text{chain fits, active measure}\ge c_3|U|(w/\ell)^{1/2},\text{ no profitable point}\}\le e^{-cM^{-1/2}J}\prod_I\min\{1,C(n|I|f_U)^{-1/2}\}.$$
The product survives because the windows use only the first half of each bin, and the second half still randomizes its count. Right halves are treated by time reversal. Sum over chains satisfying (2), as in (7) and (8). The levels obey
$$\sum k_i\le\sum_{k\ge1}\min\{\eta J,2(v_{2^{k-1}}-1)_+\}\le C\eta\log(K_0/\eta)J+o(J).$$
So the sum is at most $n^C\exp\{C\eta\log(K_0/\eta)J+o(J)-cM^{-1/2}J\}\to0$ for $\eta$ small. Order of constants: $\varpi$, $R$, $M$, $\eta$. $\square$

**Theorem 0, the bounds $\theta^{4/15}$.** Take $f_0(x)=(\alpha+\beta x)^2$ on $[0,1]$ with $\alpha,\beta>0$ fixed. Then $f_0'^2/f_0=4\beta^2$ is constant, and Theorem 1 gives $m_G^\pm/T\to\lambda\psi(4\beta^2/\lambda^3)$. If $\psi(\theta_j)\theta_j^{-4/15}$ tended to $0$ or $\infty$ along some $\theta_j\to0$, put $\lambda_j=(4\beta^2/\theta_j)^{1/3}\to\infty$ and choose $n_j$ so large that $m_{G_j}^\pm/n_j^{1/3}$ is within a factor two of $\lambda_j\psi(\theta_j)$, with probability at least $\frac12$, and $G_j\sim\lambda_jn_j^{1/3}=o(n_j^{3/4})$.
Theorem 2 along this sequence says that $m_{G_j}/n_j^{1/3}\asymp\lambda_j^{1/5}$, that is $\psi(\theta_j)\asymp\lambda_j^{-4/5}\asymp\theta_j^{4/15}$. Contradiction. On compact subsets of $(0,1]$ use continuity and $\psi>0$. $\square$ In Lean this is [`psi_order`](../lean/SmallClaims/UsedPlaces.lean). It takes the order for all grids at once from `grid_count_full`, so it needs no sequence $\theta_j$.

## 8. Zeros, and the normal density

**Why zeros matter.** At a Lebesgue point with $f=f'=0$ both the bias and the noise at scale $h$ vanish, but not at the same rate. A variation $\delta h$ of cell averages gives bias $nh^3\delta^2$, while the noise per cell is only about $f\lesssim\delta h$. So **tiny irregularities of $f$ force knots.**

**Theorem 3(a).** For $j\ge1$ put in the middle of each dyadic interval $I$ of length $h_j=2^{-j}$ a tent of base $\epsilon_jh_j$ and height $\eta_IA_jh_j$, with $\epsilon_j=c/j^2$, $A_j=j^{-3}$ and independent uniform $\eta_I\in[0,1]$. Let $f$ be the sum, normalized.
The norm of the derivative of level $j$ is at most $2A_j\epsilon_j^{-1/2}=Cj^{-2}$, so $f\in H^1$. $f$ vanishes off the tents, and $\sum\epsilon_j<\frac12$.

*Cell averages differ.* Let $\bar f_i$ be the average on grid cell $i$. The cell contains a dyadic $I$ with $h_j\ge h/4$, whose tent adds $\eta_I\cdot cA_j\epsilon_jh_j^2/h$. Given all other tents, $|\bar f_i-\bar f_{i+1}|\le\delta h$, $\delta=(\log G)^{-7}$, has probability at most $C(\log G)^{-2}$. The events for even $i$ are conditionally independent, likewise for odd $i$.
By Hoeffding and Borel–Cantelli, for almost every choice of $\eta$ and all large $G$ all but $o(G)$ adjacent pairs have $|\bar f_i-\bar f_{i+1}|>\delta h$. The same holds for $\bar f_i>\delta h$. (This is for the sum before normalization. The normalizing constant depends on all $\eta_I$, but for a fixed choice it is one positive number, so it only changes constants.) Fix such $\eta$.

*Refinement.* Let $2^{J_0}\approx G^{1/2}$. The complement of the tents of level at most $J_0$ has at most $2^{J_0+1}$ components. There $f\le C2^{-J_0}$. Refine a minimizer by all grid points in these components. The noise rises by at most the noise of the new cells, at most $CG2^{-J_0}\log n+o(1)$ with summable failure, plus that of at most $2^{J_0+2}$ remaining pieces, each at most $C\log n$. Both hold for all grid intervals at once by Bernstein's inequality, since $nh\gg\log n$.
The bias falls by at least $\frac14nh^3\delta^2$ for each good adjacent pair that was in one bin. Optimality gives
$$\#\{\text{unsplit good pairs}\}\le C\,G^{1/2}\log n\cdot\frac{G^3}n\,\delta^{-2}=o(G)\qquad\text{if }G\le n^{2/5-s}.$$
So almost all cells there are bins of their own, and they are occupied, since $n\delta h^2\ge n^c$. This gives $m_G^-\ge(|\{f=0\}|-o(1))G$. For $G\sim\lambda T$ add the regular blocks of section 4. They have $f\ge\eta$, so they are other cells.

**Theorem 3(b).** Use only the levels $j_m=m!$, with $\epsilon=c/m^2$, $A=m^{-3}$. At $G=2^{j_m-2}$, $n=\lceil G^{1/\beta}\rceil$, remove the tents of levels up to $j_{m-1}$. There are $G^{o(1)}$ components, and in them $f\le Ch$. So the noise increase is at most $C+G^{o(1)}\log n$ in mean, hence at most $G^{o(1)}$ with probability tending to one, and the unsplit good pairs number at most $G^{o(1)}G^3/n=o(G)$ for $\beta<\frac12$.

**Theorem 3(c).** $\int f'^2<\infty$ because slopes are bounded. On tent $k$, $\int(f'^2/f)^{4/15}\asymp w_k^{11/15}$, and the sum diverges. Order the tents from left to right with decreasing size. Let $k_0=\lceil G^3/n\rceil$ and refine a minimizer by all grid points to the right of tent $k_0$.
Two adjacent cells on one side of a tent have averages differing by $ch$. As above the number $\mathcal U$ of unsplit such pairs satisfies
$$c\,nh^3\,\mathbb E\,\mathcal U\le CG\sum_{k\ge k_0}w_k^2+C\log n\le\frac{CG}{k_0\log^4k_0}+C\log n,\qquad\mathbb E\,\mathcal U\le\frac{CG}{\log^4G}+\frac{CG^3\log n}n=o\Bigl(\frac G{\log G}\Bigr).$$
Tents $k_0\le k\le cG/\log^2G$ have base at least $16h$ and contain at least $cG\sum w_k\ge cG\bigl(\frac1{\log k_0}-\frac{1+o(1)}{\log G}\bigr)$ such pairs. Since $k_0=G^{3-1/\beta+o(1)}$ and $3-1/\beta<1$, this is at least $c_\beta G/\log G$. Cells at distance $h$ from the base points have mean count at least $cnh^2=n^{1-2\beta+o(1)}$, so they are occupied. $\square$

### Proof of Proposition 4

**Lower bound.** Section 7 on a fixed interval, say inside $[\frac12,2]$. It uses the fit near this interval only. The bound in mean follows from the one in probability.

**Upper bound, set-up.** By symmetry take $x\ge0$. Use the intervals of a fixed partition of $[0,1]$ as in section 6. Divide $[1,M_n]$ into intervals $U=[x,x+r_U)$ with $\frac1{4(1+x)}\le r_U\le\frac1{2(1+x)}$. Then $\sup_U\varphi_0\le2\inf_U\varphi_0=:2f_U$, because $xr_U+\frac12r_U^2\le\frac58<\log2$.
Put $n_U=nP(U)$, $G_U=Gr_U$. So $n_U\asymp nf_Ur_U$ and $G_U/n_U\asymp G/(nf_U)$. Stretched to unit length, $\varphi_0/f_U$ on $U$ lies in a fixed bounded set of $C^1$ functions with slope at least $c$ in absolute value. Consecutive $n_U$ fall geometrically, up to a factor two from the freedom in $r_U$. Number the $U$ outwards and split them once:

* *range 1:* $U$ before the first one with $n_U<n^{0.51}$,
* *range 2:* from there on, before the first one with $n_U<n^{0.34}$,
* *range 3:* the rest.

Intervals with $n_U\ge n^{0.34}$ have $x\le C\sqrt{\log n}$, and there are $O(\log n)$ of them. A bin is charged to the $U$ with its first observation.

*Good event.* With probability at least $1-n^{-p}$, for any fixed $p$, all grid intervals $I$ in the core satisfy $|N(I)-nP(I)|\le C_p\{(nP(I)\log n)^{1/2}+\log n\}$. So the noise $n|I|D_I^2$ is at most
$$C_p\Bigl\{\sup_I\varphi_0\,\log n+\frac{\log^2n}{n|I|}\Bigr\}.\tag{9}$$

**Step 1 (short bins).** *On the good event, a bin of a minimizer with left end $y\ge0$, $n\varphi_0(y)\ge C(1+y)\log n$, has length at most $r=1/(1+y)$. No bin contains $[0,1]$.*

Suppose $[y,z)$ is longer than $r$. Split it at a grid point within $1/G$ of $y+\frac r2$. As $\varphi_0$ decreases, $\bar f_2$ is at most the mean over the part up to $y+r$. In the variable $s=(x-y)/r$ the density is $\varphi_0(y)\exp(-yrs-\frac12r^2s^2)$, and $yr+r=1$. So $\bar f_1-\bar f_2\ge c\varphi_0(y)$ with $c$ absolute. (Numerically the difference is at least $0.2\varphi_0(y)$ for a split at the middle.)
Both parts are longer than $r/3$ and have means at most $\varphi_0(y)$. So $D_i^2\le C\varphi_0(y)\frac{\log n}{nr}$, where the second term of (9) is smaller since $n\varphi_0(y)r\ge\log n$. By (1) the split is a gain if $\varphi_0(y)\ge C\frac{\log n}{nr}$.
A bin containing $[0,1]$ costs at least $cn$. The partition into single cells costs, by (9), at most $C\{nG^{-2}+G\log n+M_nG^2n^{-1}\log^2n\}=O(n^{5/6}\log^2n)$, as $M_n\le n$. So such a bin does not occur. $\square$

Hence a bin that crosses an end of a $U$ in range 1 or 2 stays where $\varphi_0\asymp f_U$, because $\varphi_0$ changes by at most a factor $e^{3/2}$ along it. (Its left end is nearer to zero, so step 1 applies to it.)

**Step 2 (energy, ranges 1 and 2).** *For every $q$, with probability at least $1-C_qn^{-q}$, all minimizers have $\mathcal E_U\le Cn_U^{1/3}$.*

Change $H$ as in section 6: knots at the grid points on either side of each end of $U$, and in between $\lceil n_U^{1/3}\rceil$ bins of nearly equal length, snapped to the grid. Their length is $r_Un_U^{-1/3}$, that is $G_Un_U^{-1/3}\ge n^{0.06}$ cells. All costs below are divided by $f_U$.

* *Bias inside.* At most $\frac{Cn}{f_U}(r_Un_U^{-1/3})^2\int_U\varphi_0'^2\le Cnf_Ur_Un_U^{-2/3}\le Cn_U^{1/3}$, since $|\varphi_0'|\le Cf_U/r_U$. The cells across the ends add at most $Cn_UG_U^{-3}=o(1)$.
* *Noise inside.* In the Poisson model it is a sum of $\lceil n_U^{1/3}\rceil$ independent variables with all moments bounded, because each new bin has mean count of order $n_U^{2/3}\ge1$. By Rosenthal's inequality it exceeds $Cn_U^{1/3}$ with probability at most $C_pn_U^{-p}$, for every $p$. As $n_U\ge cn^{0.34}$ this is below $n^{-q}$.
* *Cut pieces.* These are the two cells across the ends of $U$ and what is left of the bins of $H$ that crossed them. **Such a piece may be a single cell**, but not shorter. By step 1 and (9) its noise is at most
$$C\Bigl(\log n+\frac{G_U}{n_U}\log^2n\Bigr)\le C\bigl(\log n+n^{5/12-0.34}\log^2n\bigr)=O(n^{0.077}\log^2n)=o(n_U^{1/3}),\tag{10}$$
  because $n_U^{1/3}\ge cn^{0.113}$. If one bin covers $U$ the same holds for its two remainders. At $\pm M_n$ nothing is cut, since these are knots.
* The pieces outside $U$ keep at most their old bias. Optimality gives the claim. $\square$

**Below $n^{0.34}$ this would fail.** For $n_U$ near $\log^3n$ the middle term of (10) is about $n^{5/12}$, while $n_U^{1/3}\approx\log n$. The first version of this note overlooked it.

**Step 3 (range 1).** The region covered by $[-1,1]$ and range 1 on both sides is one interval. Section 6 applies to it, uniformly in $U$, after stretching each $U$ to unit length with sample size $n_U$ and grid size $G_U$. What has to be checked:

* *Blocks.* The stretched densities have bounded slope and $n_U/G_U^3\le Cn^{-1/4}(\log n)^{3/2}\to0$, so there are no singular blocks. With $\nu=1$, $b_U\asymp1$ and $|\mathcal B_U|\asymp n_U^{1/3}$. The energy bound is step 2.
* *Cells.* They must hold many observations. The first condition gives mean counts at least $cn_U^{3/4}G_U^{-1/2}\ge n^{0.17}$, the second at least $cn_U^2G_U^{-2}\ge n^{0.18}$.
* *Lemma 3* gives $J_U\le C\{n_U^{4/15}G_U^{1/5}+G_Un_U^{-1/3}\}$. The moments of $K_U$ are bounded uniformly in $U$, and $K_U\le K_0$ for all $U$ at once except with probability $\sum_UCn_U^{-c}\to0$. The condition $G_U\le Cn_U^{3/4}$ fails for $n_U\ll n^{5/9}$, but section 6 uses it only to estimate the second term.
* *Main terms.* $n_U^{4/15}G_U^{1/5}\asymp n^{4/15}G^{1/5}f_U^{4/15}r_U^{7/15}\asymp n^{4/15}G^{1/5}\int_U(x^2\varphi_0)^{4/15}dx$, since $x\asymp1/r_U$ on $U$. The sum over $U$ is at most $Cn^{4/15}G^{1/5}\int_{\mathbb R}(x^2\varphi_0)^{4/15}dx$.
* *Second terms.* At most $Cn^{5/12-0.17}\le Cn^{0.247}$ each, $O(\log n)$ of them.
* *(6).* The first term of Lemma 3 adds at most $C\sum_Un_U^{1/3}\log n\le Cn^{1/3}\log n=o(n^{7/20})$.
* *(7), (8).* $c_0,c_1$ are absolute. Triples meeting two different $U$ number $O(\log n)$. Each has weight at most the number of grid points, which is at most $n^2$, and so has the choice of the first knot. In (8) this replaces $G^{C_f}$ by $e^{O(\log^2n)}$, which is harmless as $s\ge cn^{7/20}$.

So this region has at most $Cn^{7/20}$ bins with probability tending to one.

**Step 4 (range 2).** *Each $U$ has at most $K_Un_U^{2/3}$ occupied bins, $\mathbb EK_U\le C$, on the event of step 2.*

This is the draft's upper bound, which does not see the grid. Work in the Poisson model. Cut $U$ into $p_U=\lceil n_U^{1/3}\rceil$ roots of equal probability, each with mean count $\lambda\asymp n_U^{2/3}$. Bisect, in probability, while the energy exceeds one and the mean count is at least $2$. At depth $i$ there are $p_U2^i$ candidates, with mean count $\lambda2^{-i}$.
At most $C(\mathcal E_U+p_U)\le Cp_U$ of them are used, since parents have energy above one.
On a leaf $B$ of energy at most one, stretched to unit length with $\varepsilon=(\lambda2^{-i})^{-1/2}$, the tube lemma bounds the number of occupied bins with first observation in $B$ by $1+(Q+2)/\varepsilon\le K_B(\lambda2^{-i})^{1/2}$. In the last generation use the number of observations. The $K_B$ have bounded fourth moments and depend on the counts in $B$ only. By Hölder, depth $i$ contributes in mean at most
$$C\,p_U^{3/4}\bigl(p_U2^i\cdot\lambda^24^{-i}\bigr)^{1/4}=C\,p_U\lambda^{1/2}2^{-i/4}\le Cn_U^{2/3}2^{-i/4}.$$
Sum over $i$. As $P(U)\le\frac12$, the sample costs a constant factor. $\square$

Summed over range 2 this is $O(n^{0.34})$ in mean, because $n_U$ falls geometrically from at most $Cn^{0.51}$. By Markov's inequality it is $o(n^{7/20})$ with probability tending to one.

**Step 5 (range 3).** There are at most as many occupied bins as observations. Their expected number is $\sum_Un_U=O(n^{0.34})=o(n^{7/20})$, again because $n_U$ falls geometrically.

Steps 3 to 5 give the bound in probability.

**In mean.** Steps 4 and 5 are bounds in mean. In step 3 use (8) with $s=2^i\sum_UJ_U$, $i\ge0$, as for Theorem 2(b), and $\mathbb E\sum_UK_UJ_U\le C\sum_UJ_U$. The exceptional events of the good event and of step 2 have probability at most $n^{-2}$, and the count never exceeds $n$. $\square$

### Proof of Corollary 5

$M$ is an integer, so $\pm M$ and $0$ lie on the grid of spacing $1/k$. The loss is a sum over bins, the outer bins are fixed and $\pm M$ are knots. So the core minimizes separately, and this is the problem of Proposition 4 with $G=k\asymp n^{5/12}$, $M_n=M\to\infty$, $M\le n$ for large $n$ (small $n$ do not matter). $n^{4/15}k^{1/5}\asymp n^{4/15+1/12}=n^{7/20}$.
The total count exceeds the core count by at most the number of observations outside the core. Its mean is $n\Pr(|X|>M)\le ne^{-M^2/2}\le n\exp(-2n^{1/6})\to0$. So both counts agree with probability tending to one, and their means differ by $o(1)$. $\square$

*At practical sizes* the order is not visible yet: the referee's exact counts for this grid have $m^-/n^{7/20}$ rising from 3.5 at $n=250$ to 5.1 at $n=10^6$ ([report](../reviews/grid-law-referee.md), section 4), because $k/n^{1/3}$ is still only 6 to 13.

## 9. Quoted, heuristic, open

**Quoted, refereed elsewhere:** the tube lemma with all moments, the oscillation bound and leaf sums ([draft](../note/count-growth.tex)); the chaining of Lemma 1, Corollary 4, uniqueness of the Brownian ground state and $\kappa>0$ ([mean-constant.md](mean-constant.md)); the potential and its bounds in Proposition 9, and Proposition 5 ([limit-theorem.md](limit-theorem.md)); the predictable counting in Lemma 2 ([tolerance.md](tolerance.md)). **Theorem 1 and Theorem 3 use none of these.** They are self-contained.

**Heuristic, not used:** nothing in the theorems. The constants $c,C$ in Theorem 2 are not computed.

**Open.**

* *The limit for $n^{1/3}\ll G$*, that is $\varphi(u)u^{1/5}\to c_*$. **This is the main obstacle.** What is missing: near a typical zero of the limit curve, at scale $w_U$, the fit should converge to a problem of its own, in which $X$ is a Brownian path, the knots are free up to the cost of the lattice, and distant windows decouple. Coalescence for that problem is not known. Lemma 1 already supplies the count of windows, asymptotically $\kappa(\ell w)^{-1/2}$ per unit length.
* Monotonicity of $\psi$, and of $\varphi(u)u^{1/5}$. The numbers below suggest both.
* *Zeros.* A sharp condition for the order. For finitely many zeros with $|xf'|\asymp f$ nearby I expect the order, by cutting into dyadic shells, but have not written the energy bound there. In Theorem 3(a) the restriction $G\le n^{2/5-s}$ comes from the proof.
* $n^{3/4}\ll G\le n^2$, as before.

**Numerical checks** (scripts in the scratch folder only).

*$\psi$ from the lattice problem itself*, exact dynamic program on long Gaussian samples, relative error below 1%, for $u<0.01$ up to 4%. Forced sites were always knots.

| $u$ | 4 | 2 | 1 | 0.5 | 0.25 | 0.125 | 0.0625 | 0.031 | 0.011 |
|---|---|---|---|---|---|---|---|---|---|
| $\psi(u^3)$ | 1.000 | 0.962 | 0.691 | 0.450 | 0.280 | 0.169 | 0.100 | 0.058 | 0.026 |
| $\varphi(u)u^{1/5}$ | 0.330 | 0.553 | 0.691 | 0.784 | 0.848 | 0.893 | 0.919 | 0.935 | 0.953 |

*Prediction $G\int\psi(nf'^2/(G^3f))dx$ against the exact minimizers in sim/gridlaw.* **Nothing is fitted.** The cases shown agree within 0.7%, all 15 cases tried within 1.6%. The sampling error of the simulated means is about 0.3 to 0.8%.

| $n=10^6$, $G=200$ | $\frac12+x$ | $0.9+0.2x$ | $2x$ | $3x^2$ | $1+0.9\cos2\pi x$ | $1+0.9\cos6\pi x$ |
|---|---|---|---|---|---|---|
| predicted | 91.0 | 42.6 | 128.3 | 148.9 | 150.4 | 185.0 |
| simulated | 90.9 | 42.8 | 128.2 | 148.0 | 151.3 | 183.9 |

For $0.9+0.2x$, $n=10^8$: $G=80$: 76.6 and 76.7. $G=320$: 143.3 and 142.8. $G=5120$: 297.6 and 297.5.

*A density like that of Theorem 3(a)*, $|\{f=0\}|=0.63$, $G=2n^{1/3}$, one sample each: $m/G=0.69,\,0.83,\,0.90,\,0.95$ for $n=10^6,10^8,10^{10},10^{12}$. Points with $f>0$ can account for at most $0.37$. At $G=n^{5/12}$ the share of split pairs in the zero set was 0.82, 0.71, 0.70 for $n=10^6,10^8,10^{10}$, which decides nothing.

## 10. What a referee should check first

1. **Lemma 1, martingale part.** The two bounds for the squared integral, $\mu$ and $Qb$, and the resulting $\min(\mu^{1/2}b^{-1/3},b^{1/6})$. The later argument needs an exponent of $\mu$ strictly above $\frac1{10}$. The old exponent $\frac1{13}$ would not do. Is the chaining of mean-constant.md really unchanged by a deterministic factor $\theta_b(t)$?
2. **Lemma 3.** The count of cells of one size through disjoint parents, the case of a node inside one cell, and the independence of the bound from the choice of nodes.
3. **(7) and (8).** Is the pair of conditions defining $\mathcal Q_Y$ exactly what the transition sum needs? Is $\sum k_i$ correctly bounded through $v_{2^{k-1}}$?
4. **Energy in section 6.** The treatment of the bin of $H$ crossing the end of $U$, including the case that one bin covers $U$.
5. **Theorem 1, order of constants.** $m_b^\pm$ depends on $M,R$ only. Is the claim that $d_1,d_2$ are knots complete when a bin next to them reaches outside the block? (Such a bin has at most $M$ cells, and $d_1,d_2$ are at least $M$ from the ends.)
6. **Section 7, step 1.** The transfer of Proposition 5 to a grid with $G/T\to\infty$, and the use of Corollary 4 at a width tending to zero.
7. **Theorem 3(a).** The number of remaining pieces and their noise.
8. **Proposition 4.** The choice of the border $n^{0.34}$, (10), and whether every step of range 2 works down to it.

## 11. Changes after the referee's report

Numbers are those of [the report](../reviews/grid-law-referee.md). I checked each repair before using it.

| Issue | Where | Change |
|---|---|---|
| 1, gap | Section 8, proof of Proposition 4, now written in full. Section 6, energy | The border between ranges 2 and 3 is now $n^{0.34}$. The noise of a one-cell piece is stated in (9) and (10). The leaf sum of range 2 is written out |
| Its section 3 | Section 1, Corollary 5, and its proof at the end of section 8 | New. Proposition 4 now also covers the mean, and assumes that $\pm M_n$ are knots on the grid |
| 2 | Section 4, conclusion | Regular blocks lie in $\mathcal G$ up to a small share |
| 3 | Section 4, long bins | The bias bound without $x_b$ in the bin |
| 4 | Section 7, step 2, second item | Hölder's inequality written out. **I keep the exponent $R^{-1/2}$**, see below |
| 5 | Section 7, step 2, last item | The parts of $U$ before the first and after the last knot are removed |
| 6 | Section 7, step 1, first item | Egorov subset $\mathcal G'$ for the local limit |
| 7 | Section 8, set-up and step 1 | $r_U\le\frac1{2(1+x)}$, so the ratio is at most 2. Step 1 now holds for every $y\ge0$, and a bin containing $[0,1]$ is excluded by its cost |
| 8 | Section 5, Lemma 1, martingale part | The first sum of the chain |
| 9 | Section 8, Theorem 3(a) and (b) | The normalizing constant, and the noise bound in mean |

*On issue 4.* The report is right that the pieces are chosen by the data and that the step needed an argument. But fourth moments do give $R^{-1/2}$: the few selected pieces matter at shallow depths only, and the sum over depths in step 2 shows it. Nothing depends on the exponent.
