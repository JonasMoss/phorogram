# How exact must the optimizer be?

$f(x)=\tfrac12+x$ on $[0,1]$ unless stated. $L_*$ is the infimum of $L=\int(H-f)^2$ and $m^-(\tau)\le m^+(\tau)$ are the extreme occupied counts
over fits with $L\le L_*+\tau$. $a\asymp b$ means bounded ratios, in expectation and with probability tending to one.

**Status.** Refereed by two other agents ([A](../reviews/tolerance-referee-a.md): Theorems 1, 2, 4, [B](../reviews/tolerance-referee-b.md): Theorem 3).
They reread the repairs and found them correct. Only the last round, listed in section 9, has **not been reread**. **What Lean has.** For the least count in Theorem 1 the order for $\tau=o(n^{-2/3})$, for every positive nonuniform density in $H^1[0,1]$ ([`needed_small_order`](../lean/Tolerance/Order.lean), [tolerance-general.md](tolerance-general.md)). The limit in Theorem 2 within $o(n^{-7/3})$ ([`oracle_count_ae`](../lean/AlmostSure/FinalMain.lean)). The orders in Theorem 3 in mean, for the least count on every grid and for both counts up to $n^{3/4}$ ([`grid_count_full`](../lean/GridH1/FullCount.lean), [`grid_count_order`](../lean/GridH1/CountOrder.lean)). This is more than the lower bound with a logarithm here. *Not in Lean:* the order of $m^+(\tau)$, the rows with $\tau\ge n^{-2/3}$, that the tolerance in Theorem 2 is sharp, and Theorem 4(c) to (e). The proofs use the tube lemma, the crossing event and the good blocks of the
[bin-count draft](../note/count-growth.tex), and [mean-constant.md](mean-constant.md) where $\kappa$ appears.
Section 7 separates proved, heuristic and simulated.

## 1. Results

**Theorem 1 (tolerance).**

| $\tau$ | $m^-(\tau)$ | $m^+(\tau)$ |
|---|---|---|
| $\le n^{-7/3}$ | $\asymp n^{2/3}$ | $\asymp n^{2/3}$ |
| $n^{-7/3}$ to $n^{-2/3}$ | $\asymp (n/\tau)^{1/5}=n^{2/3}(\tau n^{7/3})^{-1/5}$ | $\asymp n^{2/3}$ |
| $n^{-2/3}$ to $1$ | $\asymp\tau^{-1/2}$ | $\asymp n\sqrt\tau$ |

The threshold is $n^{-7/3}$, not $n^{-3}$. One split gains about $n^{-3}$, there are about $n^{2/3}$ splits, and the total is what counts.

**Theorem 2 (the constant).** $m/n^{2/3}\to\kappa I(f)$ uniformly over fits with $L\le L_*+\eta_nn^{-7/3}$, for every $\eta_n\to0$.
This is sharp: for each $c>0$ there is $\delta>0$ with $\Pr\{m^-(cn^{-7/3})\le(\kappa I(f)-\delta)n^{2/3}\}\to1$.
The upper half needs only $\tau_n=o(n^{-2/3})$.

**Theorem 3 (uniform grids).** Let $m_G^-\le m_G^+$ be the extreme counts among exact minimizers on the grid with $G$ cells.

* $n^{1/3}\le G\le Cn^{3/4}$: $\ m_G^\pm\asymp n^{4/15}G^{1/5}$.
* $n^{3/4}\le G\le n^2$: $\ c\,n^{5/12}/\log(2+Gn^{-3/4})\le m_G^-\le C\,n^{4/15}G^{1/5}$.

At $G=n^{5/12}$ the order is $n^{7/20}$. Also $m_G^-\le2(nG/4)^{1/3}+1$ for every sample.
If $G=o(n^2)$ then $m_G^-=o(n^{2/3})$ in mean. So **$G$ of order $n^2$ is needed for the order**, not only for $\kappa$.

**Theorem 4 (estimated densities).** Let $H_g$ minimize $\int(H-g)^2$, where $g\in L^2$ may depend on the data. Let $\rho=\|g-f\|_2$, and let $m^-(H_g)\le m^+(H_g)$ be the
extreme counts over all minimizers. They can differ much, because a knot at an interior zero of $X$ is free for every $g$.

* *(a)* $m^+(H_g)\le K(n^{2/3}+n\rho)$ for all $g$ at once, with $K$ bounded in $L^2$.
* *(b)* If $g$ is **absolutely continuous** and $\operatorname{ess\,sup}|g'-f'|\to0$ in probability, then $m^\pm(H_g)/n^{2/3}\to\kappa I(f)$ in probability. No rate for $\rho$ is needed. If the supremum
  stays below a small constant, the order $n^{2/3}$ holds. Jumps of $g$ must be excluded: one jump of fixed size already lowers the limit.
* *(c)* If $\rho=o_P(n^{-1/3})$, then $m^+(H_g)/n^{2/3}\to\kappa I(f)$ in probability, for every such $g$.
* *(d)* If $\rho=o_P(n^{-7/6})$, then $m^-(H_g)/n^{2/3}\to\kappa I(f)$ too, for every such $g$. Both limits then hold uniformly over all fits within $\tau_n=o(n^{-7/3})$ of the infimum of $\int(H-g)^2$.
* *(e)* A rate slower than $1/n$ does not suffice for the smallest count. For any $\rho_n\to0$ with $n\rho_n\to\infty$ there is a deterministic step function $g$ with $\|g-f\|_2\le\rho_n$ and
  $m^-(H_g)=O_P(n^{1/3}+n^{1/6}\rho_n^{-1/2})=o(n^{2/3})$.

So for the largest count a pilot better than $n^{-1/3}$ in $L^2$ is enough. For the smallest count that is not enough. There it suffices that the pilot has nearly the right slope and no jumps, by (b), or a very small $L^2$ error, by (d).
Between $n^{-7/6}$ and $1/n$ the question for $m^-$ is open.

## 2. Why one fifth

$T=n^{1/3}$, $t=TF(x)$, $\varepsilon=1/T$, and $Z,u,X=Z-u$ are as in mean-constant.md. $X=0$ at knots, $X$ decreases between
observations and jumps up by $\varepsilon$ at each, $nL=\int f(u')^2dt\asymp T$, and the budget per unit of $t$ is $s=n\tau/T$.

The knots cluster near the zeros of $X$. At scale $w$ about $w^{-1/2}$ cells per unit contain knots. Keeping two knots per cell costs at most
$w^3$ per cell, so $w^{5/2}$ per unit. With $w=s^{2/5}$ the count is $Tw^{-1/2}=Ts^{-1/5}=(n/\tau)^{1/5}$. The smallest useful scale is
$w=T^{-2}$ (one observation), where $n\tau=T\,T^{-5}$, so $\tau=n^{-7/3}$.

**Lemma 1 (local moves).** *(a)* Replacing the bins between two knots $p<q$ by one bin raises $L$ by at most $(q-p)^3/12$.
*(b)* Inside a bin, knots at zeros $p<q$ of $X$ cost nothing. A further knot $x$ between them with
$z(x)=A(x)-P_n[0,x)=\tfrac12(x-p)(q-x)$ lowers $L$ by exactly $(q-p)(x-p)(q-x)/4$. *(c)* If $X>0$ at $s$ and $X+T^2(\cdot-p)(q-\cdot)/2<0$ at $s'>s$ in $(p,q)$, such an $x$ exists in $(s,s')$.

*Proof.* (a) With $\bar H$ the mean height the change is $-\|H-\bar H\|^2+2\langle H-\bar H,f-\bar f\rangle\le\|f-\bar f\|^2$. (b) Equal heights result at zeros of $X$.
Then use the split gain $\frac{w}{ab}z(ab-z)$. (c) $z=-(T/n)X$, and a function whose only jumps are upward passes downward through zero continuously. $\square$

Moves in disjoint windows $[p,q]$ add up exactly, also inside one bin. This additivity turns a gain per split into a total.

## 3. Two uniform lemmas

Unit interval, jump size $\varepsilon$, $e(u)=\int(u')^2$. $R$ denotes variables with all moments bounded uniformly in $\varepsilon$.

**Lemma 2 (frequencies).** Let $w\le1$ and let $\xi_t\in\{0,1\}$ depend on the increments of $Z$ on $[t,t+w]$ only, with $\Pr(\xi_t=1)=p$ for all $t$. For all $u$ with $e(u)\le1$ at once,
with $\ell_a=(1+\log\frac1a)^4$ and $\varepsilon\le a\le1$,
$$
\int\mathbf 1_{|X|\le a}\xi_t\,dt\le CpQa+Rwa^{-2/3}\ell_a,\qquad
\int\mathbf 1_{|X|\le3a}\xi_t\,dt\ge\frac p2\int\mathbf 1_{|X|\le a}dt-Rwa^{-2/3}\ell_a .
$$
*Proof.* Take the draft's step function $v$, $\|u-v\|_\infty\le a$. The cells meeting the tube number at most $Ra^{-2/3}(1+\log\frac1a)^2$, and the lists of such cells
with values have log-count at most $Ra^{-2/3}\ell_a$. Fix a list and put $I_t=\mathbf 1\{t\in\text{list},|Z_t-v_t|\le2a\}$, which is known at time $t$. On each lattice $t=s+iw$,
$\mathbb E\exp(\theta\sum I\xi-(e^\theta-1)p\sum I)\le1$ for $\theta=\pm1$. By Jensen's inequality the same bound holds for the average over $s\in[0,w)$,
which is $\frac1w\int$. Take a union over lists. $\square$

**Lemma 3 (cells and tube mass).** *(a)* For $\varepsilon\le a\le1$ at most $K/a$ cells of length $a^2$ contain a zero of $X$, for all $e(u)\le1$ and all $a$ at once, with $K$ bounded in every $L^q$.
*(b)* On the draft's crossing event (after lowering its probability) $\int\mathbf 1_{|X|\le a}dt\ge ca$ for all $C\varepsilon\le a\le a_0$ and all $u$ with $\|u\|_\infty+\sqrt{e(u)}\le\eta$.

*Proof.* (a) Let $X(s-)=0$ in cell $i$ and let $t$ run through cell $i-1$. Put $O_t=\sup_{r\le2a^2}|Z_{t+r}-Z_t|$. Then $|X_t|\le O_t+2a$. Sort by $O_t\approx2^ka$. This has probability
at most $Ce^{-c2^k}$, and $t$ lies in the tube of radius $3\cdot2^ka$. (Here $k\ge0$ is the least integer with $O_t\le2^ka$.) By Lemma 2 the total time is at most
$\sum_k(Ce^{-c2^k}2^kQa+Ra^2(2^ka)^{-2/3}\ell_a)\le Ka$. (Radii above one have probability at most $Ce^{-c/a}$.) Each cell accounts for time $a^2$.

(b) In the draft's identity $\phi(X_1)-\phi(X_0)=M(g_j,v_j)+\frac12\int D(X_-)(dN+\varepsilon^{-2}dt)+E_j$, step 4 of the draft gives
$M(g_j,v_j)\le\int\mathbf 1_{Z_->0}dZ+s$ at every level $j\ge j_0$: run its chain with $\mathbf 1_{x>0}$ from $j_0$ to $j-1$ and take $g_j$ in the last step. This is allowed because $g_j=\mathbf 1_{x>0}$ off $[-6a_j,6a_j]$. So the $D$ integral is at least $2s$. Since $D\le C\varepsilon^2/a$ lives on $|x|\le5a$, the mass for
$dt+\varepsilon^2dN$ is at least $ca$. The two parts differ by $\varepsilon M(\mathbf 1_{\rm tube},v_j)\le\varepsilon Ra^{1/6}(1+\log\frac1a)^5$, which is small against $a$ for $a\le a_0$. Passing from $v_j$ to $u$ enlarges the radius $5a$ to $6a$, so rename $a$. $\square$

**Corollary (whole sample).** Let $\mathcal E=\int_0^T(u')^2$ and let $J_w$ be the number of $w$-cells of $[0,T]$ containing knots. Then
$$
J_w\le K\,T\bigl(1+\mathcal E/T\bigr)w^{-1/2}\quad\text{for all }w\in[T^{-2},1]\text{ and all histograms.}\tag{J}
$$
*Proof.* The draft's leaves, bisected until the energy is at most one or the length is $w$. A leaf of length $b$ holds at most $K_b\sqrt{b/w}$ cells, a last leaf one. Hölder's
inequality over candidate leaves gives $2^{-j/2+j/4}$ at depth $j$. $\square$ For fits with $L\le L_*+n^{-2/3}$, $\mathcal E/T$ is bounded in every $L^q$. The $K$ are sums over
independent blocks. Before conditioning on $N(T)=n$ Chebyshev's inequality puts them below a constant with probability tending to one. Conditioning costs a constant factor for each half of $[0,T]$, so this survives.

## 4. Proof of Theorems 1 and 2

**Upper bound for $m^-$.** Take a fit with $L\le L_*+\tau/2$, keep the first and last knot in each $w$-cell and remove the others.
By Lemma 1(a) $n\Delta L\le CJ_ww^3\le CKTw^{5/2}$. Choose $w=c(n\tau/KT)^{2/5}$. At most $2J_w+1\le CK^{6/5}(n/\tau)^{1/5}$ bins remain.
If this $w$ is below $T^{-2}$, then $\tau\le CKn^{-7/3}$, and the draft's bound $m\le Kn^{2/3}$ gives the same up to powers of $K$.

**Lower bound for $m^-$, up to $\tau=c_0n^{-2/3}$.** We may merge adjacent empty bins, so there are at most $2m+1$ bins.

1. *Blocks.* With probability tending to one $cT$ disjoint blocks satisfy the draft's event with guards and also $R\le B$ in Lemmas 2 and 3 for all dyadic $a$. ($R$ has bounded moments and depends on the block only, so for large $B$ the block
   event keeps positive probability.) A bin containing $j$ of their buffers has a midpoint split gaining at
   least $cj$ in $nL$. Splits in different bins add up, so at most $Cn\tau\le Cc_0T$ blocks have a buffer without a knot. In the others replace the fit
   between two buffer knots by the draft's comparator. These replacements are disjoint, so at most $c_0T/d^3$ blocks have local excess above $d^3$. For $c_0$ small, $cT/2$ blocks remain
   on which $u$ is small as Lemma 3(b) requires, **for every admissible fit at once**.
2. *Windows.* Rescale such a block to unit length, $w=a^2$. Let $\xi_t=1$ if $Z-Z_t$ stays within $a$ of the polygon $0,10a,-10a,10a,-10a,10a,-10a,-10a$ with
   nodes $w/7$ apart. By Donsker's theorem $p\ge p_0>0$ for $a\ge C\varepsilon$. Lemmas 2 and 3(b) give time at least $c_2a$ with $|X_t|\le3a$ and $\xi_t=1$ (the error is $a^{4/3}\ell_a$).
   Use only $t\le1-w$, which costs time $a^2$.
   So there are $c/a$ disjoint windows. In each, $X\ge5a$ and $X\le-5a$ alternate three times.
3. *Gain.* A window without a knot has zeros $p,q$ in its first and last downward passage. By Lemma 1(c) there is a point $x$ in the middle one, since the parabola term is $O(a^4)$.
   The gain in $nL$ is at least $cw^3=ca^6$.
4. *Total.* Either half the windows of a block contain knots or the block gains at least $ca^5$. If $n\tau<c_3Ta^5$, half of the blocks are of the first kind and $m\ge cT/a$.

With $a=C(n\tau/T)^{1/5}$ this is $m^-(\tau)\ge c(n/\tau)^{1/5}$, for all $\tau\in[Cn^{-7/3},c_0n^{-2/3}]$ at once. For smaller $\tau$ use monotonicity.

**$\tau\ge c_0n^{-2/3}$.** $N$ bins have bias at least $1/(12N^2)$, and $L_*\le Cn^{-2/3}$. So $m^-\ge c\tau^{-1/2}$.
Conversely take $N=\lceil\tau^{-1/2}\rceil$ equal bins. Their bias is at most $\tau/12$ and their noise has mean at most $2\tau^{-1/2}/n$, which is below $\tau/2$ for $\tau\ge Cn^{-2/3}$. Below that use that $m^-$ is monotone.
*In expectation:* the noise is a sum over bins, so for $\tau\ge Cn^{-2/3}$ it exceeds $\tau/2$ with probability at most $C_q(n\tau^{3/2})^{-q}$ for every $q$. There $m^-(\tau)\le m^-(n^{-2/3})\le Kn^{1/3}$, and Cauchy–Schwarz gives a contribution $O(\tau^{-1/2})$.

**$m^+$, upper bound.** For $\tau\le n^{-2/3}$ this is the draft's bound for families with energy $O(T)$. For larger $\tau$, $\mathcal E\le CKn\tau$. Start the leaves at length $\beta=T/(n\tau)$.
The leaf sum is $T\sqrt\beta\cdot Kn\tau=Kn\sqrt\tau$. One $K$ serves all $\tau$: the sum started at length $\beta$ is controlled by $\sum_{b\le\beta}(b/\beta)^{1/4}A_b$, where $A_b^4$ is the average of the fourth powers of the leaf constants
over the at least $T/b$ candidates of length $b$. The variances of these averages sum geometrically over dyadic $b$, so $\sup_bA_b$ has the moments needed.

**$m^+$, lower bound for $\tau\ge Cn^{-2/3}$.** Take blocks of $t$-length $\beta=C'T/(n\tau)$. In the first half of each put knots at the downward zeros of $Z-Z(\text{start})$, and end with one bin to the next
block. Bins between zeros have $\Delta Z=0$ and an observation in each. The loss is $nL\le CT\beta^2+C\sum\operatorname{osc}^2/\beta=O(T/\beta)\le n\tau/2$. Since
$\mathbb EZ(\beta/2)_+\le\varepsilon\,\mathbb E\#\{\text{up-crossings}\}$, a block has at least $cT\sqrt\beta$ zeros in mean, in total $cT^2\beta^{-1/2}\asymp n\sqrt\tau$. Blocks are independent, and conditioning is handled on halves as in section 3. For $\tau\le Cn^{-2/3}$ use $m^+(\tau)\ge m^-(0+)$. $\square$

**Theorem 2, lower half.** Section 2 of mean-constant.md shows that a bin with two $\beta$-robust crossings has a split gaining $c\beta^3n^{-3}$. Let a bin contain $k$ of them. Put $p_0=l$, $p_k=r$ and let $p_i$ be a zero
of $X$ between crossings $i$ and $i+1$. Insert $p_2,p_4,\dots$ at no cost. Each of the $\lfloor k/2\rfloor\ge(k-1)/2$ pieces $[p_{2i},p_{2i+2}]$ then has a split with
$z=\min(\frac12ab,\beta/2n)$, $a,b\ge c\beta/n$, gaining $c\beta^3n^{-3}$. So all surplus crossings number at most $C\beta^{-3}n^3\tau=C\beta^{-3}\eta_nn^{2/3}$. Hence
$m\ge S-E_1-E_2-C\beta^{-3}\eta_nn^{2/3}$, and the rest of the proof there is unchanged.

**Sharpness.** Take a fit with $m=(\kappa I+o(1))T^2$, only its first bin possibly empty, and $w=M^2T^{-2}$ with $M$ so large that $3J_w\le CT^2/M\le\frac12\kappa IT^2$.
At least $\frac14\kappa IT^2$ disjoint pairs of adjacent occupied bins each lie in one $w$-cell. Merging a pair costs at most $CM^6n^{-3}$. The budget $cn^{-7/3}$ pays for $cM^{-6}n^{2/3}/C$ of them. $\square$

**The upper half.** The [referee](../reviews/almost-sure-referee.md) of an older almost sure proof remarked that $\limsup m/n^{2/3}\le\kappa I$ needs only tolerance $4n^{-2}$. I checked this, and it is right.
$m\le S(u)$ holds for *every* histogram, and only the split argument needs precision. In that note the tolerance enters twice: in A1, against one-bin costs above $4n^{-2}$, and in B3, where $n\tau_n\to0$ is used.
For $\inf f>0$ on a bounded interval neither is needed. The leaf sum replaces A1. In B3, a set of places of relative measure $\mu$ with local improvement $\delta$ would give $c\mu T$ disjoint improvements,
so $\mu\le Cn\tau_n/(\delta T)$. Hence $\limsup n^{-2/3}m^+(\tau_n)\le\kappa I$ almost surely for every deterministic $\tau_n=o(n^{-2/3})$ (conditional on the inputs listed there). So $m^+$ keeps order and constant
up to $o(n^{-2/3})$, while $m^-$ drops from $n^{-7/3}$ on. At $\tau=4n^{-2}$ already $m^-\asymp n^{3/5}$.

## 5. Proof of Theorem 3

$b=(T/G)^{2/5}$ in $t$ units and $J=Tb^{-1/2}=n^{4/15}G^{1/5}$. For $T\le G\le DT$ the claim is $m_G\asymp T$. Here $m\le G$. Conversely $nL_G=O_P(T)$ by equal bins snapped to the grid, and $\sum w_i^3\le12L_G$ with $\sum w_i=1$ forces at least $cT$ bins.
In general, merge adjacent bins of equal height. This keeps a minimizer minimal.
Bins have $q_i$ cells, $k_i$ observations and $y_i$ = length over $b$ (up to constants), so $y=q/q_b$ with $q_b=n^{-1/5}G^{3/5}$.

**Merging.** In a minimizer no merger lowers $L$. By the split formula $0<H_{i+1}-H_i\le(q_i+q_{i+1})/G$, or
$$0<k'q-kq'\le\frac n{G^2}\,qq'(q+q').\tag{2}$$
The left side is an integer, so $q+q'\ge(4G^2/n)^{1/3}$ for adjacent bins. Hence $m_G^-\le2(nG/4)^{1/3}+1$ for every sample. Heights increase, so at most the first bin is empty.

**Lattice points.** Given $(k,q)$ with $g=\gcd(k,q)$, the number of solutions of (2) with $Q\le q'<2Q$ is at most $C\frac n{G^2}Q(q+Q)^2$. Indeed $r=k'q-kq'$ is a multiple of $g$, and each $r$
fixes $q'$ modulo $q/g$. This gives $\frac{Cn(q+Q)qQ}{G^2g}\bigl(1+\frac{Qg}q\bigr)$. A given count on $q'$ cells has probability at most $C(nq'/G)^{-1/2}$. So the expected number of continuations with $y'\approx y$ (dyadic) is at most
$$C\sqrt y\,(y+y_{\rm old})^2\le\omega(y)(1+y_{\rm old})^2,\qquad\omega(y)=C\sqrt y\,(1+y)^2 .$$

**Upper bound: a first moment over chains of bins.** By (J) at most $CKJY^{-1/2}$ bins have $y\ge Y$. (If $cb<T^{-2}$ the claim follows from $m\le KT^2$.) So for bins with $y>c$ the product of all weights is at most $e^{C(c)KJ}$,
because $\sum\log_+y_i\le\sum_k\#\{y_i\ge2^k\}\le CKJ$. A bin with $y\le c$ has total weight at most $C\sqrt c$.
The number of dyadic length classes for $N'$ long bins with $\sum\log_+y_i\le S$ is at most $2^{C(S+N')}$, and the order of short and long bins costs $2^{\rm number\ of\ bins}$. Both are absorbed. The expected number of chains with at least $\Lambda J$ such short bins is at most
$$nG\,e^{C(c)KJ}(C\sqrt c)^{\Lambda J}.$$
Take $c$ small and $\Lambda=C'K$. The bound is $nG\,e^{-J}$, even after the factor $C\sqrt n$ for conditioning on $N(T)=n$. So $m_G^-\le CKJ$.
*In expectation:* do this on each event $2^i\le K<2^{i+1}$ with $\Lambda=C'2^i$. The failures contribute at most $\sum_in\cdot nG\sqrt n\,e^{-2^iJ}=o(1)$. $\square$

*Ties.* If equal heights are kept, $r=0$ adds weight $CQ(nQ/G)^{-1/2}=C\sqrt y\,(G/n^{3/4})^{4/5}$. This is harmless for $G\le Cn^{3/4}$, so the bound holds for $m_G^+$ too. For larger $G$ I only have $m_G^+\le Kn^{2/3}$.

**Lower bound, $DT\le G\le Cn^{3/4}$.** Suppose a minimizer has at most $\eta J$ bins. Let $w=Mb$, $a=\sqrt w$.
Order of constants: $C$ is given, then $M\ge M(C)$, then $\eta$ with $\eta\sqrt M$ and $\eta\log(K/\eta)\sqrt M$ small, then $D\ge D(M)$ so that $w\le a_0^2$.

1. The draft's blocks need only a mesh in $t$ below a small constant, that is $G\ge DT$. (It asks for $Dn^2$ only to place points within $C/n^2$ of a zero.) On them $e(u)\le Cd^3$, so $\operatorname{osc}u\le\sqrt{2wCd^3}\le a$ over length $2w$ for small $d$. With Lemma 3(b) they give total time at least $c_1Ta$ with $|X_t|\le a$. Bins shorter than $8w$, the ends of bins and their middles account for at most $C\eta Jw=C\eta\sqrt M\,Ta$. For $\eta\sqrt M$ small, time $c_1Ta/2$
   remains, at places whose window $[t,t+w]$ lies in the left half of a bin or whose window $[t-w,t]$ lies in the right half.
2. Fix a chain (knots and counts), hence $u$. A window is *good* if a grid point in its half away from $t$ has $-0.4w^2<X<0$. Then the split there is profitable, which is impossible for a minimizer.
   The expected number of such grid points is at least $cw^{5/2}G/T=cM^{5/2}$, and its second moment is at most $C$ times mean plus squared mean. This uses $w^2T\ge C$, that is $G\le C(M)n^{3/4}$, so that the strip contains lattice values of $Z$.
   By Paley–Zygmund a window is good with probability at least $p_0$, given the past.
3. At least half of the remaining time lies in left windows, or at least half in right windows. Treat the two events separately and add. The left windows look only at the first half of each bin. Given the path up to there, the count of the whole bin still has probability at most $C(1+nq_i/G)^{-1/2}$. Right windows are treated by time reversal. So, as in Lemma 2,
$$\Pr\{\text{chain fits, much active time, no good window}\}\le e^{-cM^{-1/2}J}\prod_iC(1+nq_i/G)^{-1/2}.$$
4. Sum over chains with at most $\eta J$ bins. Now $\sum\log_+y_i\le\sum_k\min(\eta J,CK2^{-k/2}J)\le C\eta\log(K/\eta)J$. The sum is at most $\exp\{C\eta\log(K/\eta)J-cM^{-1/2}J+C\log n\}\to0$ for $\eta$ small. $\square$

**Lower bound, $n^{3/4}\le G\le n^2$.** Use the same windows at the fixed scale $w=Mb_0$, $b_0=T^{-1/2}$, with a subset of the grid of mesh about $n^{-3/4}$. They exclude chains with probability $e^{-cM^{-1/2}J_0}$, $J_0=Tb_0^{-1/2}=n^{5/12}$.
The weights $C\sqrt y(y+y_{\rm old})^2$ hold for every $G$, with $b_0/b=(Gn^{-3/4})^{2/5}$. For $N$ bins of lengths $h_i$, (J) gives
$$\sum_i\log_+\frac{h_i}b\le N\log\frac{b_0}b+\sum_i\log_+\frac{h_i}{b_0}\le\tfrac25N\log\frac G{n^{3/4}}+CN\log\frac{CKJ_0}N .$$
For $N\le\eta J_0/\log(2+Gn^{-3/4})$ this is at most $C\eta\log(K/\eta)J_0$, and step 4 applies. $\square$ (Referee B's improvement of my $\log n$. I agree with it.)

**What fails above $n^{3/4}$.** Then $Tb^2\ll1$. On a bin of height $\frac Gn\cdot\frac{k}{q}$ with small reduced denominator $q^*$, the values of $z$ at grid points are multiples of $1/(nq^*)$, and none may lie in the profitable range.
Step 2 is false there. Such heights are rare in the count of chains, so I expect $m_G\asymp n^{4/15}G^{1/5}$ up to $n^2$, but this is **not proved**.

**The constant.** $G/n^2\to\infty$ suffices for $\kappa$ (mean-constant.md). For $G=Dn^2$, (2) forbids adjacent bins of joint length below $cD^{-1/3}/n$. I expect a limit strictly below $\kappa I$, but have no proof.

## 6. Proof of Theorem 4

**(a)** $L_f(H_g)\le2L_g(H_g)+2\rho^2\le C(L_f(H_f)+\rho^2)$. Apply the bound for $m^+(\tau)$, which holds for all $\tau\le1$ with one $K$, so $\tau=C(L_*+\rho^2)$ may be random. For $\rho\ge c$ use $m\le n$.

**(b)** Let $e=g-f$, absolutely continuous, and $\epsilon=\operatorname{ess\,sup}|e'|$. All fits have mass one, so by parts
$$L_f(H_g)-L_f(H_f)\le2\int(H_g-H_f)e=-2\int(A_g-A_f)e',\qquad A_f-A_g=\tfrac Tn(X_g-X_f).$$
Hence $n(L_f(H_g)-L_f(H_f))\le4\epsilon\int(|X_g|+|X_f|)dt$. On a bin of $t$-length $h$ with energy $E$, $|X|\le\operatorname{osc}Z+\sqrt{hE}$. The bias gives $\sum h^3\le CnL_f$, so by Cauchy–Schwarz
$\int|X|dt\le C(nL_f(H)+V)$, where $V$ is a sum over unit blocks of $1+\operatorname{osc}^2Z$, $\mathbb EV\le CT$. So the excess of $H_g$ in $L_f$ is $O_P(\epsilon n^{-2/3})$.
Therefore $S(H_g)/n^{2/3}\to\kappa I(f)$ in probability if $\epsilon\to0$, and $m\le S$. (The mean note's (2) assumes the excess small in mean. Replace $H_g$ by $H_f$ where the excess is above
$\delta_nn^{-2/3}$, with $\delta_n\to0$ slowly.) For the lower bound split with respect to $g$: the change of $L_g$ is $-(2z\Delta_g-z^2w/ab)$ with
$\Delta_g\ge(1-\epsilon)w/2$, so $z\le ab/2$ gains at least $zw/4$ for $\epsilon\le\frac14$. The proof of Theorem 2 applies. For small fixed $\epsilon$, step 1 of section 4 still gives good blocks, and the draft's crossing lemma gives the order. $\square$

*Why jumps must be excluded.* Let $g=f-J\mathbf 1_{x>1/2}+\frac J2$ with $0<J<\frac12$ fixed, so $g'=f'$ almost everywhere. With $D=A-F$,
$$\int(H-g)^2=\int(H-f)^2-2J\,D(\tfrac12)+\text{const}.$$
Let $[l,r)$ be the bin containing $\frac12$ and $w=r-l$. Then $D(\frac12)=\frac12(\frac12-l)(r-\frac12)+O(\sup|P_n-F|)$, so the loss is at least $\varphi(l,r)=\frac{w^3}{12}-J(\frac12-l)(r-\frac12)$ up to a constant and $O_P(n^{-1/2})$.
The unique minimum of $\varphi$ is $-J^3/3$ at $l,r=\frac12\mp J$, and that bin with fine equal bins elsewhere comes within $O_P(n^{-1/2})$ of it. By compactness $l\to\frac12-J$ and $r\to\frac12+J$ in probability, for every minimizer.
**So one bin covers almost all of $|x-\frac12|<J$**, and
$$m^\pm(H_g)/n^{2/3}\to\kappa\int_{|x-1/2|>J}f^{1/3}dx<\kappa I(f).$$
*Proof of the limit.* Write $\mathrm{pl}$ for a power of $\log n$, $S_I$ for the jumps of $S$ with $t\in TI$, and $v=F(x)$.

1. *Decoupling.* $L_g-L_f=-2J\,D(\frac12)+$ const depends only on the bin $[l,r)$. So on $[0,l]$ and on $[r,1]$ the fit $H_g$ minimizes the loss for $f$ among fits with these end knots.
2. *Forcing $l$ and $r$ into $H_f$.* The bins of $H_f$ have $t$-length $O_P((\log n)^{1/3})$, since a midpoint split pays once $h^2\ge C\sqrt{h\log n}$. A plain split at $l$ could leave a sliver with one observation, which is expensive.
   So take knots $p'<l<s'$ of $H_f$ at $t$-distance between $1$ and $\mathrm{pl}$ from $l$, and only the bins $[p',l)$ and $[l,s')$ between them. They cost at most $C(h^3+(\Delta Z)^2/h)$ in $nL$ with $1\le h\le\mathrm{pl}$, which is $O_P(\mathrm{pl})$ uniformly in the position of $l$. Do the same at $r$.
3. *Completed fit.* Let $H'=H_g$ off $[l,r)$ and the fit of step 2 on $[l,r)$. By step 1, $n(L_f(H')-L_*)=O_P(\mathrm{pl})=o_P(T)$.
4. *Localized (2).* For a fixed interval $I\subset(0,1)$ in the coordinate $v$ and fits with excess $o_P(n^{-2/3})$, $S_I/T^2\to\kappa\int_{F^{-1}(I)}(f|f'|)^{1/3}dx$ in probability. Indeed the proof of Theorem 2 of the mean note sums **absolute** errors over leaves. Restrict it to roots inside $TI$. The two boundary roots
   lie in intervals of total length $\delta T$ for every $\delta>0$, so by its last claim they hold $o(T^2)$ jumps. Hence $\limsup\mathbb E|S_I/T^2-\frac1T\int_{TI}\rho_a(X)dt|\le Ca^{1/14}$. The integral is the mean of $\mathbf 1_I(U)\rho_a(X(UT))$ over the random place $U$. Proposition 6 there gives convergence jointly with $U$, also at two places,
   and $\mathbf 1_I$ is almost surely continuous at $U$. So the proof of Corollary 7 gives the limit $\int_I\gamma^{1/3}\omega(a\gamma^{1/3})dv$ in $L^2$. Let $a\to0$. (Excess small only in probability: replace the fit by $H_f$ on an event of vanishing probability, as in (b).)
5. *Counting.* Fix $\delta>0$. With probability tending to one $l,r$ are within $\delta$ of $\frac12\mp J$. $[l,r)$ is one bin. Other bins starting within $2\delta$ of its ends number at most $C\delta^{1/4}T^2$, by $m\le S$ and the last claim of Theorem 2 of the mean note.
   On $|x-\frac12|>J+\delta$ the curves of $H'$ and $H_g$ agree, so step 4 gives $S$ there and $m\le S$ the upper bound. For the lower bound, splitting a bin other than $[l,r)$ leaves $D(\frac12)$ unchanged. So it changes $L_g$ and $L_f$ equally, and no such bin of height at most $C_0$ holds two $\beta$-robust crossings for large $n$.
   Hence the count is at least $S-E_1-E_2$ there. Let $n\to\infty$, then $\beta\to0$, then $\delta\to0$. $\square$

*Another route.* The proof of Proposition 7 in [general-densities.md](general-densities.md) changes $H$ only between two knots in a neighbourhood of its interval, or splits a bin meeting it. By step 1 this applies to $H_g$ directly, on compact intervals off $|x-\frac12|\le J$, without steps 2 and 3. Its *statement* does not cover $H_g$, which is not near-optimal for $f$.

**(c)** For any minimizer, $\|H_g-f\|\le\|H_g-g\|+\rho\le\|H_f-g\|+\rho\le\sqrt{L_*}+2\rho$. Hence
$$L_f(H_g)-L_*\le4\rho\sqrt{L_*}+4\rho^2=o_P(n^{-2/3}),\qquad S(H_g)/n^{2/3}\to\kappa I(f),$$
and $m\le S$ gives the upper half. Between two robust crossings in one bin $X$ has a zero. A knot there leaves $H_g$ unchanged, so the result is again a minimizer. Insert such knots until each bin has at most one robust crossing.
All these bins are occupied, so $m^+(H_g)\ge S(H_g)-E_1$. Let $n\to\infty$, then $\beta\to0$. $\square$

**(d)** By (c) only the lower half for $m^-$ is left. Take any minimizer and insert the free zeros $p_2,p_4,\dots$ of the proof of Theorem 2, in bins of height at most $C_0$. (Higher bins are counted in $E_2$.) Each piece $P=[p,q)$ of length $w$ contains a point $x$ with $z=\min(\frac12ab,\beta/2n)$, $a=x-p$, $b=q-x$,
$a,b\ge c\beta/n$. Splitting there changes $L_g$ by $-(2z\Delta_g-z^2w/ab)$, with $\Delta$ the mean over $[x,q)$ minus the mean over $[p,x)$. Optimality gives $\Delta_g\le zw/(2ab)\le w/4$, while $\Delta_f=w/2$. So $\Delta_e\le-w/4$, and by Cauchy–Schwarz
$$\frac w4\le\Bigl|\int_Pe\Bigl(\frac{\mathbf 1_{[x,q)}}b-\frac{\mathbf 1_{[p,x)}}a\Bigr)\Bigr|\le\|e\|_{L^2(P)}\Bigl(\frac w{ab}\Bigr)^{1/2},\qquad\|e\|_{L^2(P)}^2\ge\frac{wab}{16}\ge c\beta^3n^{-3}.$$
The pieces are disjoint, so there are at most $C\beta^{-3}n^3\rho^2=o_P(n^{2/3})$. Hence $m\ge S-E_1-E_2-o_P(n^{2/3})$ for every minimizer. This is a pathwise bound, so $g$ may depend on the data. $\square$
*Tolerance.* Let $H$ be within $\tau=o(n^{-7/3})$ of the infimum of $L_g$. Then $\|H-f\|\le\sqrt{L_*}+2\rho+\sqrt\tau$, so its excess in $L_f$ is still $o_P(n^{-2/3})$ and $S(H)/n^{2/3}\to\kappa I(f)$. A piece with $\Delta_g>\frac38w$ gains at least $zw/4$, and there are at most $C\beta^{-3}n^3\tau$ of these. The others have $|\Delta_e|\ge w/8$, hence $\|e\|^2_{L^2(P)}\ge wab/64$, and are counted as before. $\square$

*Heuristic for the gap.* The relevant pieces cover a share of about $n^{-1/3}$ of $[0,1]$. A pilot depending on the data can put all its error there, which suggests $n^{-7/6}$. A deterministic one cannot, which suggests $1/n$.

**(e)** Let $g$ have $k=\lceil1/\rho_n\rceil$ equal steps, each the mean of $f$. Then $\|g-f\|_2=1/(\sqrt{12}k)$. Two adjacent bins inside one step can be merged without loss (Lemma 1(a) with
$g$ constant). The merged fit is a minimizer with at most two interior knots per step. For $n^{1/3}\le k\le n$, (a) bounds the energy by $O_P(T)$, and by (J) at most $CK\sqrt{Tk}=CKn^{1/6}k^{1/2}$ steps contain knots. For $k<n^{1/3}$ there are at most $2k+1$ bins. $\square$
By (c) the largest count for the same $g$ is still $\sim\kappa I(f)n^{2/3}$ if $\rho_n=o(n^{-1/3})$. The equal heights that are merged here are the free zeros there.

*Reading.* A kernel pilot with a Lipschitz kernel and bandwidth $h$ meets (b) once its derivative is uniformly consistent, roughly $nh^3/\log n\to\infty$ with a boundary correction. A kernel with jumps, or a cut-off at an interior point, does not.
A histogram pilot does not either, and its $L^2$ error of order $n^{-1/3}$ is not small enough for (c). **Open:** whether $\|g'-f'\|_{L^2}\to0$ suffices for absolutely continuous $g$.

## 7. Status

| Claim | Status |
|---|---|
| Theorem 1, all six entries | Proved here from the draft's lemmas, refereed |
| Theorem 2 | Proved, refereed, conditional on mean-constant.md for $\kappa$ |
| Theorem 3 | Proved here, refereed. The smaller logarithm is the referee's, and I checked it |
| $m_G\asymp n^{4/15}G^{1/5}$ for $n^{3/4}\ll G\le n^2$ | Heuristic, supported by simulation |
| Theorem 4(a), (b), (e) | Proved, refereed. (b) conditional on mean-constant.md |
| Theorem 4(c), (d) | Found by referee A, rederived here. Conditional on mean-constant.md |
| Limit for a pilot with a jump | Proved, conditional on mean-constant.md. The wide bin is refereed. The localization is by referee A, checked and written out here |
| $m^-(\tau)\sim c\,\mathcal J(f)^{6/5}(n/\tau)^{1/5}$ with $\mathcal J=\int f^{-1/6}\lvert f'\rvert^{2/3}dx$ and universal $c$, for $n^{-7/3}\ll\tau\ll n^{-2/3}$ | Heuristic (local scaling), not tested for other densities |
| Extension of Theorem 2 to the classes of [theorems.md](theorems.md) | Expected: the zero insertions are local. Not written |

The forced-knot lemma of variance-clt.md is **not used**. Its margin is reported to vanish for fits within a positive tolerance.

**A caution on grids.** One might bound $m_G$ below by $m^-(L_G-L_*)$, with $L_G$ the grid minimum. That is not sharp. The simulated loss $n^{2/3}(L_G-L_{2G})$ falls like $(G/n^{1/3})^{-0.6}$, not like $(G/n^{1/3})^{-1}$, over most of the range.
I have no proved rate for this loss.

## 8. Simulations

**Grids, with ties.** Minimizers tie often. Exact smallest and largest counts over all ties, by referee B: $m_G^-$ / $m_G^+$ divided by $n^{4/15}G^{1/5}$, standard errors at most $0.02$.

| $n$ (samples) | $G/n^{3/4}\approx0.25$ | 0.5 | 1 | 2 | 4 | 8 | 16 | 32 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| 256 (300) | .80 / .88 | .86 / .96 | .91 / 1.04 | .93 / 1.10 | .94 / 1.11 | .96 / 1.10 | .97 / 1.10 | .97 / 1.10 |
| 1024 (200) | .86 / .89 | .87 / .92 | .91 / .98 | .93 / 1.02 | .92 / 1.06 | .93 / 1.09 | .93 / 1.09 | .94 / 1.07 |
| 4096 (100) | .88 / .94 | .91 / .96 | .92 / .99 | .93 / 1.01 | .93 / 1.04 | .92 / 1.04 | .92 / 1.03 | |
| 32768 (40) | .93 / .96 | .93 / .96 | .95 / 1.00 | .94 / .99 | .94 / 1.01 | | | |

A separate program of mine gave $16.8$ and $19.4$ at $n=256$, $G=1024$ (300 samples), against $16.95$ and $19.35$ there. Both ratios stay flat above $n^{3/4}$. These sizes cannot rule out a logarithm.

**Grids, one arbitrary minimizer.** $m/(n^{4/15}G^{1/5})$ from [sim/compact-resolution-summary.csv](../sim/compact-resolution-summary.csv). These counts belong to **one minimizer**, so they are not exactly $m_G^-$ or $m_G^+$.
The program prefers fewer bins when two floating-point costs are exactly equal. Referee B recomputed seven of its cases ($n=512$, $4096$, $32768$) with explicit ties: the counts exceed $m_G^-$ by at most $4\%$. They are kept for the larger $n$.

| $G/n^{1/3}$ | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| $n=4096$ | 0.788 | 0.855 | 0.901 | 0.934 | 0.945 | 0.948 | 0.960 | 0.978 | 0.979 |
| $n=32768$ | 0.796 | 0.861 | 0.907 | 0.933 | 0.951 | 0.954 | 0.961 | 0.959 | 0.958 |
| $n=262144$ | 0.799 | 0.863 | 0.908 | 0.941 | 0.964 | 0.970 | 0.969 | 0.967 | 0.963 |

**Tolerance.** Minimizing $L+\lambda m$ exactly over knots at both sides of each observation and 20 equally spaced points in each gap, $n=2000$, four samples. For $\lambda>0$ this gives the smallest count at the resulting loss:

| excess $\times n^{7/3}$ | 3.9 | 18 | 103 | 416 | 1289 | 4768 | 16380 |
|---|--:|--:|--:|--:|--:|--:|--:|
| $m$ | 45.5 | 39.8 | 32.5 | 25.3 | 20.0 | 14.8 | 10.5 |
| $m/(n/\tau)^{1/5}$ | 0.377 | 0.445 | 0.517 | 0.531 | 0.528 | 0.506 | 0.461 |

The ratio is within 5% of $0.52$ over a factor 46 in $\tau$. The end of the range is $\tau=n^{-2/3}$, or $3.2\cdot10^5$ in these units. The first columns are not reliable: the finite knot set
misses part of the optimum, so the true excess is larger than shown. With 60 points per gap and $n=500$ (five samples) the ratio is $0.43$ to $0.47$ for excess between $9$ and $1100$.

**Pilots, with ties.** Exact smallest and largest counts on the grid of $2^{13}$ cells, $n=4096$, 80 paired samples, standard errors $0.4$ to $1.1$. $e=A\cos(2\pi x)/(2\pi)$ for the smooth pilots, so $\lvert e'\rvert\le A$. The steps are cell means of $f$.

| $g$ | $f$ | $A=0.05$ | $A=0.3$ | $A=0.9$ | 32 steps | 128 steps | 512 steps | 2048 steps |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| $m_G^-$ | 51.8 | 51.4 | 44.7 | 28.3 | 36.8 | 50.7 | 51.8 | 51.8 |
| $m_G^+$ | 58.5 | 57.7 | 49.7 | 32.2 | 42.4 | 57.1 | 58.5 | 58.5 |

A slope error of $0.3$ lowers both counts, so the constant depends on $g'$. Theorem 4(b) claims $\kappa$ only for slope error tending to zero. On a grid most zeros of $X$ are not available as knots, so this table does not show the effect in Theorem 4(c).
Without a grid, referee A found ($n=500$, six samples, $k$ steps, $46.0$ for $f$ itself, $m^+$ is a lower bound):

| $k$ | 8 | 32 | 128 | 512 |
|---|--:|--:|--:|--:|
| $m^-(H_g)$ | 13.0 | 27.8 | 42.0 | 45.8 |
| $m^+(H_g)$ | 52.2 | 46.3 | 45.7 | 45.8 |

*Jump of size $J$*, same source: $46,43,30,28,21$ for $J=0,0.1,0.2,0.3,0.4$. On a grid of 2048 cells with $n=512$, 60 samples, I get $m_G^-=22.9$ and $m_G^+=25.6$ for $J=0$, and $17.6$ and $20.0$ for $J=0.2$.

**Identities.** Lemma 1(b) holds to $10^{-15}$ and Lemma 1(a) without violation on 20000 random bins. The gain formula for general $g$ and the Cauchy–Schwarz step in Theorem 4(d) were checked on 5000 random step functions.

## 9. What to reread

**Not reread by anyone else** (last round): in section 6 the proof of the limit for a pilot with a jump, steps 1 to 5 and the remark on another route, and the wording of the tolerance version of 4(d), which is now part of Theorem 4.

**Steps to check first.**

1. Section 5, upper bound: the lattice count under (2), and that the long bins contribute only $e^{CKJ}$, with no logarithm. The deterministic input is (J) at all scales at once.
2. Section 5, lower bound, step 3: independence of left windows and the count of the whole bin, given a **fixed** chain.
3. Lemma 2: the integrand is known at time $t$ while $\xi_t$ looks ahead, and the entropy $a^{-2/3}$ stays below $a/w=a^{-1}$.
4. Section 4, step 1: for tolerance up to $c_0n^{-2/3}$ the good blocks depend on the fit. The bound on bad blocks is by addition of disjoint gains, uniformly over fits.
