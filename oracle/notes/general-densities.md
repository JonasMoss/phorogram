# Occupied bins for general densities

It extends the order $n^{2/3}$ from
$f(x)=1/2+x$ ([draft](../note/count-growth.tex)) to general densities.

**Status.** Written proofs. Lean has the sharp count and the Borel law for every density in $H^1[0,1]$ ([`oracle_count_ae`, `oracle_contents_ae`](../lean/AlmostSure/FinalMain.lean)), for $H^1$ densities on a line or half-line with monotone tails and a moment ([`line_count_law`](../lean/LineCount/Main.lean)), and for tame densities ([one-formula.md](one-formula.md)). The theorems here under (M), (S) or no condition at all, and Proposition 4, are not in Lean. Sections 1 to 9 were refereed by other agents: [A](../reviews/general-referee-a.md) (sections 1 to 4, 7),
[B](../reviews/general-referee-b.md) (sections 1, 2, 5, 6, 8) and [C](../reviews/general-referee-c.md) (section 9). They found no fatal error, and no gap is left.
A and B have reread the repairs to sections 1 to 8. The last round of wording changes, in sections 1, 4, 7 and 9, has not been reread.

| Uses | From |
|---|---|
| Tube and crossing lemmas | [draft](../note/count-growth.tex), as black boxes |
| Theorem 5 | Sections 3 to 7 of [borel-law.md](borel-law.md), localized |
| Theorem 6 | Sections 2 to 6 of [mean-constant.md](mean-constant.md), localized. Reread after its repairs and found correct by both of its referees. |

Related: [heavy-tail-counts.md](heavy-tail-counts.md) treats regular heavy tails, with the same orders as Theorem 2.
[compact-h1-counts.md](compact-h1-counts.md) treats all $H^1$ densities on a compact interval.

## 1. Results

**Setting.** $X_1,\dots,X_n$ are iid with density $f$ on $\mathbb R$, $P_n$ is the empirical measure and
$H$ has height $P_n(I)/|I|$ on each bin $I$ of a finite partition into intervals $[l,r)$.
Every observation lies in a bounded bin. Unbounded bins are empty. $f$ is taken right-continuous where it has bounded variation.
$L(H)=\int(H-f)^2$, or $\int H^2-2\int Hf$ if $f\notin L^2$. $m(H)$ counts occupied bins, $L_*=\inf L$ and
$$
m^-=\lim_{\tau\downarrow0}\min\{m(H):L(H)<L_*+\tau\},\qquad
m^+=\lim_{\tau\downarrow0}\max\{m(H):L(H)<L_*+\tau\}.
$$
All intervals $S$, $S_k$, $R$ below are taken of the form $[l,r)$ (or unbounded). This loses nothing, since endpoints carry no observations almost surely.

*$L_*$ is finite,* also if $f\notin L^2$. A bin with $c\ge1$ observations, length $h$ and probability $p$ contributes $\frac c{nh}(\frac cn-2p)$ to $\int H^2-2\int Hf$.
This is negative only if $p>1/(2n)$, which forces $h\ge h_0(f,n)>0$. So $L\ge-2/h_0$. All comparisons below take place on bounded intervals.

$f'$ is the almost everywhere derivative and $I_J(f)=\int_J(f|f'|)^{1/3}$, $I=I_{\mathbb R}$.
For an interval $S$ let $V_S$ be the variation of $f$ on its interior and
$$
\varphi_S=\sup_Sf,\qquad \psi_S=\max(\varphi_S,V_S),\qquad w_S=|S|\,\psi_S .
$$
$w_S$ is scale-free and monotone in $S$. $c_*,C_*$ are absolute positive constants. Two local regularity conditions are used:

* **(M)** almost every $x$ with $f(x)|f'(x)|>0$ has a neighbourhood on which $f$ is strictly monotone,
* **(S)** almost every such $x$ has a neighbourhood on which $f$ is $C^1$.

Under (M) the good points form an open set. $f$ is strictly monotone on every interval in it, since strict monotonicity near each point has a constant direction on overlaps.
(S) implies (M). (M) holds if $f$ has finitely many pieces that are strictly monotone or constant. (S) holds if $f$ is $C^1$ off a closed null set.

**Theorem 1 (lower bound, no global assumption).** Let $J$ be a compact interval.

* (a) If $f\in C^1(J)$ with $f>0$ and $f'\ne0$ on $J$, then for some $c_J,D_J>0$, with probability
  tending to one, every $H$ with $L(H)\le L_*+c_Jn^{-3}$ has at least $c_*I_J(f)\,n^{2/3}$ occupied bins that contain a point of $J$.
  The same holds if knots are restricted to a set that meets every subinterval of $J$ of length
  $1/(D_Jn^2)$, with $L_*$ the infimum over that class.
* (b) If $f$ is only strictly monotone on $J$, then with probability tending to one there is $\tau_0>0$, **depending on the sample**, such that every $H$ with $L(H)<L_*+\tau_0$
  has at least $c_*I_J(f)\,n^{2/3}$ occupied bins that contain a point of $J$. In particular $m^\pm\ge c_*I_J(f)\,n^{2/3}$.

Hence, under (M),
$\Pr\{m^-\ge c_*n^{2/3}\min(I(f),M)\}\to1$ for each $M<\infty$ (halving $c_*$). In particular
$I(f)=\infty$ implies $m^-/n^{2/3}\to\infty$ in probability.

**Theorem 2 (upper bound).** For every density $f$, every $n\ge1$ and every countable
partition of $\mathbb R$ (up to a null set for $f$) into bounded intervals $S_k$,
$$
\mathbb E\,m^+\le C_*\sum_k\min\bigl(nw_{S_k},(nw_{S_k})^{2/3}\bigr)\le C_*\,n^{2/3}\sum_kw_{S_k}^{2/3}.
$$
On a bounded interval one piece suffices: **every density of bounded variation on a bounded interval has
$\mathbb E\,m^+\le C(f)n^{2/3}$.** Neither $H^1$ nor $\inf f>0$ is needed. In that case also
$\mathbb E\sup_{G\ge1}m^+_{n,G}\le C_*w_S^{2/3}n^{2/3}$ over uniform grids of $S$.

**Theorem 3 (the integral).** If $\sum_kw_{S_k}^{2/3}<\infty$ for some such partition, then
$I(f)<\infty$ and
$$
\limsup_n n^{-2/3}\,\mathbb E\,m^+\le C_*I(f).
$$
If also (M) holds, then with Theorem 1
$$
c_*I(f)\le\liminf n^{-2/3}\,\mathbb E\,m^-\le\limsup n^{-2/3}\,\mathbb E\,m^+\le C_*I(f).
$$
So for such $f$ the order is $n^{2/3}$ exactly when $f'\neq0$ on a set of positive measure. The upper bound alone gives
$m^+=o_P(n^{2/3})$ whenever $\sum_kw_{S_k}^{2/3}<\infty$ and $f'=0$ almost everywhere, for example for a multiple of one plus a Cantor function.
The first condition cannot be dropped (step version of Proposition 4).

Under (S) both constants can be replaced by one universal $\kappa$, and there is convergence in $L^1$: [Theorem 6](#9-the-constant).

**Corollary.** Suppose $f$ is of bounded variation on compact sets avoiding finitely many points
$z_i\in[-\infty,\infty]$, is monotone near each $z_i$ on either side, and for some $\delta>0$
$$
\Pr(|X-z_i|\le r)=O(r^\delta)\ \ (z_i\text{ finite}),\qquad \Pr(|X|>R)=O(R^{-\delta}).
$$
Then $\sum w^{2/3}<\infty$. This covers the normal, logistic, exponential, Cauchy, Student, Pareto, lognormal, and
every Beta and Gamma density, bounded or not. For all of these named densities except the uniform, $\mathbb E\,m^\pm\asymp n^{2/3}$.

*Proof.* Use dyadic shells $S_k$ around $z_i$ or towards infinity. If $f$ is monotone on neighbouring shells, $\varphi_{S_k}$ is at
most the average of $f$ over the neighbour on the side of larger values, so $w_{S_k}\le2\Pr(\text{that neighbour})$,
which decays geometrically. $\square$

For a monotone tail the same proof only needs $\sum_k\Pr(2^k<|X|\le2^{k+1})^{2/3}<\infty$.

**Proposition 4 (finite $I(f)$ is not enough).** For every $1<a<3/2$ there is a density on $[0,\infty)$ that is
bounded, $C^\infty$, in $H^1$, with $f'<0$ everywhere and $I(f)<\infty$, such that with probability
tending to one $m^-\ge c\,(n/\log n)^{1/a}\gg n^{2/3}$.

This refutes the **earlier version** of conjecture 1 in [count-law.md](count-law.md), which asked only for $I(f)<\infty$. The present version assumes $f$ smooth on a compact interval
with $\inf f>0$ and is not affected. The bounded-support example in section 7 shows that smoothness must include the endpoints. The picture is

| Condition | Role |
|---|---|
| $I(f)<\infty$ | necessary for $m^-=O_P(n^{2/3})$ under (M) |
| $\sum_kw_{S_k}^{2/3}<\infty$ | sufficient, and gives the constant up to absolute factors |
| Bounded variation, bounded support | sufficient |

For monotone tails with $\Pr(2^k<X\le2^{k+1})\asymp k^{-a}$ the threshold $a=3/2$ is the same for smooth tails
$1/(x\log^ax)$, where $I(f)=\infty$ for $a\le3/2$, and for step-like ones, where $I(f)$ is finite for all $a$.

## 2. Two exact identities

**Split identity.** For a bin $[l,r)$ and $l<x<r$ put $a=x-l$, $b=r-x$, $w=a+b$. For a function $G$ write
$\operatorname{ch}G$ for its chord over $[l,r]$ at $x$. With $\Delta=P_n-F$ (left limits), let
$$
D=\operatorname{ch}F-F(x),\qquad \zeta=\Delta(x)-\operatorname{ch}\Delta,\qquad z=\operatorname{ch}P_n-P_n(x)=D-\zeta .
$$
Splitting at $x$ decreases $L$ by exactly
$$
\frac w{ab}\,z(2D-z)=\frac w{ab}\,(D^2-\zeta^2). \tag{1}
$$
*Proof.* The heights change by $-z/a$ and $z/b$. If $\mu_a,\mu_b$ are the averages of $f$ on the two parts, the decrease is
$2z(\mu_b-\mu_a)-z^2w/(ab)$, and $D=ab(\mu_b-\mu_a)/w$. $\square$

This holds for every $f$. If $c\le f'\le C$ on the bin then $c\,ab/2\le D\le C\,ab/2$, which replaces the equality
$D=ab/2$ of the linear case. If $f$ is strictly monotone on the bin then $D\ne0$.

**Cutting.** If $K$ is a union of new bins inside a bin $B$, then on each remaining part $B'$ of $B$, used as one bin,
$$
L_{B'}(\text{new})-L_{B'}(\text{old})\le \Delta(B')^2/|B'| , \tag{2}
$$
because the old height is a constant on $B'$ and the best constant is the average of $f$.
If $B$ is unbounded it is empty, an unbounded $B'$ keeps height zero and its loss does not change.

**Locality.** If $a<b$ are knots of $H$, replacing the knots in $(a,b)$ changes nothing outside $[a,b]$. So
$L_{[a,b]}(H)\le L_{[a,b]}(\pi)+\tau$ for every partition $\pi$ of $[a,b]$ if $L(H)\le L_*+\tau$.

## 3. Proof of Theorem 1(a)

By reflection let $f'>0$. (Reflection changes the side on which bins are closed. This is harmless: the crossing observations of step 5 have a margin on both sides, so they are not knots, and the new
knot is not an observation. Equivalently, for $f'<0$ split just left of the first zero.) By continuity divide $J$ into finitely many intervals on which $f\in[f_0,2f_0]$ and
$f'\in[g_0,2g_0]$, and treat each one separately. Call it $J$ again, let $J'$ be its middle half and $\delta=|J|/4$.

**Units.** Put
$$
\ell=\Bigl(\frac{f_0}{ng_0^2}\Bigr)^{1/3},\qquad N_0=nf_0\ell,\qquad t=\frac{nF(x)}{N_0},\qquad
Z=\frac{nP_n-nF}{\sqrt{N_0}},\qquad u=\frac{nA-nF}{\sqrt{N_0}},
$$
where $A$ is the CDF of $H$. Measure length in $\ell$ and $nL$ in $f_0$. Then $n g_0^2\ell^3=f_0$ gives, for a bin in $J$
of length $h$ (in units of $\ell$),
$$
\frac{n}{f_0}L_{\rm bin}\le \frac{h^3}3+\frac{(\Delta Z)^2}h,\qquad
\frac{ab}2\le\frac{nD}{\sqrt{N_0}}\le ab,\qquad h\le\Delta t\le2h,\qquad
\int(du/dt)^2dt=n\!\int\!\frac{(H-f)^2}f\le\frac n{f_0}L . \tag{3}
$$
All constants are absolute. After Poissonization $Z$ is a compensated Poisson process with jumps $N_0^{-1/2}\to0$.
All events below depend on increments over $J$. Step 1 is proved directly for the sample. The required frequency of good blocks fails with probability $o(n^{-1/2})$. So conditioning on the sample size, which costs $O(\sqrt n)$, is harmless.

**Step 1. Bins meeting $J'$ stay inside $J$.** Let $J=[j_0,j_1]$. Suppose a bin $[l,r)$ meets $J'$ and $r>j_1$.
Let $q=j_1-\delta/2$, and $p=l$ if $l\ge j_0$, otherwise $p=j_0+\delta/2$.
Then $K=[p,q]$ has length at least $\delta/2$, and each remaining part of the bin ($[q,r)$, and $[l,p)$ if $l<j_0$)
has length at least $\delta/2$. Replace $K$ by $k$ equal bins with $k^2\ge16$, a fixed number. By (2)
$$
L(\text{new})-L(\text{old})\le\underbrace{\frac{(2g_0)^2|K|^3}{12k^2}-\frac{g_0^2|K|^3}{12}}_{\le-g_0^2|K|^3/16}
+C_{J,k}\sup_x|P_n-F|^2 .
$$
The last supremum is $O_P(1/n)$ by Dvoretzky–Kiefer–Wolfowitz. So with probability tending to one no such bin occurs in a fit within
$c$ of the infimum. The left end is symmetric. Only $f$ on $J$ entered: **no assumption is made on $f$, or on the loss, outside $J$.**
If knots are restricted, round $p,q$ and the division points.

**Step 2. Local event.** This is the event of the draft, with constants chosen in the order $B_0,B_1,L_0,d,\rho,\gamma$.
Relative to a block origin, impose on $[0,d]$ the crossing lemma at scale $\sqrt d$, on $[d,2d]$ a bounded return to $[-\gamma/2,\gamma/2]$,
on the buffers $[-4L_0,0]$ and $[2d,2d+4L_0]$ that $|Z|\le\gamma$, and that $|Z|\le B_0$ on the whole block. Outside the block require that outward increments
at distance $s$ are at most $B_1+s$, as long as one stays in $J$. The draft's proof that a fixed fraction of the
blocks in $J'$ are good, except with probability $o(n^{-1/2})$, applies verbatim. It uses independent increments, a guard truncated at $A\log n$ and a Chernoff bound in
$O(\log n)$ groups of $\asymp n^{1/3}/\log n$ blocks.

**Step 3. A knot in each buffer.** Otherwise a bin $[l,r)$, inside $J$ by step 1, contains a buffer. Let $x$ be the midpoint of the **buffer** (or the nearest allowed knot), so that $|Z(x)|\le B_0$, and
$A_1,A_2\ge L_0$ the $t$-distances from $x$ to $l,r$. By (3) $b/w\le2A_2/(A_1+A_2)$ and $a/w\le2A_1/(A_1+A_2)$, so
$$
\frac{n|\zeta|}{\sqrt{N_0}}\le2B_0+B_1+\frac{4A_1A_2}{A_1+A_2}\le2B_0+B_1+4\min(A_1,A_2),\qquad
\frac{nD}{\sqrt{N_0}}\ge\frac{A_1A_2}8 .
$$
If $L_0\ge128$ and $L_0^2\ge32(2B_0+B_1)$ then $|\zeta|\le D/2$. By (1) the gain is at least $\tfrac34wD^2/(ab)\ge c\,f_0/n$,
far above $n^{-3}$.

**Step 4. Small energy.** Compare, between a knot in each buffer, with one bin over $[0,2d]$ and pieces of $t$-length about $\rho$ in the
buffers. By (3) and locality the selected fit has $nL/f_0\le C(d^3+\gamma^2/d+L_0(\rho^2+\gamma^2/\rho^2))+o(1)\le C'd^3$ there, with $C'$ independent of $d$.
Hence $|u|\le\gamma+C\sqrt{L_0}\,d^{3/2}$ on $[0,d]$, and $u(d\,\cdot)/\sqrt d$ meets the smallness conditions of the crossing lemma for small $d$.
This gives at least $\beta\sqrt{N_0d}$ observations in $[0,d]$ at which $nP_n-nA$ passes from below $-\beta$ to above $\beta$.

**Step 5. They lie in different bins.** Suppose two lie in one bin of height $H_0$. If $H_0>4f_0$ then $H_0-f\ge H_0/2$, so its
cost is at least $n|{\rm bin}|H_0^2/(4f_0)\ge2H_0/(4f_0)\ge2$, impossible for small $d$. So $H_0\le4f_0$. Between the two observations $nz=nA-nP_n$ rises with
slope $nH_0$, has jumps $-1$, starts below $-\beta$ and ends above $\beta$. Let $x_0$ be its last upward passage through $0$. Put
$$
\kappa'=\frac{g_0\beta^2}{256\,nf_0^2}.
$$
There is $x$ in an interval of length $\kappa'/(nH_0)\ge c_Jn^{-2}$ just right of $x_0$ with $nz(x)\in[\kappa',2\kappa']$. For large $n$, $\kappa'\le\beta/4$ and $2\kappa'<1$. So no jump
intervenes, since it would force another passage. Both $a,b\ge\beta/(8nf_0)$, so $2nD\ge ng_0ab\ge4\kappa'$ and by (1) the gain is at least
$$
\frac w{ab}\cdot\frac{\kappa'}n\cdot D\ge\frac{\kappa'g_0w}{2n}\ge c\,\frac{g_0^2}{f_0^3}\,n^{-3}.
$$
This excludes the pair.

**Step 6. Count.** Knots in the buffers separate the blocks. $J'$ holds at least $c\,nf_0|J|/N_0$ blocks, a fixed fraction is good, and each
gives $c\sqrt{N_0}$ bins. The total is at least
$$
c\,\frac{nf_0|J|}{\sqrt{N_0}}=c\,n^{2/3}(f_0g_0)^{1/3}|J|\ge c_*\,n^{2/3}I_J(f). \qquad\square
$$

## 4. Proof of Theorem 1(b)

Now $f$ is increasing on $J$ and strictly so. **Here $J'$ is not the middle half of $J$.** It is $J$ shortened at each end by an $\epsilon>0$ with $I_{J'}\ge\frac12I_J$, which exists since
$I_J<\infty$ by Hölder. Only $h_0<\epsilon$ is considered, so the $h_0$-neighbourhood of a point of $J'$ lies in $J$. Fix a small $\eta$ (absolute, chosen last) and, for dyadic $f_0,g_0$ and $h_0>0$, let
$$
G=\{x\in J':f(x)\in[f_0,2f_0),\ f'(x)\in[g_0,2g_0),\ |f(y)-f(x)-f'(x)(y-x)|\le\eta g_0|y-x|\text{ for }|y-x|\le h_0\}.
$$
Finitely many such classes, with $h_0$ small, carry at least half of $\int_{J'}(f|f'|)^{1/3}$ (or any given finite amount). Choose disjoint compact
subsets of nearly full measure, one per class. For large $n$ blocks from different classes are disjoint. At least $c|G|/\ell$ disjoint blocks of the class contain a point $x_0\in G$, simply because blocks
cover $G$. Use only these blocks. This choice does not depend on the data. For small $h_0$, $f\in[f_0/2,3f_0]$ within distance $h_0$ of $x_0$, so (3) holds there with other absolute constants. The five steps change as follows.

1. A bin longer than $h_0/2$ that meets the block is excluded. One side, say the right, extends at least $h_0/5$ beyond $x_0$. Use $q=x_0+h_0/10$, and $p=l$ if
   $l\ge x_0-h_0/20$, otherwise $p=x_0$. On $K=[p,q]$, $f$ is linear with slope at least $g_0$ up to $2\eta g_0h_0$, so the bias saved is at least $cg_0^2h_0^3$ for small $\eta$ and large $k$.
   The remaining parts have length at least $h_0/20$.
2. Unchanged.
3. For $y$ in a bin containing a buffer, $|y-x_0|\le Cw$. So $\mu_b-\mu_a\ge g_0w/2-C\eta g_0w\ge g_0w/4$. The lower bound on $D$ loses a factor two.
4. The bias of the comparator grows by at most $Cn\eta^2g_0^2(L_0\ell)^3$, that is $C\eta^2L_0^3$ in units of $f_0/n$. Choose $\eta$ after $d$.
5. $F$ is strictly convex on the bin, so $D(x_0')>0$ at the crossing point $x_0'$. By (1) a split just to the right has a strictly positive gain.
   The gain has no uniform lower bound, so we use exact limits. For a fixed sample take $H_\tau$ with $L(H_\tau)<L_*+\tau$, $\tau\downarrow0$, and two crossing observations in one bin.
   Along a subsequence the counts are constant and the knots of that bin converge. The margins $\beta$ persist, the limiting bin has
   a strictly profitable split and, by continuity, so has $H_\tau$ with a gain bounded below. Contradiction.
6. Unchanged, with $\sum c\,n^{2/3}(f_0g_0)^{1/3}|G|$. $\square$

*Consequence under (M).* The points with a neighbourhood of strict monotonicity form an open set that carries all of $I(f)$. So if $I(f)\ge M$, finitely many disjoint compact $J$ in it have $\sum I_J\ge M/2$, and $f$ is strictly monotone on each. Use (b) for each $J$ with the smallest of the $\tau_0$. The bounds then hold for the same $H$, and they add,
since the bins counted for different $J$ are separated by buffer knots.

## 5. Tools for the upper bound

Below, $\Pr$ and $\mathbb E$ refer to the iid sample. A nonnegative functional of the observations in an interval of probability at most $1/2$ has
expectation at most $C$ times that under the Poisson model (draft). If Lemma 1 or a moment bound is applied to an interval of larger probability, divide **that** interval at its median, at the cost of one more bin. The interval $S$ of Lemma 3 and its comparator are not divided. Suprema over fits are bounded by measurable quantities, so
expectations of suprema may be read as outer expectations. We use $\mathbb E\sup_{B\subset I}|nP_n(B)-nP(B)|^8\le C(\lambda^4+\lambda)$ with $\lambda=nP(I)$.

**Lemma 1 (contacts on one interval).** Let $y\in[0,Y]$ index an interval by expected number of observations, $Y\ge1$, and let $W(y)=N(y)-y$. There is a random $\Xi$ determined by the path on $[0,Y]$,
with $\mathbb E\,\Xi^4\le C$, such that the following holds for all absolutely continuous $u$ simultaneously. Let $[l_r,x_r]$, $r\le m$, be disjoint segments such that
$x_r$ is an observation, there is none in $[l_r,x_r)$, $W(l_r-)=u(l_r)$ and $y+u(y)$ is nondecreasing on $[l_r,x_r]$. Then
$$
m\le\Xi\sqrt{Y(1+E)},\qquad E=\int_0^Y(u')^2dy .
$$

*Proof.* Let $B$ run over dyadic blocks of length $b=Y2^{-j}\ge1$, $j\le j_{\max}$. Put $K_B=Q_B+2$ with $Q_B$ from the tube lemma after rescaling time by $b$ and height by $\sqrt b$, and at the
last depth take the maximum with $N(B)$. All moments of $K_B$ are bounded. Take the maximal blocks with energy at most one, and blocks of the last depth. As in the draft, such a leaf receives at most $K_B\sqrt b$ of the $x_r$:
one segment may start before the leaf, and each other one spends a jump, or the time or variation needed to change $W-u$ by one, in the tube of radius one observation.
A leaf at depth $j\ge1$ has a parent with energy above one, so there are $n_j\le\min(2^j,2E)$ of them, and $n_0\le1$. With $\xi_j^4=2^{-j}\sum_{B\text{ at depth }j}K_B^4$ Hölder gives
$$
m\le\sum_j\sqrt{Y2^{-j}}\;n_j^{3/4}\,(2^j\xi_j^4)^{1/4}\le\sup_j\xi_j\,\sqrt Y\Bigl(1+\sum_{j\ge1}2^{-j/4}\min(2^j,2E)^{3/4}\Bigr)\le C\sup_j\xi_j\sqrt{Y(1+E)} .
$$
$\xi_j^4$ is an average of $2^j$ independent variables with mean at most $M$ and variance at most $M'$. Since $(x-1)_+\le x^2$,
$\mathbb E\sup_j\xi_j^4\le M+1+\sum_jM'2^{-j}$. $\square$

For a histogram $u=nA-y$ on an interval where $f$ is bounded below, and $E=n\int(H-f)^2/f$. If only a part $[a,b]$ matters, keep $u$ constant outside it.

**Lemma 2 (comparator).** Let $M\ge1$ be an integer and $s_0=|S|/M^2$. $S$ has a partition $\pi$ into at most $M+1$ intervals of length at least $s_0$ with
$\sum_{I\in\pi}\int_I(f-\bar f_I)^2\le3|S|V_S^2/M^2$. If $a,b\in S$ and $b-a\ge2s_0$, keep the knots of $\pi$ in $[a+s_0,b-s_0]$ and add $a,b$. If $b-a<2s_0$, use the single bin $[a,b]$. In both cases the bias is at most
$5|S|V_S^2/M^2$.

*Proof.* Cut greedily into at most $M+1$ intervals with variation at most $V/M$ inside. From left to right, merge consecutive ones until the length reaches $s_0$, and join a short rest to the last group. A group consists of one interval with
variation at most $V/M$ and at most two parts shorter than $s_0$. Comparing with the value on that interval, its bias is at most $|I|V^2/M^2+2s_0V_I^2$ with $\sum V_I^2\le V^2$.
In the restricted partition at most one knot is dropped near each end, which joins a part shorter than $s_0$ and adds at most $2s_0V^2$ in total. A single bin shorter than $2s_0$ costs at most $2s_0V^2$. $\square$

**Lemma 3 (one interval).** Let $X=nw_S=n|S|\psi_S$. The number $m_S$ of bins whose first observation is in $S$ satisfies
$$
\mathbb E\,\lim_{\tau\downarrow0}\sup_{L(H)<L_*+\tau}m_S(H)\le C_*\Bigl(\min(X,X^{3/5})+X^{2/3}(V_S/\psi_S)^{1/3}\Bigr)\le2C_*X^{2/3}\quad(X\ge1),
$$
and it is at most $X$ for every $X$. The bounds hold for the supremum over all $H$ with $L(H)\le L_*+\tau$ if $\tau\le\psi_S/n$. For $X\ge2$ the first one holds for the $L^2$ norm of the supremum as well.

*Proof.* Write $\varphi,V,\psi$. $m_S\le nP_n(S)$ and $nP(S)\le X$ give the bound $X$, and all that is needed for $X<2$. Let $X\ge2$ and $\tau\le\psi/n$. Let $a,b$ be the first and last knots of $H$ in $S$. At most two of the counted bins do not lie in $[a,b]$.
Choose
$$
M=\max\bigl(1,\lceil(XV^2/\psi^2)^{1/3}\rceil\bigr)\le2X^{1/3},\qquad s_1=\tfrac14|S|X^{-3/4}\le s_0 .
$$

*Short case $b-a<s_1$.* The count is at most the maximum of $nP_n$ over $O(X^{3/4})$ windows with expected content at most $X^{1/4}$. Fourth moments bound its mean by $C(X^{3/4}X)^{1/4}=CX^{7/16}$.

*Loss.* Otherwise use Lemma 2 on $[a,b]$. The noise of a bin $B$ is $n\Delta(B)^2/|B|$. Full intervals of $\pi$ contribute at most $\sum_{I\in\pi}P(I)/|I|\le(M+1)\varphi$ in expectation. At most two bins have a data-dependent end, and both are longer than $s_1$. So they cost at most $2\Upsilon$ with
$\Upsilon=\sup\{n\Delta(B)^2/|B|:B\subset S,|B|\ge s_1\}$. Cover the scales $2^is_1$ by $O(X^{3/4})$ windows in all. On each the fourth moment of the supremum is at most $C\psi^4$, since the expected content is at most $C\,n\psi\,2^is_1$ and $n\psi s_1\ge1/4$. So
$\mathbb E\Upsilon\le C\psi X^{3/16}$. By locality, with $D_S$ the resulting random upper bound for $\sup_HnL_{[a,b]}(H)$, including $n\tau\le\psi$, and $n|S|V^2/M^2\le\psi(XV^2/\psi^2)^{1/3}$,
$$
\mathbb E D_S\le C\psi\bigl(X^{3/16}+(XV^2/\psi^2)^{1/3}\bigr). \tag{4}
$$

*Case $V\le\varphi/2$.* Then $\psi=\varphi$ and $f\ge\varphi/2$ on $S$. Lemma 1 with $Y\le X$ and $E\le2nL_{[a,b]}/\varphi$ gives
$$
\mathbb E\,\Xi\sqrt{X(1+2D_S/\varphi)}\le C\bigl(X\,(1+\mathbb ED_S/\psi)\bigr)^{1/2}\le C\bigl(X^{19/32}+X^{2/3}(V/\psi)^{1/3}\bigr).
$$

*Case $V>\varphi/2$.* Then $V/\psi\ge1/2$ and we need $CX^{2/3}$. Put $\theta=\psi X^{-1/3}$. Take $f$ right-continuous and cut $S$ from the left. From a point with $v=f(x)\ge2\theta$ go on until $f$ leaves $[v/2,2v]$. From a point with
$f(x)<2\theta$ go on until $f\ge4\theta$. Each completed step uses variation at least $\theta$, so there are at most $V/\theta+1\le X^{1/3}+1$ intervals.
On low ones $f<4\theta$, and they contain at most $4n|S|\theta=4X^{2/3}$ observations on average. A high interval $I_i$ has $\sup f\le4\inf f$ and $\inf f\ge\theta$. With $Y_i=nP(I_i)$ and $E_i$ the energy on $I_i\cap[a,b]$,
$$
Y_iE_i\le4n|I_i|\,nL_{I_i\cap[a,b]}(H). \tag{5}
$$
Intervals with $Y_i<1$ hold at most $X^{1/3}+1$ observations in total on average. On the others Lemma 1 bounds the count by $\sum\Xi_i(\sqrt{Y_i}+\sqrt{Y_iE_i})$, plus one per interval. The first part has mean at most $C\sqrt{(X^{1/3}+1)X}\le CX^{2/3}$.
By (5) and Cauchy–Schwarz the second is at most
$$
\Bigl(4n\sum_i\Xi_i^2|I_i|\Bigr)^{1/2}D_S^{1/2},\qquad\text{with mean at most}\quad\bigl(Cn|S|\,\mathbb ED_S\bigr)^{1/2}\le C(X\cdot X^{1/3})^{1/2}=CX^{2/3}.
$$

*$L^2$ version.* (4) holds for $(\mathbb ED_S^2)^{1/2}$: use Minkowski for the full intervals, where $\mathbb E(n\Delta(I)^2/|I|)^2\le C\psi^2$ since $n\psi|I|\ge1/4$, and the fourth moment already used for $\Upsilon$.
Then every step above holds in $L^2$, by $\mathbb E\,\Xi^2D_S\le(\mathbb E\,\Xi^4)^{1/2}(\mathbb ED_S^2)^{1/2}$ and the same bound with $\sum\Xi_i^2|I_i|$ in place of $\Xi^2$. The observation counts used have standard deviation at most the root of their mean. $\square$

The gain over the draft is (5). Where $f$ is small the energy is large, but the expected content is small by the same factor. Regions with $f<\psi X^{-1/3}$ hold too few observations to matter.

## 6. Proofs of Theorems 2 and 3

**Theorem 2.** Sum Lemma 3 over $k$. The limits in $\tau$ can be summed: for a fixed sample only finitely many $S_k$ contain observations. For shell masses $k^{-a}$ the first bound gives the orders $n^{1/a}$ for $1<a<3/2$, $n^{2/3}\log n$ for $a=3/2$ and $n^{2/3}$ for $a>3/2$, as in [heavy-tail-counts.md](heavy-tail-counts.md), but for every monotone shape.

*Grids.* Let $S$ be bounded and contain all the mass, so $X\ge1$. For $G<8M^2$ use $m\le G\le CX^{2/3}$. For $G\ge8M^2$ round the knots of $\pi$ down to the grid. They move by at most $s_0/8$. A bin from $I\in\pi$ stays in an interval $I^+$ of length at most $9|I|/8$, has length at least $|I|/2$ and noise at most
$2n\sup_{B\subset I^+}\Delta(B)^2/|I|$, with mean at most $C\psi$ and independent of $G$. The bias grows by at most $\sum(s_0/8)(V_{I^-}+V_I+\text{jump between them})^2\le Cs_0V^2$, where $I^-$ is the previous interval. So (4) holds for one random bound $D_S$ valid for all such $G$, now for the total loss on all of $S$ (here $P(S)=1$, and the noise on $I^+$ is bounded on each side of the median). In
the rest of Lemma 3 the median is one more division point. $\square$

**Theorem 3.** Finiteness: $I_S\le\varphi^{1/3}|S|^{2/3}V^{1/3}\le w_S^{2/3}$ by Hölder. We prove the local form: if $\sum_kw_{S_k}^{2/3}<\infty$ then for **every** interval $R\subset\mathbb R$, bounded or not,
$$
\limsup_nn^{-2/3}\,\mathbb E\lim_{\tau\downarrow0}\sup_{L(H)<L_*+\tau}m_R(H)\le C_*I_R(f). \tag{6}
$$
Replace $S_k$ by $S_k\cap R$, which does not increase $w$. Given $\varepsilon$, all but finitely many $S_k$ contribute less than $\varepsilon n^{2/3}$ by Lemma 3. Divide each remaining $S$ into $r$ equal intervals $S_i$. By Lemma 3
$$
\limsup_nn^{-2/3}\,\mathbb E\,m_S\le C_*\sum_{i\le r}|S_i|^{2/3}(\psi_{S_i}V_{S_i})^{1/3}.
$$
Intervals with $V_{S_i}>\varphi_{S_i}/2$ have $\psi_{S_i}\le2V_{S_i}$ and contribute at most
$2(|S|/r)^{2/3}\sum_iV_{S_i}^{2/3}\le2|S|^{2/3}V_S^{2/3}r^{-1/3}\to0$. On the others $f\ge\varphi_{S_i}/2$, and with $g_r=V_{S_i}/|S_i|$ on $S_i$ their sum is at most $\int_S(2fg_r)^{1/3}dx$.
As $r\to\infty$, $g_r\to|f'|$ almost everywhere, by differentiation of the variation measure (its singular part has derivative zero). $\int_Sg_r\le V_S$, so $(fg_r)^{1/3}$ is uniformly integrable, and the integrals converge to
$2^{1/3}I_S(f)$. This proves (6) with a new $C_*$. $R=\mathbb R$ gives the upper bound, and the lower bound is Theorem 1. $\square$

## 7. Proof of Proposition 4

Let $\eta$ be small. On $[0,\infty)$ place consecutive intervals $A_1,B_1,A_2,B_2,\dots$ with
$$
|A_j|=2^jj^{-a},\qquad |B_j|=\eta2^{-j}.
$$
Up to normalization let $f$ be $C^\infty$ and strictly decreasing, going from $2^{-j}$ to $2^{-j}(1-\eta8^{-j})$ on $A_j$ and on to $2^{-j-1}$ on $B_j$, with $|f'|\le C2^{-j}/|B_j|$ there and $|f'|\le C\eta2^{-4j}/|A_j|$ on $A_j$. (Take $-f'$ as a sum of smooth bumps in the $B_j$ plus a small positive smooth function with the required integrals.) The masses $p_j\asymp j^{-a}$ are summable. By Hölder
$$
I(f)\le\sum_j|A_j|^{2/3}(2^{-j}\cdot2^{-4j})^{1/3}+\sum_j|B_j|^{2/3}2^{-2j/3}<\infty,\qquad
\int_{A_j\cup B_j}|f'|^2\le C_\eta2^{-j}.
$$
So $f\in H^1(0,\infty)$. As a function on $\mathbb R$ it jumps at $0$.
With probability tending to one $|nP_n(B)-nP(B)|\le K_1(\sqrt{nP(B)\log n}+\log n)$ for all intervals $B$. Let $J$ be the largest index with $np_j\ge K\log n$ for all $j\le J$, so $J\asymp(n/\log n)^{1/a}$.

**No bin of a near-minimizer contains two plateaus $A_j,A_{j+1}$ with $j<J$.** Suppose $[l,r)$ does, and let $A_i$ be the first plateau it contains. So $l$ is not to the left of $A_{i-1}$, except that for $i=1$ it may be negative. Cut at $c_1$, one third into $A_i$, at the middle $c_2$ of $B_i$ and at $c_3$, two thirds into $A_{i+1}$.

* Saved bias: $n$ times at least $c\,4^{-i}|A_i|$, that is $c\,2^{-i}np_i$. The new bias on $[c_1,c_3)$ is a small fraction of this for small $\eta$.
* Noise by (2): $[l,c_1)$ has mass at most $Cp_i$ and length at least $|A_i|/3$, so it costs at most $C2^{-i}\log n$. The same holds for $[c_1,c_2)$ and $[c_2,c_3)$.
* On $[c_3,r)$, $f\le C2^{-i}$, so the mass is at most $C2^{-i}(r-c_3)$ and the cost again at most $C2^{-i}\log n$, whatever $r$ is.

For large $K$ the cut is profitable. Every $A_j$ with $j\le J$ contains an observation. Observations in $A_{3q}$ and $A_{3q+3}$ lie in different bins, so $m^-\ge\lfloor J/3\rfloor$. $\square$

**Bounded support.** The same argument with values alternating between about $1$ and $2$ on intervals of length $j^{-a}$, with tiny nonzero slopes on the plateaus so that $f'\ne0$ almost everywhere, gives bounded densities on $(0,1)$, smooth in the interior with infinite variation near one end, $I(f)<\infty$ and $m^-\gg n^{2/3}$. So bounded variation cannot be dropped in Theorem 2 in favour of $I(f)<\infty$.

**Simulation.** Step version of $f$, truncated at 5000 levels, 10 samples each. The knots are restricted to observations and jumps, so these are not exact oracles.
Standard errors of the ratios are below 0.07.

| $n$ | 100 | 300 | 1000 | 3000 |
|---|---:|---:|---:|---:|
| $m/n^{2/3}$, $a=1.1$ | 2.49 | 2.93 | 3.38 | 3.62 |
| $m/n^{2/3}$, $a=1.25$ | 1.94 | 2.12 | 2.33 | 2.44 |

*Limitation.* For $a=1.1$ the 5000 levels carry only 60% of the full mass. The truncated density has finitely many steps, so its ratio must fall again for larger $n$, and the truncation already flattens the growth in the table (referee A).
For the normal and linear densities in [count-law.md](count-law.md) the corresponding ratio decreases with $n$.

## 8. Borel contents

**Theorem 5.** Suppose

* (H1) condition (M) of section 1, for example finitely many strictly monotone or constant pieces,
* (H2) $\sum_kw_{S_k}^{2/3}<\infty$ for some partition into bounded intervals,
* (H3) $f'\ne0$ on a set of positive measure, that is $I(f)>0$.

Then, with $D_k$ the number of bins holding exactly $k$ observations and $p_k=e^{-k}k^{k-1}/k!$,
$$
\lim_{\tau\downarrow0}\ \sup_{L(H)<L_*+\tau}\ \sum_{k\ge1}\left|\frac{D_k(H)}{m(H)}-p_k\right|\xrightarrow{P}0 .
$$
This covers every density of the corollary that satisfies (M) and has $I(f)>0$, in particular all the named ones except the uniform.
It needs neither $\inf f>0$, nor smoothness, nor bounded support, and it allows constant pieces. [Section 9 of borel-law.md](borel-law.md) leaves these cases open.

*Assumed.* Sections 3 to 7 of [borel-law.md](borel-law.md), which were refereed for the linear density. They work block by block in the time $y=nF$.

*Proof.*

1. *Local statement.* Let $J$ be a compact interval in an open interval on which $f$ is strictly monotone. Then $0<\inf_Jf\le\sup_Jf<\infty$. Let $a,b$ be the first and last knots in $J$. If $b-a<s_1$ the count is $O_P(n^{7/16})$ by the short case of Lemma 3. Otherwise by (4) $\sup_HnL_{[a,b]}=O_P(n^{1/3})$, hence the energy on
   $[a,b]$ is $O_P(n^{1/3})$. Extend $u$ constantly over the rest of $J$. This replaces (3.1) there, and Lemma 2 there applies on the $y$-interval of $J$. Its blocks, levels and renewal step do not involve $f$. The at most two blocks containing $a$ or $b$ and the two bins that cross them cost $O_P((\log n)^8)$ ranks.
2. *Forced contact* (Lemma 1 there). At a contact strictly inside a bin $z$ passes through zero and takes both signs. So by (1) a split gains as soon as $D\ne0$ there, which strict monotonicity guarantees for bins in $J$. For near-minimizers pass to a limit for the fixed sample, as in section 4. Hence
   $\sup_H|D_k^J-p_km^J|=o_P(n^{2/3})$ for the bins in $J$. (The local count is $O_P(n^{2/3})$ by Lemma 3.)
3. *The rest is small.* By (H2) and Theorem 3 $I(f)<\infty$. By (M) there are finitely many disjoint $J$ as in step 1 with $\sum I_J\ge I(f)-\varepsilon$. Their complement is a finite union of intervals $R$, two of them unbounded, with $\sum I_R\le\varepsilon$.
   By (6) its expected count is at most $C_*\varepsilon n^{2/3}+o(n^{2/3})$. This covers far shells, neighbourhoods of zeros, poles and turning points, constant pieces and singular parts together. (An earlier version let small neighbourhoods shrink in Lemma 3, which fails at poles, where $w=\infty$.)
4. *Division.* $m^-\ge c_*n^{2/3}\min(I(f),1)$ with probability tending to one, by Theorem 1. Let $\varepsilon\to0$. This gives each $k$. Convergence of the sum follows since $\sum p_k=1$. $\square$

*Role of the hypotheses.* On a constant piece $D\equiv0$ and meetings need not be knots, so individual minimizers can merge bins there. This does not matter, since the piece holds $o(n^{2/3})$ bins. At a turning point $D$ can vanish for a straddling bin, and such bins lie outside the $J$.
Without (H3) the claim fails in general: for the uniform density $m^-=1$.

## 9. The constant

Track C proves $m/n^{2/3}\to\kappa I(f)$ in $L^1$ for $f$ piecewise $C^1$ on a bounded interval with $\inf f>0$ and $f'\ne0$ a.e. ([mean-constant.md](mean-constant.md), written [C] here).
Its argument is local, and (6) controls everything outside finitely many good intervals.

**Theorem 6.** Let $\kappa$ be the constant of [C]. Suppose $\sum_kw_{S_k}^{2/3}<\infty$ for some partition into bounded intervals, and (S). Then
$$
\mathbb E\ \lim_{\tau\downarrow0}\ \sup_{L(H)<L_*+\tau}\Bigl|\frac{m(H)}{n^{2/3}}-\kappa I(f)\Bigr|\longrightarrow0 .
$$
So $m^\pm/n^{2/3}\to\kappa I(f)$ in $L^1$. This covers every density named in the corollary: normal, logistic, exponential, Cauchy, Student, Pareto, lognormal, Beta and Gamma. Zeros, poles, tails, turning points, constant pieces and jumps are all allowed.
If $f'=0$ a.e. the limit is zero.

*Tolerance.* If the support is bounded, or more generally if $|S_k|\le Cn$ whenever $nw_{S_k}\ge2$, the supremum may be taken over all $H$ with $L(H)\le L_*+\eta_nn^{-3}$, for any $\eta_n\to0$.
Some condition of this kind seems to be needed, see the remark at the end of the section.

*Assumed from [C].* Theorem 2 (tube mass at one observation against a fixed width), Theorem 3 (uniqueness of the ground state), the proof of Proposition 6, and the split computation of its section 2. Only their use on part of the line is new.

### Local statement

**Proposition 7.** Let $J=[j_0,j_1]$ be a compact interval with $f\in C^1$ on a neighbourhood of $J$, $f>0$ and $f'\ne0$ on $J$. Let $\eta_n\to0$ and $m_J$ count the occupied bins whose first observation is in $J$. Then, **for $H$ near-optimal on the whole line**,
$$
\mathbb E\sup_{L(H)\le L_*+\eta_nn^{-3}}\Bigl|\frac{m_J(H)}{n^{2/3}}-\kappa I_J(f)\Bigr|\to0 .
$$

*Proof.* Notation of [C]: $T=n^{1/3}$, $t=TF(x)$, $\varepsilon=1/T$, $X=Z-u$. Here $c\le|f'|$ and $c\le f\le C$ on $J$. Let $k_0,k_1$ be the first and last knots of $H$ in $J$. The bins between them are full bins of $H$. All others counted in $m_J$ number at most two.

Letters: $\vartheta$ is the width of end pieces of $J$, $\alpha$ a tube width (called $a$ in [C]), $r$ a window radius. $\omega(\cdot)$ is the function of [C, Corollary 7].

1. *Ends.* For each fixed $\vartheta>0$, with probability tending to one all these $H$ have $k_0\le j_0+\vartheta$ and $k_1\ge j_1-\vartheta$. Otherwise a bin contains an interval $K_0\subset J$ of length $\vartheta$. Cut the middle half of $K_0$ out of it into finitely many equal bins.
   As in step 1 of section 3 this saves a fixed amount against $O_P(1/n)$, whatever the bin does outside $J$. Call this event $\Omega_n$. Outside it use that $\sup_Hm_J/n^{2/3}$ is bounded in $L^2$ by Lemma 3, so that the contribution vanishes. ($\psi_J/n\ge\eta_nn^{-3}$ for large $n$.)
2. *Energy.* On $\Omega_n$ with $\vartheta<|J|/4$, $k_1-k_0\ge s_1$. By (4) in $L^2$ one variable $\mathcal E=D_J/\inf_Jf$ bounds $\int(u')^2dt$ over $[k_0,k_1]$ for all $H$, and $\mathcal E/T$ is bounded in $L^2$. This replaces the global comparator of [C]. It uses only locality (section 2): $H$ is compared with a partition that has the same knots $k_0,k_1$ and is unchanged elsewhere.
3. *Tube.* Let $\bar u=u$ on $[k_0,k_1]$, constant on the rest of $J$, and $\bar X=Z-\bar u$. $\bar u$ is not the curve of a fit. But the **proof** of [C, Theorem 2] uses only absolutely continuous curves with a common energy bound, and works leaf by leaf on any $t$-interval.
   Apply it on $TF(J)$ to the family of all these $\bar u$ on $\Omega_n$, taken as empty off $\Omega_n$. The two end pieces outside $[k_0,k_1]$ lie in fixed intervals of $t$-length at most $C\vartheta T$. By its last claim their jumps number at most $C\vartheta^{1/4}T^2$ in mean, and
   since $\rho_\alpha\le C/\alpha$ they change $\frac1T\int\rho_\alpha$ by at most $C\vartheta/\alpha$, for $X$ and for $\bar X$ alike. Let $S_J$ be the number of jumps in $[k_0,k_1)$ with $-\varepsilon\le X_-\le0$. (An observation at the knot $k_0$ has $X_-=0$ and belongs to the bin that starts there.) Then
$$
\limsup_n\mathbb E\,\mathbf 1_{\Omega_n}\sup_H\Bigl|\frac{S_J}{T^2}-\frac1T\int_{TF(J)}\rho_\alpha(X)\,dt\Bigr|\le C_J\bigl(\alpha^{1/14}+\vartheta^{1/4}+\vartheta/\alpha\bigr),\qquad
\limsup_n\mathbb E\,\mathbf 1_{\Omega_n}\sup_H\frac{E_{1,J}}{T^2}\le C_J\beta .
$$
4. *Limit at a random place.* Choose $H=H_n$ measurably as in [C, section 7]. Let $U$ be uniform on $F(J)$. The proof of [C, Proposition 6] applies to windows $[t_0-r,t_0+r]$ inside $TF([k_0,k_1])$. For each $\vartheta$ the upper limit of the probability that a window is not inside is at most $C\vartheta$, so it tends to zero.
   Check of its global-looking steps:
   * *Expected energy of a window* is at most $C_Jr$, by step 2. This gives knots on both sides within a tight distance and tightness of $u_n^\circ$ in $H^1_{loc}$. Here $|\gamma|=|f'|/f^2$ is bounded below on $J$.
   * *Limits are ground states.* If a finite partition of $[p,q]$ were cheaper, replace the fit between knots $p_n\to p$ and $q_n\to q$. **Nothing outside $[p_n,q_n]$ changes**, so $L(H_n)$ falls by at least $c\delta/n$. This contradicts $L(H_n)\le L_*+\eta_nn^{-3}$, where $L_*$ is the infimum on the whole line. No packing argument is needed.
   * *$K$ null, Donsker's theorem, uniqueness, independence at two places* concern the path near the chosen places only.

   So, as in [C, Corollary 7] and with $\gamma,\omega(\cdot)$ as there,
$$
\frac1T\int_{TF(J)}\rho_\alpha(X)\,dt\ \to\ \int_{F(J)}\gamma^{1/3}\,\omega(\alpha\gamma^{1/3})\,dv\ \text{ in }L^2,\qquad\text{and the limit tends to }\kappa\int_{F(J)}\gamma^{1/3}dv=\kappa I_J(f)\quad(\alpha\to0).
$$
   Neither side involves $\vartheta$. For each $\vartheta$ the places near the ends of $J$ give the $L^2$ error an upper limit of at most $C\vartheta/\alpha$. So this upper limit is zero for each fixed $\alpha$.
5. *Bins and crossings.* Each occupied bin between $k_0$ and $k_1$ has a jump with $-\varepsilon\le X_-\le0$, so $m_J\le S_J+2$. Conversely each such bin lies in $J$, where $|f'|\ge c$ has one sign. If its height is at most $C_0$ and it has two $\beta$-robust crossings, a split gains at least $c_J\beta^3n^{-3}$, which is impossible for large $n$.
   Bins of height above $C_0$ hold $O(\mathcal E)$ observations. So $m_J\ge S_J-E_{1,J}-O(\mathcal E)$. The term $E_3$ of [C] is absent.

Let $n\to\infty$, then $\beta\to0$, then $\vartheta\to0$, and last $\alpha\to0$. $\square$

### Proof of Theorem 6

By Theorem 3 $I(f)<\infty$. Let $\varepsilon>0$. The points near which $f$ is $C^1$ with $f>0$ and $f'\ne0$ form an open set, which by (S) carries all of $I(f)$. Choose finitely many disjoint compact intervals $J_i$ in it with $\sum I_{J_i}\ge I(f)-\varepsilon$.
The complement is a finite union of intervals $R_i$ with $\sum I_{R_i}\le\varepsilon$. Every occupied bin has its first observation in exactly one $J_i$ or $R_i$, so
$$
\Bigl|\frac{m}{n^{2/3}}-\kappa I(f)\Bigr|\le\sum_i\Bigl|\frac{m_{J_i}}{n^{2/3}}-\kappa I_{J_i}(f)\Bigr|+\sum_i\frac{m_{R_i}}{n^{2/3}}+\kappa\varepsilon .
$$
Take the supremum over $H$ and expectations. For fixed $J_i,R_i$ the first sum tends to zero by Proposition 7. The second has upper limit at most $C_*\varepsilon$ by (6). Let $\varepsilon\to0$.

*Tolerance.* Proposition 7 allows $\eta_nn^{-3}$. In (6) Lemma 3 is used with $\tau\le\psi_S/n$ for intervals $S$ with $n|S|\psi_S\ge2$. There $\psi_S/n\ge2/(n^2|S|)\ge\eta_nn^{-3}$ as soon as $|S|\le2n/\eta_n$, which holds for large $n$ under the stated condition. $\square$

**Remark (heuristic, by [referee C](../reviews/general-referee-c.md)).** Without a condition on $|S_k|$ the tolerance $\eta_nn^{-3}$ seems to be too large. Let $\Pr(X>x)\asymp x^{-\nu}$. Giving each observation beyond $x$ its own bin changes $L$ by about $x^{-1-2\nu}$.
This is below $n^{-3}$ for $x\ge n^{3/(1+2\nu)}$, and there are about $n^{(1-\nu)/(1+2\nu)}$ such observations, which is more than $n^{2/3}$ if $\nu<1/7$. The first statement of Theorem 6, with $\tau\downarrow0$, is not affected.

### What this settles

* The gap named in section 8 of [C] for zeros and tails. The bound needed there is (6).
* Its sketch for flat pieces. $I_R(f)=0$ there, so (6) gives $o(n^{2/3})$ with no splice at the ends.
* Conjecture 1 of [count-law.md](count-law.md), beyond its present hypotheses, given [C].

Referee B's fits agree: $m/(n^{2/3}I(f))$ at $n=1000$ is 0.73 for $1/2+x$, 0.78 for $2x$ and the exponential, 0.74 for Beta(0.3, 1).

**Not covered.** (i) Data-dependent fits with only asymptotically optimal risk (part 2 of [C, Theorem 1]). Locally the packing argument still works, but (6) is proved for near-minimizers only. (ii) Uniform grids. (iii) (M) in place of (S), for $m^\pm$. I expect it to hold: $f$ is differentiable
at almost every place, which is all the local limit needs, and step 5 can use section 4, step 5. This is not written out.

## 10. Open points and attacks tried

**Checked.** Equation (1) numerically on 2000 random step densities and samples (error $10^{-15}$). Lemma 2 on 4000 random step densities with clustered knots (largest ratios 0.69 and 0.64, against 3 and 5).
Points that needed care:

* A cut close to an existing knot has noise $\Delta(B)^2/|B|$ with infinite expected supremum. Hence $p,q$ in step 1 keep a fixed distance, and Lemma 3 works between actual knots with a minimal length $s_1$.
* Only knots inside $S$ are used as ends of a replacement, so no noise from outside $S$ enters. Otherwise a bin reaching from the centre into a far shell would cost too much, and Theorem 2 would need stronger tail decay.
* On the line the infimum may be approached by letting a bin around an extreme observation grow without bound. This is why all counts are limits over near-minimizers.
* Grids use the total loss, near-minimizers the local one. Theorem 2 for grids is stated for bounded support only.
* In Theorem 6 a bin crossing the end of $J$ could transmit information about the outside. It does not matter: only complete bins between two knots in $J$ are compared, and the ends of $J$ are reached up to an arbitrarily small distance.

**Open.**

* A sharp condition for $\mathbb E\,m^+=O(n^{2/3})$ for all shapes. $\sum w^{2/3}<\infty$ is sharp for tails with regular shell masses $k^{-a}$, $a\ne3/2$, but not proved necessary in general.
* Lower bound without (M). Steps 1 to 4 still work, but step 5 needs $D\ne0$ at the crossing points. [compact-h1-counts.md](compact-h1-counts.md) proposes a proof for $H^1$ densities on a compact interval, which I have not checked.
* $n^{-3}$ tolerance and grids of mesh $n^{-2}$ in Theorem 1(b), where $f'$ may vanish on a null set or on part of $J$.
* The exponent between $1/2$ and $2/3$ for singular densities. Only $o(n^{2/3})$ is proved.
* Theorem 6 for grids, for asymptotically optimal risk, and under (M).
