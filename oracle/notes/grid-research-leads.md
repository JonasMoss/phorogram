# Two further leads on grid risk and counts

**Historical sketches.** The separate [weak-trend result](weak-trends.md)
concerns the statistical cost of oracle knowledge. Here the target is
fixed and only the grid changes. We record the remaining arguments for
issue 5, items 2 and 4, to make them available for checking. Neither
conclusion below has been assembled in Lean.

## 1. Excess risk beyond one grid cell per observation

**Update.** The [lower](grid-excess-lower.md) and
[upper](grid-excess-upper.md) bounds now have paper proofs with an
[AI review](../reviews/grid-excess-ref.md). The sketch below records
the original route.

The lower-bound argument in [many knots](many-knots-rate.md), Section 5,
appears to give $\mathbb E(L_S-L_*)\gtrsim_f1/G$ for every deterministic
menu of at most $G+1$ points when $G\ge n$, for nonuniform $H^1$ densities.
At the time of this sketch the matching upper bound was missing.

Keep the natural coordinates, $\rho,\varphi,\beta$ of that note. Write
$j=(n\varphi\rho)^{-1/2}$ for the jump size. Add a deterministic mesh
of spacing at most $\rho j^2/8$ in physical units. This costs $O_f(n)$
points. In Lemma 10 use the same good middle halves and discard short
gaps as there. There are $O_f(G)$ gaps and the retained ones have total
physical length bounded below. Thus
$\sum_i r_i^2\gtrsim_f 1/(G\rho^2)$ by Cauchy–Schwarz, where
$r_i\le j^2/8$ is the nearer endpoint distance in natural time.

In the event of Lemma 11 change the central floor to
$r/(4j)+B|t|$ and the right endpoint ceiling to $2j$. The ceiling
is $o(1)$, sufficient for the test partition in (a). Separation and
(b)–(d) require only the same sign and fixed margins. The replacement
in (e) gains a constant times $r/j$ in natural loss units.

In the Poisson comparison of Lemma 12 require **no jump** on the left
through distance $j^2$, and **exactly one jump** on the right through
$t_+$. This costs probability at least a constant times $r/j^2$
since $r\le t_+\le j^2/8$. On the left, from $|t_-|$ to $j^2$,
$w(t)\ge(1-\epsilon)|t|/j$, which covers the floor. Above the floor
the initial heights at $j^2$ on the left and $t_+$ on the right
are both between $j/2$ and $2j$ for large $n$. The stopped-process
estimate in step 3 uses $j=O(y_0)$ and gives probability at least a
constant times $j$ on each side. Steps 4 and 5 and the comparison
back to fixed sample size use the unchanged outer constraints.
This yields probability $\gtrsim r$ uniformly even for $r\ll j^2$.
The simultaneous replacement then gives
$$
 \mathbb E(L_S-L_*)\gtrsim_f \frac1{nj}\sum_i r_i^2
 \gtrsim_f \frac1G,\qquad nj\rho^2=1/|\beta|.
$$
A referee should check this substitution against all uses of the
old lower cutoff in Lemmas 10–12.

## 2. A possible closure of the upper gap in occupied counts

**Update.** The [subsequent proof](count-upper-gap.md) covers every
deterministic grid for strictly positive nonuniform densities. It
uses different radii for occupation and swing tests and handles
small denominators by a separate variation estimate. Both count theorems
are now [proved in Lean](../lean/GridH1/FullCount.lean).

Take a strictly positive nonuniform $H^1$ density bounded between
$\lambda$ and $M$. Use the [certified site proof](count-upper-gap.md)
for the least occupied count of exact minimizers. Work along deterministic
$n^{11/8}\le G=o(n^2)$, overlapping the formal interval at its upper
end. Put
$$
 T=n^{1/3},\quad h=(n^2/G)^{1/5}\to\infty,\quad h\le n^{1/8},
 \quad q=n/h^3,\quad \nu=h^5/n,\quad S=T^2/h.
$$
Use $Q=\lceil Jq\rceil$ with $J$ fixed as in
[arithmetic_scale](../lean/GridH1/ArithmeticScale.lean),
$H=\sqrt{\nu Q}\asymp h$, $\xi=H/Q$ and $V=HG/T\asymp QS$.
Here $h$ is a scale parameter and $\xi$ is the strip width called
$h$ in the arithmetic lemma. Constants in the comparisons can depend
on the fixed failure and error budgets.

### Supply and ancestors

**Lean inputs added.** For any dyadic probability depth with leaf length
$\ell$ and $n\ell\ge2$, [grid_near_nodes](../lean/GridH1/NearNodes.lean)
bounds the leaf count and all ancestor nodes for any finite subset of
$(0,1]$ with $|d|\le\sqrt{n\ell}$ by a common envelope of mean
$O_f(\sqrt{T/\ell})$. It holds simultaneously for all minimizers.
The observation transfer [certified_transfer_dyadic](../lean/GridH1/CertifiedBlocks.lean)
charges $6b$ per such leaf meeting the selected observations.

Take $\ell\asymp h^{5/2}/n$ in probability time, $b=H/4$.
Below, the shortest witness distance $w_3$ is a fixed multiple of
$h^3/n$. The transfer can use $d_0=\lfloor Gw_3/2\rfloor$ cells since
$(d_0+2)/G\le w_3$ and $\ell\le\lambda(d_0-1)/G$ eventually.
The overhead relative to the observation supply $bT^2$ is
$O_P((n\ell)^{-1/2})$. The loss term is $O_P(T)$. Thus the old
restriction $1/w_3=O(T^2)$ disappears. As in
[CertifiedSupply](../lean/GridH1/CertifiedSupply.lean), this leaves
a constant times $V$ sites or a charge of $O(Q)$ per occupied bin.

### Three denominator ranges

Use witness distances
$$
 (w_1,w_2,w_3)=n^{-1}(C h^4,h^{7/2},c h^3),\qquad
 v_i=e w_i,\quad e=|a|/4096 ,
$$
where $a$ is the fixed local slope. First fix the edge error budgets
and the ratio $L$ returned by [few_band_runs](../lean/GridH1/FewBandRuns.lean).
Take $\kappa$ sufficiently large for spacing at widths up to $Lw_i$.
Set $\nu R_i^2=1/(\kappa w_i)$ for $i=1,2$, and $R_3=4/\xi$.
Choose $c>0$ small so $\kappa w_3\nu R_3^2=16\kappa w_3 Q\le1$.
A resonant denominator $r$ satisfies $r\ge1/(2(M+1)\nu)$ by bounded
height. Choose $C$ large so $v_1\nu r^2H\ge64$ at this lower bound.
For the next two tests $v_{i+1}\nu R_i^2H\gtrsim h^{1/2}$.
Use [denominator lifting](../lean/GridH1/ThreeBands.lean) in the first
range containing $r$. The remaining geometry follows from
$Gw_3^2\gtrsim h$, $nw_1^2/H=O(h^7/n)=o(1)$ and $Q/G=o(w_3)$.
The run theorem gives, at each width $w$, a run count at most
$\rho U$ with arbitrarily small prescribed $\rho$ and failure budget,
where $U=\sqrt{T/w}$. Fix these budgets before choosing $\kappa,c,C$.

### Edge error

Use [grid_tube_near_knots_refined](../lean/GridH1/RefinedRuns.lean)
directly with dyadic width comparable to $w$ and refinement factor
comparable to $h$. There are at most two anchors per run. Relative
to $V$, the leading cost is bounded in probability by a constant
times $2^{-r/2}+r\rho+(1+\log n)/U$ with $r$ skipped levels. First
choose $r$ large, then $\rho$ small. For $D=O_P(T)$ the failed volume
$Dw/h$ divided by $H/T$ is $O_P(h^2/T)$. The extra tree term costs
$O_P(h^{5/2}(1+\log n)/T)$ from $O_P(Th\log n)$ nodes times
$\sqrt{w/(hT)}$. The discarded grid fraction relative to supply is
$O_P((T+n/H)/V)$. All three errors vanish at $h\le n^{1/8}$.

### Local trials for interiors

This is the main unformalized step. Use the earlier probability leaves
$I=(l,r]$ of length $\ell$, $m=n\ell$, and clock $s_i=F(i/G)$.
Keep only leaves with a selected site at distance at least $2w$
from both run ends, with its original witness. Their nodes are
$O_P(\sqrt{T/\ell})$ by the new theorem. Discard leaves with fitted
curve energy above $H^2/(4m)$, using the probability-time energy of
[fitted_drift_curve](../lean/GridH1/FittedTube.lean).
There are $O_P(Tm/H^2)$ such leaves, each with at most $1+G\ell/\lambda$
sites. Relative cost is $O_P(m^2/(TH^3))=O_P(h^2/T)$.

On a remaining leaf the centered fitted cumulative count oscillates by
at most $H/2$. With $N$ the counting measure, the true drift there is
therefore within $H$ of
$$
 X_i-jH,\qquad X_i=N((l,s_i))-n(s_i-l)
$$
for a single integer $j$ obtained by rounding the offset at the
selected site. The offset absorbs $N([0,l])$. At any probe
$|X_i-jH|\le2H$ with $i+2Q\le G$ and $s_{i+2Q}\le r$, a
[clock swing](../lean/GridH1/ClockSwing.lean) forces the drift above
$2H$ then below $-2H$. This contradicts
[RunSwing.edge](../lean/GridH1/RunSwing.lean) at the **original
selected site**, since $\ell/\lambda\le w$ and both endpoints are
in the same leaf. No probe needs its own witness. All selected sites
in the leaf are probes except possibly the last $2Q$ grid indices.

For fixed $j$ let $L_j$ count live probes as in
[live_tail_clock](../lean/GridMiddle/Trials.lean). Probe tests use
$(l,s_i)$ and swing tests use $[s_i,s_{i+2Q})$, all within the leaf.
Thus they are past and future measurable respectively, and the mark
below uses only leaf increments. Under the unconditioned Poisson law
$\Pr(L_j>2Qk)\le e^{-pk}$ for fixed $p>0$. At the chosen offset all
probes are live. If $N(I)\le4m$ the selected site implies
$|j|\le B=\lceil 5m/H+2\rceil$. Let $L_*$ be the maximum of $L_j$
over these offsets on this event, and $2Q(1+m/\lambda)$ otherwise,
which dominates the deterministic site count. For $0<t<\min(p,1,\lambda)$,
$$
 \mathbb E\exp(t L_* /(2Q))
 \le (2B+1)e^t/(1-e^{t-p})+e^t=:K
$$
by the geometric tail and $\Pr(N(I)>4m)\le e^{-(5-\exp(1))m}$.
Use $tL_* /(2Q)-\log K$ as the mark in
[marked_leaves](../lean/GridH1/MarkedLeaves.lean) and zero outside the
tree. This gives an aggregate interior bound, including the end indices,
$$
 O_P\left(Q\left[1+\log n+\sqrt{T/\ell}\log(2+m)\right]\right)
 =o_P(V)
$$
since $\log(2+h)/h^{1/4}\to0$ even for arbitrarily slow divergence.
The conditioning cost $O_P(\log n)$ occurs only once.

Finally [strict_nonresonant_probability](../lean/GridH1/StrictPhaseSites.lean)
gives $Q(C' m_{\rm bins}+\delta S)$ for nonresonant sites, for arbitrary
fixed $\delta>0$. A strict least fit has $m_{\rm bins}\le2m^-+1$.
Absorbing these budgets would give the conjectured lower order $S$.
The fixed positive quadratic multiples already follow from
[FineLower](../lean/GridH1/FineLower.lean). The remaining checks are
the local mark, its deterministic application to all run selections,
and assembly of the parameter and probability budgets.
