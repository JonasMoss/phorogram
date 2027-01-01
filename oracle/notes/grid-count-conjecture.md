# Two transitions in the number of occupied bins

**Research status.** The proposed law concerns counts. It does not
assert that the pilot finds the same knots, or that the risk has the same
transitions. See [issue 5](https://github.com/JonasMoss/phorogram/issues/5),
especially items 4 and 6.

## The greatest occupied count

Three paper arguments address ties. See the independent AI reviews of
[the phase transfers](../reviews/grid-ratio-upper-referee.md) and
[the cut bounds](../reviews/grid-subdivisions-referee.md). [Subdivisions](grid-subdivisions.md)
gives the matching upper order for positive densities with finitely many
pieces of slope bounded above and away from zero, with an extension to
finite-order critical points. It gives ratio one in the middle for a class
including normalized exponentials. For a linear density [quadratic ties](grid-ties.md)
gives two limiting counts conditional on the phase argument. For the ramp
they differ whenever $G/n^2\to d$ with $0<d<27/8$. [Approach from below](grid-ratio-upper.md)
gives ratio one for the linear family on $n^2/(\log n)^{2-\epsilon}\le G=o(n^2)$,
conditional on the stated inputs. The full middle range for the ramp remains open.

## Subsequent results for least occupied counts

**Lean theorem for the oracle.** For every strictly positive nonuniform
$H^1[0,1]$ density the [full grid argument](count-upper-gap.md) gives
$$
 \mathbb E m_f^-\asymp_f \min\{G,n^{4/15}G^{1/5},n^{2/3}\}
$$
uniformly over deterministic integers $G\ge1$ for large $n$. The same
scale holds in probability with constants depending on the failure
budget. [FullCount](../lean/GridH1/FullCount.lean) proves both statements.
A comparable theorem allowing zeros and the general pilot comparison
remain open.

**Lean update for the linear oracle.** The [middle proof](../lean/GridMiddle/Main.lean)
reaches $n^2/(\log n)^{21}$, hence every fixed power strictly between
$n$ and $n^2$. The [quadratic proof](grid-quadratic.md) gives order
$n^{2/3}$ for every fixed $D>0$ and $G\ge Dn^2$, including $G=n^2$.
The upper count is tight and the quadratic lower bound holds with a fixed
constant with probability tending to one, simultaneously over grids and ties.
[Join](../lean/GridMiddle/Join.lean) bounds the mean throughout
$n^{3/4}\le G\le n^2$ with at most a $(\log n)^{63/10}$ loss on the
lower side. For the least count of a strictly positive nonuniform linear
density, the general theorem above also covers the range where $n^2/G$
diverges but stays below $(\log n)^{21}$.

**Lean update for general densities.** For every nonuniform $H^1$ density,
[WideLower](../lean/GridH1/WideLower.lean) gives the occupied-count
lower bound $n^{5/12}/(1+\log n)$ up to a fixed factor in mean and
with probability tending to one throughout $n^{3/4}\le G\le n^2$.
[EdgeLower](../lean/GridH1/EdgeLower.lean) improves this to
$n^{1/6}G^{1/4}/\sqrt{1+\log n}$ up to a constant for $C_f n\le G\le n^2$
by [counting visits inside the edge strips](grid-h1-sites.md#counting-visits-inside-the-edge-strips).
[FineLower](../lean/GridH1/FineLower.lean) adds the lower bound
$n^{2/3}/(1+n/\sqrt G)$ for $G\ge C_f n$ in both senses. This
gives the conjectured lower order $n^{2/3}$ on $G\ge Dn^2$ for
every fixed $D>0$, uniformly for deterministic grids. [FineUpper](../lean/GridH1/FineUpper.lean)
bounds the expected supremum of the largest occupied count over all
grid sizes by $C_f n^{2/3}$, even for the uniform density. Thus both
extremal means have order $n^{2/3}$ for nonuniform densities throughout
$G\ge Dn^2$.
For strictly positive $H^1$ densities the [strict merging proof](../lean/GridH1/AllUpper.lean)
gives the least-count mean upper bound
$C_f\min\{G,n^{4/15}G^{1/5},n^{2/3}\}$ for every grid size. The matching
lower bound is formalized in particular on
$n^{319/240}\le G\le a_f n^{13/9}$ in mean
([CriticalOrder](../lean/GridH1/CriticalOrder.lean)).
The all-grid Lean theorem above covers the remaining grids for strictly
positive nonuniform densities.
[The local site estimate](grid-h1-sites.md) reaches $G=n^2$ without
logarithms. [The occupied-bin reduction](../lean/GridH1/Excess.lean)
localizes the remaining problem above $n^{3/4}$ to excess visits inside
occupied bins of controlled slope. The excess tail remains open.
For $C_fn\le G\le n^2$, the [two-width alternative](grid-h1-sites.md#crossings-in-a-family-of-rational-bands)
forces order $n^{2/3}$ robust crossings in intermediate bins if the
conjectured lower bound fails, and bounds the contribution of any
collection of separated rational bands.

| Question | Paper result |
|---|---|
| Can a chosen endpoint bias the phase? | [Fixed endpoints](grid-phase.md) give the same asymptotic fraction for each fixed irrational resolution. There is a rational counterexample. |
| How fast does the retained fraction vanish? | [Renewal bounds](renewal-fifth.md) give order $z^{1/5}$ including the secondary rule at irrational $z$. |
| What transfers to a positive linear density? | [Claim 2](grid-phase.md) gives a limit for $G/n^2\to d>0$, with an explicit upper branch. [Return branches](return-branch.md) make it explicit for $d\ge(1+s/2)^3/(3s)$ with slope $0<s<2$. |
| When does the pilot ratio tend to one? | [Second transition](pilot-second.md) and [matching](ratio-intermediate.md) give this for the linear family when $d\ge(1+s/2)^3/(6s)$, including infinity. |
| How far below $n^2$? | [Joined bounds](grid-middle.md#joining-the-bounds-in-probability-and-in-mean) give order $n^{4/15}G^{1/5}$ in mean with a high-probability lower bound throughout $G/n^{1/3}\to\infty$, $G/n^2\to0$ for both least counts. [Linear CV](linear-cv-grid.md) includes same-sample dyadic bandwidth selection. |

The arguments in the table are on paper, conditional on the cited inputs.
The [fresh](../reviews/middle-fresh-one.md) [reviews](../reviews/middle-fresh-two.md)
cover the middle proof and its joins. The upper bound in probability
means tightness after division by the displayed order.
For positive linear densities they join the [coarser grids](grid-pilots.md)
without a gap in the count exponent. The pilot here uses the same sample
and a reflected Gaussian kernel. The older Lean results are listed below.
The pilot ratio for shrinking resolution and a [common middle constant](constant-audit.md)
remain open. The [duration bounds](count-short-tail.md)
show matching long tails after scaling by $\kappa$ and rule out
concentration at zero duration. The unresolved comparison is at fixed
microscopic durations. The [pinned bridge criterion](micro-bridge.md)
gives a sufficient two-bridge concentration estimate in equation (13).
The [excursion argument](micro-excursions.md) reduces the required rate to an
inverse logarithmic power. Its alternative (8) requires a variance bound
at deterministic local lengths and allows the means to vary.
[Stability under price changes](micro-locality.md) controls a shrinking
price window. The universal constant remains open.

## One prediction for every grid

Take a positive $C^{1,1}$ density $f$ on $[0,1]$ with $f'\ne0$ almost
everywhere. Start with $f(x)=1/2+x$. For $n$ iid observations and a
deterministic uniform grid of $G=G_n\to\infty$ cells, minimize integrated
squared error to the target with empirical bin masses. Let $m_q^-$ be
the least occupied count among minimizers. Take $q=f$ or the same-sample
reflected Gaussian kernel pilot $q=g$ with deterministic $b\asymp n^{-1/5}$.

The simplest guess is
$$
m_f^-\asymp_P \min\{G,\ n^{4/15}G^{1/5},\ n^{2/3}\},
\qquad m_g^-/m_f^-\to_P1.
$$
For $G=n^{\alpha+o(1)}$ the exponent is
$\min\{\alpha,(4+3\alpha)/15,2/3\}$. The only changes of slope are at
$1/3$ and $2$. In particular there is no change of exponent at $3/4$,
$8/9$, $1$ or $4/3$. The order alone would not imply ratio one.

## A sharper guess with one unknown curve

Write $a=f(x)$ and $s=|f'(x)|$. Let $\psi$ be the Gaussian lattice cut
probability of [grid-law](grid-law.md), and $\kappa$ the free count
constant of [mean-constant](mean-constant.md). Guess that
$c_*=\lim_{t\downarrow0}\psi(t)t^{-4/15}$ exists in $(0,\infty)$.
Define
$$
t=\frac{ns^2}{G^3 a},\qquad z=\frac{Gs}{n^2a^3}.
$$
Conjecture that for both targets $m_q^-/M_n\to_P1$, where
$$
M_n=\int_0^1 G\psi(t)R(z)\,dx,\qquad
R(0)=1,\quad R(z)\sim\frac{\kappa}{c_*}z^{-1/5}
\quad(z\to\infty).
$$
Here $R$ was originally conjectured to be positive, universal and continuous.
**Revision.** Allow jumps at positive resolutions. The [kink calculation](grid-quadratic.md)
shows why continuity conflicts with the proposed linear-density limit even
after spatial averaging. The two predicted exponents are unchanged. This is an
asymptotic formula, with no claim of a finite-sample product structure.
At any fixed point with $s>0$, $t$ and $z$ cannot both stay of order one
as $n$ grows. So only one transition needs to be modeled at a time.

| Range | Predicted local count per unit length |
|---|---|
| $G\ll n^{1/3}$ | $G$ |
| $G\sim\lambda n^{1/3}$ | $G\psi(s^2/(\lambda^3 a))$ |
| $n^{1/3}\ll G\ll n^2$ | $c_*n^{4/15}G^{1/5}(s^2/a)^{4/15}$ |
| $G\sim d n^2$ | $n^{2/3}(as)^{1/3}F(ds/a^3)$ |
| $G\gg n^2$ | $\kappa n^{2/3}(as)^{1/3}$ |

Here $F(z)=c_*z^{1/5}R(z)$. Thus $F(z)\sim c_*z^{1/5}$ at zero
and $F(z)\to\kappa$ at infinity. No monotonicity is assumed.
The minimum of three powers is only an order statement. Taking a literal
minimum of three sharp constants would already ignore the known first
transition.

## Why these two scales?

At length $h$ the slope displaces the expected count from a straight
chord by order $nsh^2$. The sampling fluctuation is of order
$\sqrt{nah}$. Their squared ratio at $h=1/G$ is $t$.

For a finer grid, a rough count of sites within the profitable strip
around a chord of length $h$ is
$$
Gh\,\frac{nsh^2}{\sqrt{nah}}.
$$
Equating this to one gives $h=(a/(nG^2s^2))^{1/5}$. Two checks follow.

* In units of the first balance length $\ell=(a/(ns^2))^{1/3}$,
  $h/\ell=(G\ell)^{-2/5}$. If the number of contacts per $\ell$
  grows as $(\ell/h)^{1/2}$, as suggested by Brownian local time,
  the count per unit length is $1/\sqrt{\ell h}$, exactly the middle
  power including its density weight.
* The expected number of observations over $h$ is $nah=z^{-2/5}$.
  At $z\asymp1$ this window contains order one observation. Equivalently,
  the ratio of the middle and free local rates without constants is
  exactly $z^{1/5}$.

These are scaling arguments. The strip estimate treats integer counts
as continuous and ignores selection of the chord. Already at
$G\asymp n^{3/4}$ the strip width $nsh^2$ is of order one for fixed $a,s$.
Arithmetic effects can therefore spoil the middle constant long before
the predicted second transition. See [fine-grid-counts](fine-grid-counts.md),
especially Lemma M and the simulations in section 5.

## How to try to break it

1. For the linear density compare $G=n^{4/3}$ against $G=n^{8/9}$ on
   paired samples. The ratio of the two $m_f^-/J$ values, with
   $J=n^{4/15}G^{1/5}$, should approach one. A persistent different
   constant would refute the sharp guess even if the exponent survives.
   The Lean order theorem now rules out such a power loss for the linear oracle.
2. At $G\sim d n^2$ vary both $d$ and the slope in $f_u(x)=1+u(x-1/2)$,
   $0<u<2$. Count occupied-bin midpoints in fixed interior intervals.
   The stronger local prediction is that after division by
   $n^{2/3}(as)^{1/3}$ the count per unit length follows the same $F$
   at matching $ds/a^3$. Use the integrated prediction over each interval.
   Dependence on the grid phase or on $u$ after matching would challenge
   universality.
3. On the same samples track $m_g^-/m_f^-$ separately. It could converge
   to one even if the oracle constant varies between regimes. Also track
   $m_q^+-m_q^-$ before extending the claim to every minimizer.

The critical law is in [GridGeneral](../lean/GridGeneral.lean) and
[GridPilot](../lean/GridPilot.lean). The general order through $n^{3/4}$
is in [GridH1](../lean/GridH1.lean) and [PilotLower](../lean/PilotLower.lean).
[GridFine](../lean/GridFine.lean) extends the linear oracle order through
$n^{8/9}$. [GridMiddle](../lean/GridMiddle.lean) extends it through
$n^2/(\log n)^{21}$ and covers the quadratic scale. The sharp $G\gg n^2$ oracle endpoint is on paper in
[mean-constant](mean-constant.md), Theorem 1. For pilots see the sketch in
[attainment](attainment.md), section 8. None of these establishes the
whole conjecture. Flat regions on coarse grids, zeros of the density,
arbitrary data-dependent pilots and data-dependent grids are outside
the proposed statement.

See the [first simulation and independent repeat](../sim/transition/README.md) for the local prediction in test 2.

The [Poisson return model](poisson-transition.md) derives a candidate for F. Its least-count version has an arithmetic jump at z = 1/2, consistent with the revision above.

See [the fixed-end phase argument](grid-phase.md) for a proposed justification
of phase averaging at irrational resolutions and a transfer to positive
linear densities when $G/n^2$ tends to a fixed positive constant. The
draft includes a secondary tie rule and a rational counterexample.

## More on the order

These points go with [Theorem 6 of the entry](../entries/best-partition.md#5-edges-on-a-grid). The grid has $M$ cells on $[0,1]$, called $G$ above.

* *The greatest number.* In Lean it has the same order as the least for $n^{1/3}\le M\le n^{3/4}$ ([`grid_count_order`](../lean/GridH1/CountOrder.lean)) and for $M\ge Dn^2$ ([`grid_quadratic_order`](../lean/GridH1/FineUpper.lean)). In between Lean only has the upper bound of order $n^{2/3}$, for all grids at once ([`grid_sup_upper`](../lean/GridH1/FineUpper.lean)). For densities with finitely many pieces of slope bounded away from zero the order is right there too (Paper, AI-refereed, [equal heights](grid-subdivisions.md)).
* *Zeros.* For $n^{1/3}\le M\le n^{3/4}$ isolated zeros of power $a<2$ change nothing, if near them $f$ is between multiples of $|x-z|^a$ and $\int_{|x-z|\le t}f'^2$ is at most of order $t^{2a-1}$ (Lean, [`grid_count_order_zero`](../lean/GridH1/SpotOrder.lean)). Wilder zeros can ruin the order (Paper, AI-refereed, [grid law](grid-law.md)).
* *Near $M=n^2$* one meets the single observations, and the two counts can differ by a factor. For positive linear densities and $M/n^2\to d>0$ both have limits. They differ for small $d$, and for large $d$ they are equal and the same as for free edges (Paper, AI-refereed, [phases](grid-phase.md), [ties](grid-ties.md)).

## No jump at price zero

A grid with $r$ places per natural length acts like a price $r^{-6/5}$ per bin ([why](../entries/best-partition.md#why)). In the local model let every bin cost a small multiple $h$ of this price extra, or as much less. [`NoJump`](../lean/GridCounts/PricePsi.lean) says that the number of bins changes only by a small share if $h$ is small: first $r\to\infty$ for fixed $h$, then $h\to0$. It is open. With it the ratio of the counts of a kernel pilot and the oracle tends to one for $M\le n^a$ and $a<\frac7{11}$, without it for $a<\frac{22}{51}$.
