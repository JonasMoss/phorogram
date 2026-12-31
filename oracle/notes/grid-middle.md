# Closing the middle grid range by replacing a cluster of bins

**Conditional paper argument.** For the least count of the oracle the order is now
proved in Lean on every grid ([`grid_count_full`](../lean/GridH1/FullCount.lean)).
The statement for the pilot is on paper only. See the AI reviews of
[the combined proof](../reviews/grid-middle.md), [the drift and scales](../reviews/grid-middle-b.md)
and [the chain test and lower extension](../reviews/tube-chain.md).
Two fresh referees ([one](../reviews/middle-fresh-one.md),
[two](../reviews/middle-fresh-two.md)) checked the argument and the
repairs. The lower extension reaches $n^{3/4}$. The final sections
join the bounds for $G/n^{1/3}\to\infty$ and $G/n^2\to0$.

[Exact checks](../sim/transition/middle_check.py) verify the exponent
margins on the piecewise linear regions for the active blocks and
test finite examples of the rotation bound. The asymptotic argument
uses the proofs below and in the linked notes.

Let $f(x)=1+s(x-1/2)$ on $[0,1]$, $0<s<2$, with deterministic $G$.
Write $m^-$ for the least occupied count among empirical-mass grid
minimizers against $f$ or the same-sample reflected Gaussian pilot with
any measurable bandwidth in $[c n^{-1/4},C n^{-1/5}]$. This includes
the [dyadic CV rule](linear-cv-grid.md) by truncation. Then
$$
 n^{8/9}\le G\le n^{53/40}
 \quad\Longrightarrow\quad
 \Pr(m^-\ge c_f J)\to1,\qquad \mathbb E m^-\asymp_f J,
 \qquad J=n^{4/15}G^{1/5}.
$$
The upper bound follows from [normal grid count](normal-grid-count.md)
Theorem 1 as in [linear CV](linear-cv-grid.md). The extra
$n^{1/3}\log n$ is negligible. We prove the lower bound.

## Plan and units

Let $T=n^{1/3}$, $h=(n^2/G)^{1/5}$, $\nu=n/G=h^5/n$.
Thus $n^{.135}\le h\le n^{2/9}$ and $J=T^2/h$. Use
$u=nx$, $y=nF(x)$ and $t=y/T^2$. Lengths in $u$ and $y$ differ
by bounded factors. $N,P$ are empirical and fitted cumulative counts,
$a=dP/du$ the fitted height and $v=\nu a$ the counts per cell.
Write $X=(N-P)/T$. Tube time means Lebesgue measure in $t$.

We need time of order $h$ in $|N-P|\le h$ with slopes avoiding
the rational intervals of [the chain test](tube-chain.md). A split
inside a single bin can fail for arithmetic reasons. Replacing a
cluster of bins permits a larger vertical displacement.

Use [tube estimates](tube-arithmetic.md) on the modified fit of
[pilot second](pilot-second.md) §2, taking the oracle as $g=f$.
Keep the central surviving cells as in
[pilot intermediate](pilot-intermediate.md), with cutoff
$|a-f|\le n^{-.32}$, discarding a bounded number of neighboring
cells at all deletions and span boundaries. These cells have total
tube time at least $\gamma h$ with high probability. Within distance
$O(n^{.63})$ in $u$ of a kept point we still have the cutoff, the
original fit and the positive bounded target derivative on the same
retained span. Heights there are bounded above and away from zero
and are nondecreasing. We use the global tube bound $O_P(Tb)$ at
radius $b$ for the modified $X$, $1/T\le b\le1$, simultaneously.
On each energy leaf of length $l$ and energy at most one the cost
is $O(Q_l b\sqrt l)$ by rescaling or trivial length. The Hölder
sum in [MC](mean-constant.md) Theorem 2 converges. Remaining bottom
leaves cost $O_P(T/T^2)$.

## One oscillation event for all classes

Outside a set of tube time $o_P(h)$, starting at a kept tube point,
the next $U=h^2 n^{.01}$ units of $y$ include a point with
$P-N<-h$ followed by one with $P-N>h$. Require the increments of
$N-y$ from the starting point to exceed $4h$ by $U/2$ and
subsequently fall below $-4h$ by $U$, allowing both events before $U/2$. For unit-rate Poisson increments
this has probability tending to one by the invariance principle since
$h/\sqrt U\to0$ and Brownian motion visits both signs immediately.
Use the frequency estimate of [tube estimates](tube-arithmetic.md)
for failure. The drift of $P-y$ is $O(n^{-.32}U)=o(h)$ since
$dP/dy=a/f$.

Let $A\gg U$ be a scale below with $d=\lambda A^2/n$ satisfying
$\nu\ll d\ll h$ (ratios tending to zero). At the first grid point
after the negative value, $P-N$ is still negative since its increase
is bounded by $C\nu$ per cell. The last grid point before the positive
value has $P-N\ge h-C\nu$. Thus at some grid point $P-N\in[d,2d]$.
By [cluster replacement](tube-drift.md), on any run of consecutive
complete bins with height variation at most $\epsilon A/n$ meeting
the height and derivative bounds, the starting point must be within
$2A$ of a run end in $u$. Otherwise the site is inside the run and
at least $A$ from its ends, contradicting that lemma.

## The arithmetic scales

Group the forbidden fractions $p/r$ of the chain test by
$Q\le r<2Q$ dyadically, $r\le C h/\nu$. In units of fitted density
their centers $p/(\nu r)$ are separated by at least $S/(4n)$ and
the radii are bounded by $C S/(nh)$ where
$$
 S=n/(\nu Q^2)\gtrsim h^3 .
$$
Only $O(n/S)$ centers matter since $p\ge1$ and a relevant
denominator requires $\nu Q\gtrsim1$ (multiply the neighborhood
condition by $r$). For $S>n^{.69}$ the height cutoff and linearity
of $f$ put all such times in a deterministic set of relative length
$O(1/h+n^{.68}/S)$ per class. The union has vanishing length
fraction, hence tube time $o_P(h)$ by the deterministic-set
estimate in [tube estimates](tube-arithmetic.md).

For each remaining class put
$$
 A=C'\max(h^{5/2}n^{.005},S/h),\qquad L=\min(S,n^{.63}).
$$
Choose $C'$ large to make the variation in each neighborhood at
most $\epsilon A/n$. We have $A\gg U$, $A=O(n^{.561})$,
$d/\nu\gtrsim n^{.01}$ and
$d/h=O(n^{.01}h^4/n+n^{.38}/h^3)=o(1)$.
Also $A/L=O(n^{-.06})$ since $S\gtrsim h^3$.

## Counting the ends

Partition the $u$ axis into deterministic blocks of length $L$
(merge an end remainder). Call a block active if it meets the kept
tube. Throughout it $|N-P|\le C\sqrt L\log n$ with high probability,
simultaneously over classes. Indeed the centered Poisson oscillation
in the corresponding $y$ interval has this bound by a maximal
inequality and polynomial union, also after conditioning on total $n$.
The fitted drift costs $O(L n^{-.32})=o(\sqrt L)$ and $h=o(\sqrt L)$.
Thus by the global tube bound there are
$O_P(T^2\log n/\sqrt L)$ active blocks uniformly in the classes.

In an active block treat the at most two boundary bins separately.
The remaining complete bins have total height variation $O(L/n)$
by summing the adjacent merge inequality. Hence they meet only
$O(1)$ centers since $L\le S$. Each boundary bin also meets at
most one center. For each center the complete bins in its interval
are consecutive by monotonicity. Use the oscillation argument on
that run, or on the single full boundary bin. The latter has bounded
height since it meets the block, and is inside the retained span
because its endpoints cannot cross the span's knots. Consequently
outside the common exceptional set the portion to be charged is
covered by $O(1)$ intervals of length $2A$ in each active block,
restricted to their respective runs.

Each such portion has tube time at most $C h\sqrt A\log n/T^2$
simultaneously with high probability. Indeed in $u$ the fit there
is within $O(A^2/n)=o(h)$ of an affine function by the height
variation bound. For any fixed affine function and deterministic
interval of length $O(A)$, the occupation in $u$ within $2h$ of
the function by the Poisson count has $j$th moment at most
$j!(C h\sqrt A)^j$. Order the integration variables and use the
conditional Poisson mass bound $C h/\sqrt{\Delta u}$ for each hit
from the preceding variable, starting at the interval's left end.
This gives an exponential tail on that scale. Round interval ends
out to integers and intercept and slope to mesh $n^{-3}$ in
$[-Cn,Cn]$. These polynomially many choices and conditioning cost
only the displayed logarithm. Restricting to a run can only lower
the occupation.

Multiplication gives $O_P(h\sqrt{A/L}\log^2 n)$ per class with
a common tight factor. Even summed over $O(\log n)$ classes this
is $o_P(h)$. A positive fraction of the original tube therefore
passes the [chain test](tube-chain.md), proving the result.

Combining with [the four-thirds argument](grid-four-thirds.md)
gives the same order on every deterministic sequence
$n^{8/9}\le G=o(n^2)$ by splitting into subsequences. The proof
does not give equality of constants for the two fits.

## Extension down to the pilot range

The same conclusion holds on $n^{3/4}\le G<n^{8/9}$. This is useful
for the pilot since the oracle already had this range. Here
$n^{2/9}<h\le n^{1/4}$ and $\nu/h=h^4/n\le1$.

* In [tube estimates](tube-arithmetic.md) §§1–2 and the deterministic
  set part of §3 only $a=h/T\to0$ and $h\to\infty$ are needed.
  The comparator and crossing limit still use $T/G\to0$.
* In [the chain proof](tube-chain.md) §§1–3 fix $D=1/8$ and choose
  the neighborhood constant $C_0\ge32$ and the window multiplier
  $L$ sufficiently large ($L>64$). Now $\beta=D\nu/h\le1/8$, $\beta/v=O(1/h)$
  and $\mu\sim D\sqrt L\ge1$ with $L$ the window multiplier there.
  Thus D2 applies, including the two neighborhood inequalities.
  The estimates $h^3\le n$, $\nu=o(H)$, $h^2/T=o(h)$ and
  $T\log n=o(J)$ still hold. Use only the basic chain statement.
* For $S>n^{.69}$ the deterministic deletion is unchanged. If any
  smaller spacing occurs then $h^3\lesssim S\le n^{.69}$ forces
  $h=O(n^{.23})$. Thus $A=O(n^{.58})$,
  $A/L=O(n^{-.05})$ for the block length $L$ here, and
  $d/h=O(n^{.01}h^4/n+n^{.38}/h^3)=o(1)$.
  The frequency error in tube estimates §3 still vanishes because
  $n^{.01}(h/T)^{1/3}\log^4 n=o(1)$. All other estimates are
  unchanged. If there are no smaller spacings, the oscillation and
  active block steps can simply be omitted.

This joins the [earlier pilot range](grid-pilots.md) at $n^{3/4}$.

## Joining the bounds in probability and in mean

Precisely, assume $G/T\to\infty$ and $G/n^2\to0$, with the same
fixed $s$ and bandwidth constants as above. For either least count
there are fixed $c,C>0$ with
$$
 \Pr(m^-\ge cJ)\to1,\qquad cJ\le\mathbb E m^-\le CJ
 \quad\text{eventually}
$$
(decrease $c$ for the expectation). Hence $m^-\asymp_P J$.
Here is the lower join, where the additive $T\log n$ from the shell
estimate could exceed $J$.

For $G\le n^{3/4}$ use [grid pilots](grid-pilots.md) Theorem 2(a)
and Corollary 3 for the fixed-$c$ lower bound on paper. Take $g=f$
for the oracle. The Lean probability lower bound in
[PilotLower](../lean/PilotLower/Main.lean) allows $c$ to depend
on the tolerated failure probability. Theorem 2(b)'s $O_P(J)$
alone would not imply the expectation upper bound.

Instead use [PilotFine, pilot_upper_all](../lean/PilotFine/Main.lean)
with $E=1$, $T\le2^d\le2T$, constant $r=2s+1$, $R=r^2$ and all
step coefficients zero. For each allowed $n,G$ this gives a common
nonnegative majorant of expectation at most $CJ$ for the maximum
occupied count of every absolutely continuous pilot with
$|(g-f)'|\le r$ almost everywhere. This includes the oracle.
The quantifier over pilots is inside the full-probability event.

For deterministic bandwidth $b$ the mean reflected Gaussian pilot
is convolution with the even periodic extension of $f$, hence has
slope bounded by $s$. Write $Y_b(x,X_i)$ for one summand of the
derivative before averaging. Uniformly for $0<b\le1$, its absolute
bound is $C b^{-2}$, its second moment at most $C_f b^{-3}$ and
both its $x$ and $b$ derivatives are bounded by $C b^{-3}$.
Indeed each reflected image at distance $z$ contributes at most
$C b^{-2}e^{-z^2/(4b^2)}$ to the first bound and a further factor
$1/b$ for either derivative. The image sum of exponentials is
bounded and its integral over the sample location is $O(b)$ by
unfolding. This gives the second moment by boundedness of $f$.

On a mesh of spacing at most $n^{-2}$ including the ends of
$[0,1]\times[c n^{-1/4},C n^{-1/5}]$, Bernstein at deviation
$1/2$ and a union bound cost at most $C n^4\exp(-c' n^{1/4})$.
Interpolation costs $O(n^{-2}n^{3/4})$. Thus with this exception
all derivative fluctuations are at most one simultaneously. Use
the common majorant on success and charge at most $n$ on failure.
The dyadic CV exceptional event is treated by [truncation](linear-cv-grid.md).

For larger grids apply the previous sections, [four thirds](grid-four-thirds.md)
and the earlier bounds it links. Splitting any sequence among these
finitely many ranges preserves both limits with common constants.
This gives an upper bound in probability by Markov, without claiming
a fixed upper multiple with probability tending to one from that step.
### Direct check of the coarse join

One can also obtain the fixed-$c$ lower bound for $T\ll G\le n^{3/4}$
from the same argument without invoking the earlier pilot lower bound.
Now $n^{1/4}\le h=o(T)$, $q_b=H/\nu=n/h^3\to\infty$, and
$J/T=T/h\to\infty$. Use PS §2 with group size $\lceil\log^2 n\rceil$.
The polynomial derivative estimate still pays for the slope test.
Use [tube estimates](tube-arithmetic.md) §§1–2 only. They give
positive tube time of order $h$ in the retained spans. Encode these
**entire spans**, whose number is $O(T/\log^2 n)$, even if tube
time was first counted on a subset of them. The headers of the
runs in [the chain proof](tube-chain.md) §3 then cost $o(J)$ in
the logarithm. This matters for arbitrarily slowly growing $G/T$.

Use that proof's §§1–3 with every occupied height declared good.
Replace the arithmetic test by the following. Take $\beta=D\nu/h$
with $D\ge2$, and the same even $W\sim LH/\nu$. Now $\beta\ge2$,
$\beta/h=D h^3/n=o(1)$. For every site in the far half use **all**
integers in $(vi-\beta,vi)$, or $(vi,vi+\beta)$ from the right.
These are strict gains by (1) there for large fixed margins. There
are $\asymp\beta$ such integers per site. Each prescribed increment
is within $O(h)$ of its Poisson mean $\asymp H$, including the
rounding range. Thus the conditional expected number of hits is at
least $cW\beta/h\gtrsim1$. Given a hit, the chance of another hit
$r$ sites later is at most $C\beta/\sqrt{\nu r}$, summing to
$O(\beta\sqrt{W/\nu})=O(1)$. This is the same second moment bound.
The time deletions still cost $O(h^2/T)=o(h)$ and $O(m^- H/T^2)$.
The untouched halves, merge weights and level budget are unchanged,
and the Poisson conditioning cost is polynomial. This proves the
fixed-$c$ lower bound by the same survival argument.
