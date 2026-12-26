# Review of the middle grid argument

**Verdict.** I accept [grid middle](../notes/grid-middle.md),
[tube arithmetic](../notes/tube-arithmetic.md), and
[tube drift](../notes/tube-drift.md) conditional on the cited inputs.
This is an AI reading of the paper arguments. I wrote
[tube chain](../notes/tube-chain.md), so I take its reduction as
an input here. I did not independently referee that reduction, the
four-thirds argument, or the underlying crossing limit in this review.

## Supplying tube time

The shrinking radius is legitimate. The fixed-radius statement of MC
Theorem 2 alone would be insufficient, but MC Corollary 4 on each
fixed-depth leaf gives the stated error, with the ratio of jump size
to radius still $1/h$. The dyadic truncation needs no uniform rate at
growing depth. At depth $j$, disjoint parents of selected leaves have
energy greater than one, giving $O_\Lambda(T)$ leaves. At length $b$
the fourth moments on all $O(T/b)$ candidates pay for arbitrary
selection by Hölder at cost $O_\Lambda(T b^{1/4})$ after multiplication
by $\sqrt b$. At the last high-energy leaves of length comparable to
$a^2$, total time divided by $a$ is at most $O_\Lambda(Ta)$, negligible
relative to $T$. Continuing the count estimate to $\varepsilon^2$
is required, as done there. The same argument stopped at $\varepsilon^2$
gives a tight common upper bound on normalized tube mass at every
radius between $\varepsilon$ and one, by the simultaneous tube lemma
and the trivial bound when the radius exceeds the square root of the
leaf length.

The random deletion of bounded enlargements of $o_P(T)$ cells costs
a vanishing fraction by the same tail estimate and Hölder at every
fixed depth. In particular $T^{-1}n^{.64}=o(T)$, and $n^{.63}=o(n/T)$
in spatial count units allows the extra margins. PS's common knots
preserve the cumulative counts on the retained spans. Grid law Lemma 1
is applicable to the union of the deterministic sets before selection.
For the increment test, the upper exponential estimate of tolerance
Lemma 2 indeed needs only an upper bound on the conditional probability.
The normalized frequency error vanishes since
$n^{.01}a^{1/3}\log^4 n\le C n^{.01-1/27}\log^4 n$.
All transfers of candidate envelopes from Poisson to binomial use
bounded likelihood ratios on individual short deterministic intervals.

## From an oscillation to a forbidden site

The event used here is an upward fluctuation of $N-y$ by time $U/2$
and a subsequent downward one by time $U$, both relative to the start.
The second is allowed before $U/2$. Brownian motion takes both signs
arbitrarily close to zero, so it visits a strictly positive value and
then a strictly negative one before time $1/2$ almost surely. The
strict inequalities and $h/\sqrt U\to0$ give the required probability
by the invariance principle. This is a single test for all arithmetic
classes. The two values of $P-N$ are separated by at least order $h$
in $u$ because all its jumps are down and its upward speed is bounded.
Thus the first and last grid sites used in the argument are ordered.
Even a site containing many observations does not allow an upward
jump larger than $C\nu$. This is enough since $d/\nu\to\infty$.

For the replacement, $Q_0-P$ is controlled by $\Delta A$ even if the
outer knots are arbitrarily far away. The slope differs from its
initial or final value only over the length $A$ at the inner end of
each side. The triangular perturbation has signed area $-zL/2$.
The derivative of the target contributes the negative term with the
factor $1/n$, and monotonicity gives total variation $\Delta$ in the
cross term against the old height. Dividing by $zL/n$ leaves a bound
that is strictly negative by choosing $\lambda$ first, then $\epsilon$.
The new middle value is the empirical count. All comparisons keep the
same target even for a pilot selected using the data.

## Coverage and endpoint checks

For relevant reduced fractions $p/r$, $p\ge1$ forces $\nu Q\gtrsim1$,
so $n/S=\nu Q^2$ absorbs the additive one in counting centers.
For $S>n^{.69}$ the widened deterministic union is negligible even
after summing $O(\log n)$ classes. For the remaining classes,
$S\gtrsim h^3$ gives $U/A=O(n^{.005}h^{-1/2})$ and
$A/S=O(n^{.005}h^{-1/2}+1/h)$. Also
$A=O(n^{5/9+.005}+n^{.69-.135})=O(n^{.561})$. This verifies
$A/L=O(n^{-.06})$ for both definitions of $L$, and
$d/h=O(n^{.01-1/9}+n^{.38-.405})=o(1)$. The cutoff drift over an
active block is $O(n^{-.32}\sqrt L)=o(1)$ relative to $\sqrt L$,
and the enlarged tube radius stays below one after scaling by $T$.

The complete-bin height variation estimate uses only adjacencies
inside the block. Boundary bins can be very long, but they each have
constant height and are inside the retained span because its ends are
original knots. They may each be treated as their own full run. Thus
every relevant kept point belongs to a run covered by the replacement
argument, up to irrelevant endpoint conventions for Lebesgue measure.
The random intervals of length $2A$ can be clipped to their runs
before using the uniform affine occupation bound. Enlarging a clipped
interval for the deterministic mesh test does not require extending
the fit, only its affine approximant. The ordered Poisson mass
calculation and polynomial union over slopes, intercepts, endpoints
and classes give the asserted common logarithmic loss. Multiplication
by the active block bound and summation over classes costs
$O_P(h n^{-.03}\log^3 n)=o_P(h)$. The surviving tube therefore meets
the chain test with a fixed positive constant throughout the claimed
range.
