# Homogeneous long-bin pressure and dilation

The [compact Wiener pool](#the-compact-wiener-pool) and its
[unit-increment limit](response-tubes.md#from-the-derivative-to-the-pressure)
are **Lean**. The [tilted block bounds](response-profile.md#tilted-brownian-blocks)
use the same pressure. The [direct empirical tests](response-profile.md#from-regular-tiles-to-the-proposed-price)
transfer the comparison to the histogram in [SlopeSumPriceProfile.test](../lean/Penalised/FastSlopeSumPriceProfile.lean).
No human has read these proofs.

## Model and finite horizons

Use reference spacing as length unit. For an interval $I$ of length
$z$ and midpoint $c_I$ put
$$
 B_I=z^3/2,\quad X_I=2\sqrt6\int_I(c_I-v)\,dW(v),\qquad
 Q_I=(\Delta_I W)^2/z .
$$
Use the continuous endpoint version by integration by parts. For
$T\ge1$ minimise the sum of $B_I+1-\tau X_I-\tau^2 Q_I$ over
partitions of $[0,T]$ with lengths in $[1/2,2]$. Let $F_T(\tau)$
be the expectation of this minimum divided by $T$. The optimiser
can see the entire path. The feasible set is a finite union of
compact sets and measurable near minima follow from countable dense
subsets. Exact minima admit a measurable choice by compact selection.

**Paper.** For $|\tau|\le1$ there is a constant $C$ such that
$$
 F(\tau)=\inf_{T\ge1}F_T(\tau),\qquad
 0\le F_T(\tau)-F(\tau)\le C/T .
$$
Indeed, $T F_T$ is subadditive by concatenation. Each unit cell
contains at most three starts and integration by parts bounds the
random terms by a constant times the oscillation and its square
on a triple enlargement. Thus the expected absolute cost is bounded
by $CT$ uniformly over selectors. Tiling a long horizon with copies
of a fixed one and a remainder in $[1,1+T)$ gives convergence to
the infimum. Conversely impose cuts every $T\ge10$ on a horizon
$mT$. Remove all bins intersecting the radius-one buffer of each
required cut and replace on either side by equal spacings, taking
the ceiling of the length as count. Each repaired side has length
between one and three. Thus the extra expected cost is at most
$Cm$ by the same oscillation bound, giving the rate after sending
$m$ to infinity. Bounded $T$ follows by increasing $C$.

Write $B,N,X,Q$ for expected sums of $B_I,1,X_I,Q_I$ per unit
length. The closure over all horizons and selectors is compact by
the preceding bounds. Minimising $B+N-\tau X-\tau^2Q$ on this set
gives $F$, uniformly Lipschitz and concave, with $F(0)=3/2$ by
the cubic identity. An active tuple gives a supergradient
$p=-X-2\tau Q$. The arguments also hold with a positive bounded
coefficient on $B$ bounded away from zero, with the value at zero
adjusted accordingly.

### The compact Wiener pool

**Lean.** Take any real $T\ge1$. A [rule](../lean/Penalised/FastWienerRule.lean)
is a measurable choice from a finite set of partitions of $[0,T]$
with real cuts and widths in $[1/2,2]$. It may use the whole path.
Take its expected $(B,N,X,Q)$ per unit length as defined above.
[WienerPool.pool](../lean/Penalised/FastWienerPool.lean) is the closure
of these tuples over all horizons, finite sets and rules. It is compact,
$B+N\ge3/2$ with equality attained, and $|B|,|X|,Q$ are bounded by
a common constant $K$ with $Q\ge0$.

Define $F(t)$ by minimising $B+N-tX-t^2Q$ on the pool. For $|t|\le1$,
[WienerContinuum.infimum](../lean/Penalised/FastWienerContinuum.lean)
identifies $F(t)$ with the greatest lower bound of the following
numbers $y$. On some horizon $T\ge1$ there is an integrable random
variable $Y$ on Wiener space with $\mathbb E Y\le Ty$ such that
for every path some legal real-cut partition has cost at most $Y$.
The partition in this comparison need not be a measurable function
of the path. This formulation avoids assuming existence of a
measurable optimiser.

**Finite blocks (Lean).** For every real $n\ge4$, $|t|\le1$ and
$\epsilon>0$, [WienerHorizon.both](../lean/Penalised/FastWienerHorizon.lean)
gives integrable lower and upper comparisons $A,B'$ on Wiener space.
On every path $A$ lies below the cost of every real-cut competitor
and some such competitor costs at most $B'$. They satisfy
$$
 n(F(t)-\epsilon)\le\mathbb E A,\qquad
 \mathbb E B'\le n(F(t)+\epsilon)+C_{\rm cut},
 \qquad C_{\rm cut}=1800(1+6\,\mathbb E\sup_{0\le u\le1}|W(u)-W(0)|^2).
$$

**Proof idea.** Assign a bin starting at $x$ to slot $\lfloor2x\rfloor$.
No two bins use the same slot. The [local bound](../lean/Penalised/FastWienerEdge.lean)
on the sum of absolute contributions of one bin uses just the
oscillation from the left endpoint of a deterministic window of length
three. Squaring and [summing over slots](../lean/Penalised/FastWienerReserve.lean)
gives an integrable common bound with mean at most $KT$, even for
path-dependent cuts. This proves boundedness before taking the closure.

To insert a cut at $u$ with at least four units available on either side,
retain the partition up to the start of the bin containing $u-1$ and
from the end of the bin containing $u+1$. Fill each side of the gap
with two equal bins. The [extra cost](../lean/Penalised/FastWienerRepair.lean)
is bounded by a random variable of mean $C_{\rm cut}$ depending only
on the path on $[u-3,u+3]$. [Repeated splitting and concatenation](../lean/Penalised/FastWienerLimit.lean)
compare arbitrary real horizons. Every integrable lower comparison on
a block of length $T\ge4$ has mean at most $TF(t)+C_{\rm cut}$.
Conversely a sequence of long blocks admits lower comparisons with
mean per length tending to $F(t)$ by [rounding on a fine grid](response-tubes.md#from-the-derivative-to-the-pressure).
Repeating any proposed upper comparison against these blocks proves
the greatest lower bound assertion.

For a fixed real horizon the infimum of the costs over all legal cuts
is [upper semicontinuous in the path](../lean/Penalised/FastWienerHorizon.lean).
Every strict sublevel set is a union of the open sublevel sets for
individual partitions. The common bound gives integrability. The
infimum itself is a lower comparison, and adding $n\epsilon$ gives an
upper comparison. Applying the two preceding bounds to these choices
proves the finite-block claim without selecting an optimiser.

## Noise on near minimisers

As $\tau\to0$, every tuple within $o(1)$ of $F(\tau)$ satisfies
$N\to1$, $Q\to1$, $X\to0$. Indeed the expected sum per unit length
of $(z-1)^2$ tends to zero since
$B_I+1-3z/2=(z-1)^2(z+2)/2$. This gives $N\to1$ by Cauchy–Schwarz.
It suffices to consider diverging horizons by approximation and
independent concatenation, which preserves the tuple.

For $X_I$ and $Q_I-1$ split the horizon into deterministic tiles of
fixed integer length $k\ge10$, dropping straddlers at expected cost
$O(1/k)$ per unit length by the oscillation bound. Ignore the last
partial tile at vanishing cost. In a uniformly sampled full tile
the expected sum of squared deviations of contained lengths tends
to zero. Thus the contained chain approaches a unit grid starting
at the first contained endpoint, uniformly in probability for fixed
$k$. Its initial offset is at most two and the count differs from
$k$ by at most six with probability tending to one. Extend the
motion a bounded distance when needed. The endpoint continuity
and integrable oscillation bound on this fixed enlargement allow
replacement by that grid in mean, with at most $O(1)$ expected
loss at the ends from using exactly $k$ intervals. This last bound
uses only oscillations within a fixed distance of the two ends.

Uniformly over initial phases in $[0,2]$ the expected supremum of
the absolute regular-grid average tends to zero as $k\to\infty$.
For a fixed finite phase mesh this follows by the variance bound
$O(1/k)$ for each phase. Between mesh points use the average of the
single-interval moduli of continuity over translates by at most the
mesh size, each on a fixed enlargement. Its expectation tends to zero
by dominated convergence uniformly in $k$. This proves the claims
without conditioning on the optimiser's phase.

In particular if the noise-square coefficient is changed from
$\tau^2$ to $q\to0$, the minimum changes by
$\tau^2-q+o(|\tau^2-q|)$, uniformly as $T\to\infty$ and $\tau\to0$.
Indeed the two minimisers are both near minima for the original
problem by boundedness of $Q$ and the finite-horizon estimate.
Test each at the other coefficient to squeeze the difference.
The error is zero when the coefficients coincide.

## Dilation and the observable

For a tuple minimising $F(\tau)$ one has as $\tau\downarrow0$
$$
 2B-N-\tau X/2+\tau^2Q=O(e^{-c/\tau^2}).
$$
Here is why fixed length bounds cause only this small error.
For bounds $[1/4,4]$ and $[1/2,2]$ the two limiting pressures
differ by $O(e^{-c/\tau^2})$. Group the wider class's selected
intervals in consecutive blocks with total length in $[K,2K+8]$
by stopping at $K$ and merging the last remainder. Work on horizons
above $2K$. If a block has any length outside $[1/2,2]$, its
deterministic excess above $3/2$ times length is at least $1/4$.
Replace it by equal intervals with count nearest its length, of
deterministic excess $O(1/K)$. Fix $K$ sufficiently large. This
reduces cost unless the Brownian oscillation on the block exceeds
$c_K/\tau$ since the number of terms is bounded by a constant
depending only on $K$. Charge a possible positive cost increase
to the unit cell of the block start using oscillation on its
deterministic $2K+10$ enlargement. Reflection and tail integration
give $O(e^{-c/\tau^2})$ per cell even for selected blocks.
This comparison works also with any intermediate bounds containing
$[3/4,5/4]$, reducing the deterministic gap constant if needed.

Under dilation by $d$ the attainable tuples transform as
$(d^2B,N/d,\sqrt d X,Q/d)$ by running the original rule on
$d^{-1/2}W(d\cdot)$ and dilating its cuts. Arbitrarily large
horizons can be used by concatenation. For $d$ close to one
the dilated tuple is admissible in the wider class. Consequently
its cost cannot go below the original minimum by more than the
exponential error. Taylor expansion at one from both sides with
step the square root of the error proves the displayed identity,
decreasing $c$ as necessary. For an $\epsilon$-near minimiser
one adds $O(\sqrt\epsilon)$.

Put $t=(\lambda/L)^{1/3}$ and $\tau=\lambda^{-1/2}$. In physical
units minimise $B+(\lambda/L)N-L^{-1/2}X-L^{-1}Q$ on the closed
tuple set with spacings in $[t/2,2t]$ and evaluate $B+L^{-1}Q$.
Dilation by $t$ identifies its minimum with $t^2F(\tau)$.
For any corresponding normalised optimiser the physical risk is
$$
 H_L(\lambda)=t^2(B+\tau^2Q)
 =t^2[F(\tau)/3-\tau p/2]+O(e^{-c/\tau^2}),\quad
 p=-X-2\tau Q.                                                   \tag{1}
$$
This follows by eliminating $N$ with the dilation identity. In
particular the sampling term cancels algebraically. With fixed
physical bounds $[1/2,2]$ use the pressure with normalised bounds
$[1/(2t),2/t]$ instead. Its value differs exponentially little
from $F$ near $t=1$, so the resulting $p$ is an exponentially
accurate supporting slope for $F$ locally by the comparison above.

## Response away from a small exceptional set

For $\lambda/L\to1$, $s=o(L)$, equation (1) implies
$$
 L[H_L(\lambda+s)-H_L(\lambda)]
 =s/3-\tfrac12 L t^2\tau[p(\lambda+s)-p(\lambda)]+o(1+|s|).
$$
Indeed $F(\tau)=3/2+O(\tau)$, $p$ is bounded and the change in
$\tau$ is $O(|s|L^{-3/2})$. Supporting slopes are nondecreasing
in price since $\tau$ decreases. Thus for positive shifts this
gives an upper bound of $s/3+o(1+|s|)$ and for negative shifts
a lower bound of the same form, for the scaled physical bounds.

For either convention on physical bounds, take the centre
$\lambda=P(L)$ from the [price window argument](response-window.md).
At either price the approximate slopes are bracketed by exact slopes
at prices shifted by $\pm1$ up to exponentially small errors, by
comparing secants in $\tau$ of length comparable to $L^{-3/2}$.
Thus the [sparse exceptional set lemma](response-curvature.md)
gives, outside its deterministic exceptional set,
$$
 L[H_L(\lambda+s)-H_L(\lambda)]=s/3+o(1+|s|).
$$
That lemma also explains why concavity alone cannot extend this to
every prescribed sequence.
