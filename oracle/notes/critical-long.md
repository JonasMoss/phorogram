# Long-bin risk and the response of the selected spacings

Research proof draft under the [optimum hypotheses](critical-optimum.md).
Use $h=1/d$, $l=\log L$, $u=hL^{-6}$ and
$\lambda\ge L$, $\lambda/L\to1$. Write $t=(\lambda/L)^{1/3}$,
$R=L^{-1/3}l$. All estimates below are sequential, including along
subsequences. The noise calculation uses only the simultaneous
bounds and local geometry of [the geometry draft](critical-geometry.md),
without the rare scan asymptotic.

## Result

Sum over actual selected long bins wholly on a slope. At their left
end $x_i$ (physical coordinate, with the one-sided slope of that piece) put $w_i=f(x_i)^\gamma$, $z_i=|I_i|/(hr(x_i))$. Define
$$
 N=\frac1d\mathbb E\sum_i w_i,\qquad
 D=\frac1d\mathbb E\sum_i w_i(z_i-1)^2(z_i+2)/2 .
$$
With $T=\int_{\rm slopes} f^\gamma/r$, $C=T/2$, we obtain
$$
 \boxed{H_n(\lambda)=3T/2-N+D+T/L+o(1/L)},                         \tag{1}
$$
$$
 \frac1d\mathbb E\sum_i w_i(z_i-t)^2(z_i+2t)=O(R^2),\qquad
 H_n(\lambda)=Ct^2+O(R).                                         \tag{2}
$$
In particular the sampling variance of the selected longs cancels
in the desired increment, even at bounded offsets. The remaining
question is the response of the corrected count $N-D$.


## Exceptional regions

Use §1–3 of the geometry draft. The same proofs of the bounds,
isolation and fixed upper and lower lengths work throughout this
price range. They only need $\lambda/L\to1$ and the upper bound
$Z^2-\lambda\le O(l)$ on shorts. Use the global good event there
throughout. Its complement costs less than any required inverse
power of $n$ by increasing the confidence exponent.

Here are details to handle large bins when $L$ grows slowly.
In units $h$, for each deterministic point on a slope the probability
on the good event of a covering bin extending along that slope by
more than $k$ on either side is at most $4e^{-c k^3 L}$ for
$k\ge k_0$ large. Indeed inside the indicated segment choose two
adjacent deterministic chunks of length $kh/4$ with buffers at both
ends. Their population averages differ by at least $c kh$. Unless
one empirical average misses by a fixed small multiple of $kh$,
splitting off both gains order $k^3L$, contradicting near optimality.
Use Bernstein on the two counts. This works also inward from a
piece endpoint. Hence all fixed moments of the slope intersection
length in local units at a fixed point are bounded on the good event.

Consequently, still on the global good event, for a random union of discarded slope tiles of expected
length $v$, the expected sum of $(|I_i|/h)^j/d$ over slope bins
contained there is $O(\sqrt v)$ for $j=1,2,3$, by integrating the
$(j-1)$st power over covered points and Cauchy–Schwarz. Bins
straddling a junction cost $O(1/d)$ in scaled projection loss:
except with exponentially small probability no bin covers an
entire slope, and a bin crossing a flat has squared projection
error bounded by a constant times the sum of cubes of the two
sloping end lengths, by comparison to the flat value. The same
bound holds across a slope-to-slope junction by Lipschitz continuity.
Their noise costs $O(\log n/(dL))=o(1/L)$ by the global scan.

For noise on flats, tile at $hL^3$. Use (1)–(2) of the geometry
draft for contained bins and edge bins up to this length. The
expected sum of $Z^2$ is $O((1+d/L^3)L)$ there. For longer bins
group by dyadic length $s\ge hL^3$. The sum at that scale has
expectation $O(1/s)$: each deterministic grid cell of size $s$
hosts at most two starts, and the squared standardised supremum
has bounded expectation by the interval coupling and reflection
on its triple enlargement (including the Gaussian endpoint).
Thus flats contribute $o(1/L)$ in scaled long loss.


Tile the slopes at $hL^2$, retaining full tiles with a sufficiently
large fixed multiple of this length available on both sides inside
the slope. Require the geometry and the estimates below throughout
the enlarged tile. Failure per tile costs $O(L^{-12})$ by taking
arbitrary polynomial confidence and union bounding over $O(L^2)$
unit tiles. Omitted and failed tiles have expected total length
$O(hL^2+L^{-12})$. Subdivide them into $h$-tiles, requiring $O(dv+d/L^2)$ tiles in expectation for discarded length of mean $v$. Apply the
same count and noise bounds as above, charging edge bins once
and using the dyadic estimate for lengths beyond $hL^3$. Combined
with the moment argument this costs $o(1/L)$ in scaled risk,
normalised count and cubic sums. Bins touching a retained good tile
have bounded local length and at most two cross its edges. These
edge longs cost $O(L^{-2})$ in those quantities, using the local
long noise cap. Thus work with complete longs within each good tile.
Their internal shorts are isolated. These shorts number at most $O(L^2)$
and remove at most $O(L^{-4})$ local length per tile.

## A uniform comparison to translated regular grids

Freeze $f_0,a=|f'_0|/\sqrt{f_0},r$ at tile left. Use local length
units $h$, put $q=rt$, and use a standard motion $W$ there.
For a local interval $I=[x,x+s]$ define
$$
 X(I)=\int_I (x+s/2-v)\,dW(v),\qquad
 Y(I)=\frac{(W(x+s)-W(x))^2}{s}-1 .
$$
The first integral has a continuous endpoint version by integration
by parts. We give a bound uniform over arbitrary selected chains of
$m\asymp L^2$ contiguous intervals of lengths $s_i$ bounded above
and below by fixed positive constants in the tile. Write
$E=m^{-1}\sum(s_i-q)^2$. With failure $O(L^{-12})$,
$$
 \left|\frac1m\sum X(I_i)\right|\le
 C\sqrt l(m^{-1/2}+l E^{1/4})+O(L^{-3}),                          \tag{3}
$$
and the same holds for $Y$ with $\sqrt l$ replaced by $l$.

For a regular chain of $k\le C L^2$ intervals of length $q$
starting at $v$, write $B_k(v)$ for either sum. Uniformly over
all such chains and their translates within the enlargement,
$$
 |B_k(v)|\le C b\sqrt k,\qquad
 |B_k(v)-B_k(v')|\le C b\sqrt{k\min(1,|v-v'|)}+L^{-4}
$$
with $b=\sqrt l$ or $l$ respectively. For $X$ the kernel difference
has squared norm $O(k\min(1,|v-v'|))$ by splitting at the jumps.
For $Y$ pair corresponding increments. At small shifts each
difference of squares has second moment $O(|v-v'|)$ by Gaussian
moments and terms at distance two or more are independent.
Use the triangle inequality in $L^2$ for larger shifts on the
two whole sums. Gaussian tails or the degree-two Gaussian
hypercontractive bound $\|Q\|_p\le(p-1)\|Q\|_2$ for centred second
chaos give the display on a grid of step $L^{-24}$ by a polynomial
union bound. Extend by reflection and the Brownian modulus over
mesh intervals, costing $O(k L^{-12}l)$, absorbed by $L^{-4}$.
Identically for a single interval changing length by $\Delta$
in a fixed compact positive range the cost is
$C b\sqrt{|\Delta|}+L^{-4}$.


Now split the index range recursively into nearly equal halves.
At each node approximate by the regular chain starting at its
actual left endpoint. Upon splitting, only the right child shifts.
At node size $k$ the shift is at most $k\sqrt{E_{\rm node}}$
by Cauchy–Schwarz. The cost is thus at most
$C b k E_{\rm node}^{1/4}+L^{-4}$. Sum at each depth by concavity
with weights $k/m$. There are $O(l)$ depths. At the leaves change
the actual lengths by the single-interval bound and sum once more
by concavity. This proves (3) without conditioning on a chosen grid.

## Score comparison

In the empirical coupling use probability-time Brownian motion
locally, rescaled by $\sqrt{h f_0}$ and with slope sign absorbed.
One can write its local increments as integrals of
$\sqrt{f/f_0}$ against $W$ by deterministic time change. Freezing
this factor on an enlarged tile costs $O(hL^C)$ in path supremum
at polynomial confidence by reflection. The bridge endpoint
correction is $O(\sqrt h L^C)$ there using an $O(\sqrt l)$
Gaussian cap for this local event. KMT costs
$O(\log n/\sqrt{nh})$ in these units. All three errors, even
multiplied by any fixed polynomial in $L$, are $o(1)$.
In particular this use of KMT concerns only macroscopic increments.

Compare the complete longs and intervening shorts to any regular
partition on their span with lengths bounded above and away from
zero in local units. After removing common terms, dividing by
$f_0^\alpha$, and collapsing internal shorts into their preceding
longs, the selected score is bounded above by
$$
 \sum_i\{-La^2s_i^3/12-\lambda+2a\sqrt L\, X(I_i)
                       +Y(I_i)+1\}+O(ml).                         \tag{4}
$$
For the unmarked comparator use the same expression with a
two-sided error. Here $I_i$ are the collapsed intervals.
To see this, subtract the affine tangent at $f_0$. On each actual
long the residual before penalty is, up to $o(1)$,
$$
 [a\sqrt L\,s_i(x_i+s_i/2)+\Delta W_i]^2/s_i
$$
using local left coordinates $x_i$. Hölder trend remainders,
cubic errors and penalty errors are bounded by fixed polynomials
in $L$ times a positive power of $h$, plus the preceding coupling
errors. Extending across one short changes the deterministic
square by $O(L L^4 L^{-6})$ and the cross term by
$O(\sqrt L L^2 L^{-3}\sqrt l)$ by reflection over mesh intervals
of size $L^{-6}$. For an actual short its standardised trend is
$O(\sqrt L L^2 L^{-3})$, hence the residual less penalty is at
most $O(l)$ by the local cap, uniform height bound and
$\lambda\ge L$. Finally subtract the common integrals of
$a^2L v^2\,dv$ and $2a\sqrt L v\,dW$ on the full span. This gives (4).


Take the nearest integer to span divided by $q$ for the comparator
count. Its lengths differ from $q$ by $O(1/m)$. For either chain
subtract the common linear length cost using
$$
 La^2s^3/12+\lambda
 = La^2[3q^2s+(s-q)^2(s+2q)]/12 .
$$
Since $q$ is bounded away from zero, (3), (4), the local $O(l)$
bound on each noise square and one-unit near optimality give
$$
 E\le C\left[m^{-2}+l/L+
 \sqrt{l/L}\{m^{-1/2}+l(E^{1/4}+m^{-1/2})\}\right].
$$
This implies $E=O(L^{-2/3}l^2)=O(R^2)$ by absorption. Returning
to (3) for $Y$ gives a mean $o(1)$ uniformly on good tiles.
Replacing collapsed lengths by actual ones changes this mean
by $o(1)$ by the modulus bound. Thus the empirical $Z_i^2$
average is $1+o(1)$ by the same long coupling.

## Back to risk

The good tiles give the first assertion in (2) by freezing $r$
and undoing collapse. The errors outside them are $o(1/L)$ by
the exceptional estimates. Also
$$
 d^{-1}\mathbb E\sum_i w_i z_i=T+o(1/L)
$$
by integrating $f^\gamma/r$ on each bin. On good tiles the
oscillation is $O((hL^2)^\eta)$ for a Hölder exponent
$0<\eta\le1$, and the missing short length fraction is
$O(L^{-6})$. Use the same discarded-region bounds and the
junction length estimate for the rest. Cauchy–Schwarz now gives
$N=T/t+O(R)$ since the normalised expected count is bounded.

On each good long the integrated loss times $n$ is
$$
 w_i(Lz_i^3/2+ Z_i^2)+o(1)
$$
by linearising the density and using orthogonality about its
bin average. The loss Taylor coefficient varies by $O(h)$ on
these bins, the deterministic projection remainder costs
$O(Lh^\eta)$ and KL smoothing changes the standardised noise
by $O(\sqrt{h/n})$. The coefficient of the cubic follows from
$a^2r^3=6$. Freeze the noise weights per tile and use (3) to
obtain normalised expected weighted noise $N+o(1)=T+o(1)$.
Since $d^2/n=1/(dL)$, this proves
$$
 H_n=\frac1d\mathbb E\sum_i w_i z_i^3/2+T/L+o(1/L).
$$
Expanding the cubic around 1 proves (1). Expanding around $t$
gives $3t^2T/2-t^3N+O(R^2)+T/L+o(1/L)$, proving (2).

## Consequences for the optimum

Put $P=L+(11/3)l$ and $b=T/3$. For $s=o(L)$ with
$s/(L^{2/3}l)\to+\infty$, (2) gives
$$
 L[H_n(P+s)-H_n(P)] = bs+o(s)
$$
by the mean value theorem. For general offsets (1) gives the following
equivalent target for an increment with linear-scale remainder,
with $J=N-D$. This is stronger than the long estimate in the
[revised argmin theorem](critical-optimum.md) for negative diverging offsets.
$$
 L[J(P)-J(P+s)]=bs+o(1+|s|).
$$
The [Lean checks](../lean/Penalised/FastLongResponse.lean) cover
the deterministic cubic identity, weighted count and per-depth inequalities,
absorption and this equivalence given (1). The probabilistic
bounds here are paper arguments.

Assume first-order localisation and the
[short contribution draft](critical-geometry.md). Every sequence
within $o(1/L)$ of optimal scaled risk must then satisfy
$$
 L+\tfrac73 l-2\log l-O(1)\ \le\ \lambda\
 \le\ P+O(L^{2/3}l).
$$
Indeed, on the upper side the preceding positive increment
dominates $S_n(P)=O(1/L)$ if the displayed order is exceeded
along a subsequence. Below $P$, localisation gives
$x=\lambda-L-\tfrac53 l\to\infty$. The profile difference is
$O(l/L)$ and the possible long-bin improvement is $O(R)$ by (2).
Thus $A e^{-x/2}(1+o(1))=O(R)$, giving the lower endpoint.
The window still contains offsets much larger than constants.
In particular $D=O(R^2)$ at bounded offsets does not by itself
imply $D(P+s)-D(P)=o(1/L)$.
