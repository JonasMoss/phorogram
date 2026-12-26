# Review of the comparison of long bins

**Verdict.** I accept [constant bridge](../notes/constant-bridge.md)
conditional on the cited paper inputs, especially [LC](../notes/limit-constants.md)
Lemmas 2–5 and 9 and its identification of $\kappa$.
This is an independent AI reading. I did not formally verify those
inputs. The comparison only concerns the long tails. The identity at
zero threshold remains open.

## Borel model

The nearest-end argument uses the longer distance at least $k/2>A/2$,
so the margin $2/(zA)$ suffices on both ends. Its relative size
$2h/D^2$ tends to zero. Different qualifying edges give different
elementary gaps, and two gaps longer than $A$ force an interior
split if combined. Thus the expected squeeze works even for fixed
endpoints. The tie convention for existence of the filtered reward
is understood as least count first, with remaining choices local to
the forced cycles.

## Uniform affine test

The coarser skeleton argument is sound. In the proof one can take a
deterministic affine net with endpoints parameterized on $I$. On
each fixed coarse tiling block, LC Lemma 3(b) controls the fine sum
by a fixed coarse sum uniformly over affine functions of small energy.
The latter sum is Lipschitz in the level with a constant depending
on the fixed number of cells. This justifies continuity even when the
tiling changes with mesh. The zero-line martingale variance bound uses
the integral of $p_s(x)$ times $O(\sqrt v)$, uniformly bounded by
$O(\sqrt v)$ on a unit block. Positive local time on an interior
hit follows by strong Markov and immediate accumulation of local
time for Brownian motion started at zero.

Only the net lines and abundance events based on skeleton values
are needed for midpoint trials. The preceding Brownian hit event
need not be skeleton measurable. Bound the probability of a hit with
insufficient skeleton trials separately from failure on abundant
skeletons. Each latter failure has exponent at least a constant
times $\min(v^{-1/2},\tau^{5/2}/u)$, enough for the polynomial net.
For joint measurability in LC Lemma 2 one can express the event as a
strict bound on the maximum over the compact pair of line endpoint
values of the minimum distance at the finite list of mesh times.
The list changes on finitely many pieces of the window-start interval.

## Windows and limits

A split at distances $l,r$ has extra cost
$(1/l+1/r)\Delta^2-lr(l+r)/4$ for deviation $\Delta$ from the chord.
Thus (3) implies a strict improvement if the larger window has no knot.
The centered upper and lower block statistics multiplied by
$\sqrt\tau$ satisfy both LC Lemma 2 bounds. Positivity of either
uncentered statistic requires a visit to a bounded strip, and
conditional means decay Gaussianly. The proof uses the subdivision
argument of LC Lemma 4 directly, which is important since a window
statistic of a selected optimizer is not intrinsically a local
functional of an arbitrary curve. The sandwich holds pathwise on
each block, and the crude bound by zero blocks plus the occupation
sum provides the required fourth moments for all subdivision depths.

The convolution mass is $4\int_0^\infty\Phi(-x)\,dx=2\sqrt{2/\pi}$.
The capped length functional is concave with the right derivative
counting strict exceedances even at mesh atoms. Taking the secants
therefore halves the coefficient. In §5 the endpoint-strip estimate
also covers misaligned cells by singling out the nearest sample on
each side before integrating the inverse square root envelope.
Hölder jointly over probability and candidate intervals allows the
expected energy comparator in place of a deterministic cutoff.
Restriction to the central fraction costs a bounded change of measure
in Lemma 9. I find no blocking gap.
