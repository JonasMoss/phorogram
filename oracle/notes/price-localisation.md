# First-order localisation without the fixed-offset curve

This paper lemma supplies condition 1 in the
[optimal-price argument](critical-optimum.md). Assume its positive
piecewise-smooth model and the first-order results for that model.
Write $B=L+(5/3)\log L$, $P=B+2\log L$,
$T_j=\int_{\rm slopes} f^j/r$, $C=T_\gamma/2>0$ and
$A_j=\int_{\rm slopes}f^j/(3\sqrt{2\pi})>0$.
Put $W(\lambda)=\mathbb E W_\alpha(\widehat D_\lambda)/d$,
using the actual empirical penalty weight. The selector is
measurable and within one score unit. All arguments apply along
subsequences.

**Claim.** $R_n(P)\to C$. If $R_n(\lambda)\le R_n(P)+o(1)$
then $\lambda/L\to1$ and $\lambda-B\to+\infty$.

**Lean checkpoint.** [LocateFloor.attainment](../lean/Penalised/FastLocateFloor.lean)
now proves the last implication given $\lambda/L\to1$ and
$\limsup R_n(\lambda)\le C$. The reference upper bound and the
ratio conclusion remain open under the piecewise assumptions alone.

At $P$ the [long estimate](critical-long.md) gives $C+o(1)$
and [the rare contribution](critical-geometry.md) is $O(1/L)$.
For the ratio, pass to a subsequential limit $q\in[0,\infty]$.
The relevant first-order inputs are as follows.

* At $q\le1/2$ use [escape at half price](../PENALISED-UNIVERSAL-LEAN.md).
  For $1/2<q<1$ the [subcritical limit](../PENALISED-SUBCRITICAL-LEAN.md)
  is $C(s^2+2/s)$ with $s^3=2q-1$, strictly above $C$.
* For $1<q<\infty$ the [projection limit](../lean/Penalised/FastOptimal.lean)
  in probability is $C q^{2/3}$. For the truth-first Bregman
  loss the bin mean minimises integrated loss over all constant
  fits on that bin, including a uniformly mixed fit.

* For $q=\infty$ the [overprice result](../lean/Penalised/FastOverprice.lean)
  gives bin count $o_P(d)$ since population weights are bounded
  below. A slope interval of fixed length $a>0$ cut in $m$ pieces
  has squared projection error at least $c a^3/m^2$, by the
  pairwise variance identity, the slope lower bound and Jensen.
  The population Bregman projection gap is comparable by positivity.
  Thus the scaled loss diverges in probability. This last argument
  is important: a universal non-strict floor alone does not exclude
  overpricing.

All these bounds transfer to lower limits of expectations by
nonnegativity. The first-order Lean theorems use the additional
[packaged Model hypotheses](../PENALISED-SELECTION-LEAN.md#assumptions-in-lean).
Here they are invoked for the transformed piecewise model. An
end-to-end Lean implication from smoothness alone is still missing.

## Total weight when the ratio tends to one

For $\lambda/L\to1$, the good slope geometry of
[§§1–3](critical-geometry.md) still holds at every fixed length
tolerance. Here are the changes needed for possibly negative
$\lambda-L$. Coarse count control, the upper length test and the
four-bin merge require only $\lambda=(1+o(1))L$. In a run of
at most three small bins, each short's net gain is at most
$O(\log L+|\lambda-L|)=o(L)$. Thus a saving of order $L$
still rules out an intervening small long or consecutive shorts.
On an isolated short one still has $\lambda-O(1)\le Z_I^2\le
L+O(\log L)$. For a fixed block the common-spacing comparison
now gives $o(1)$ dispersion in local units, which suffices for
the $m\pm1$ comparison. No quantitative rate for adjacent
spacings at these prices is being asserted.


Tile at a fixed multiple of $h$ as in the geometry argument.
The expected count on failed tiles, flat pieces and end buffers
is $o(d)$, using §2 and counting straddlers once. On the global
event the heights are bounded and positive, so the same holds
for weights. Its complement costs arbitrarily small polynomial
tails. Long bins on good slopes have lengths within any fixed
tolerance of $hr$ in local units, and cover all but $o(1)$ of
the slope length in mean. Indeed the expected length of discarded
regions and their fixed enlargements vanishes and the total
length of good shorts is $O(L^{-6})$. Their long neighbours have
bounded local length. Integrating $f^\alpha/r$ over those longs
and sending the tolerance to zero gives $T_\alpha+o(1)$ in
normalised expected long weight. The mass discount costs $O(1/d)$
since all bin masses sum to at most one.

On each such long the population projection loss multiplied by
$d^2$ is $f(x_i)^\gamma(z_i^3/2+o(1))/d$, where
$z_i=|I_i|/(h r(x_i))$. This follows by Taylor expansion of the
slope with its uniform Hölder remainder. Thus these longs alone
contribute at least $C-o(1)$ in expectation as the tolerance
decreases. Each good short contributes at least $c/d$ by the
short loss calculation using $Z_I^2/L\to1$. Therefore a fit
with expected scaled risk at most $C+o(1)$ has $o(d)$ good
shorts in expectation. In particular
$$
 W(\lambda)=T_\alpha+o(1).
$$


## Comparison at a slowly diverging offset

For any deterministic $\rho\to0$, $\rho\ge L^{-1/4}$ eventually,
take $Q=B-2\log\rho$. The [rare mark formula](critical-geometry.md#4-from-the-tile-inequalities-to-the-expected-short-loss)
with $v=f^\alpha$ gives $A_\alpha\rho+o(\rho)$ for the
normalised expected weight of slope shorts. Replacing left-end
weights by empirical ones costs $o(\rho)$ since the uniform
height error is $o(1/L)$ and the mass discount costs $O(1/d)$.
By the [quantitative long count](critical-long.md#back-to-risk)
at evaluation exponent $\alpha$, the population left-end weight
of slope longs is
$$
 T_\alpha(L/Q)^{1/3}+O(L^{-1/3}\log L)=T_\alpha+o(\rho).
$$
To replace left-end by empirical weights, the additional variation
within long bins costs $O(1/d)$ by Lipschitz continuity and summing
the lengths. Thus $W(Q)\ge T_\alpha+(A_\alpha/2)\rho$ eventually.

Testing both fits against each other gives
$(Q-\lambda)(W(Q)-W(\lambda))\le2/d$. Hence whenever
$\lambda+1\le Q$ we have
$$
 T_\alpha+(A_\alpha/2)\rho\le W(\lambda)+2/d.
$$
Take $\rho=L^{-1/4}+\sqrt{|W(\lambda)+2/d-T_\alpha|}$,
which tends to zero. The inequality is impossible eventually,
since $|W(\lambda)+2/d-T_\alpha|\le\rho^2$. Thus
$\lambda-B>-2\log\rho-1\to\infty$.

The [Lean argument](../PENALISED-MARKED-LEAN.md) uses a qualitative
long-weight limit. Write $W=S_\alpha+(W-S_\alpha)$ for every comparison
fit. The second term converges to $T_\alpha$ along every price sequence
with ratio one. [LossProbe.localise](../lean/Penalised/FastLossProbe.lean)
chooses $\rho$ slowly enough to absorb its error as well as the
original weight error. [LocateMenu](../lean/Penalised/FastLocateMenu.lean)
supplies observable comparison fits. [LocatePower.iff_offset](../lean/Penalised/FastLocatePower.lean)
then gives the equivalence for every fixed evaluation power.
[LocateGap.uniform](../lean/Penalised/FastLocateGap.lean) rules out all
bounded-above offsets by a uniform positive risk gap near ratio one.
