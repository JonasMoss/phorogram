# Expected endpoint counts at critical prices

## What is proved

[EndpointPrice.fixed](lean/Penalised/FastEndpointPrice.lean) gives the
coefficient in the expected number of selected short bins on a single
closed slope at the proposed price. The count includes the actual fitted
bins, even on exceptional samples. The theorem does not establish
optimality of that price.

Use the [fast-width regime](lean/Penalised/FastScanSampleRate.lean)
$L=2\log(n^{-1/3}/w)\to\infty$, $nw/(\log n)^3\to\infty$,
$nh^3=L$, $d=1/h$. The sample is iid from a positive density with
the global bounds and regularity in [the raw count comparison](PENALISED-RAW-LEAN.md).
Fix $\alpha\ge0$. At the given deterministic price the empirical fit
is a one-unit near maximiser almost surely. We assume a jointly Borel
bin membership graph up to a null set of samples, as in
[EventMeas.Observable](lean/Penalised/FastEventMeas.lean).

Take a [smooth slope](lean/Penalised/FastRawSmooth.lean) $J=[p,q]$.
The interior derivative extends to a Hölder continuous function $F$
on $J$ with $0<s\le |F|\le T$. Write $r=(6f/F^2)^{1/3}$.
For a nonnegative continuous weight $v$ on $J$ and bin $I=[l_I,t_I)$
define the random counts
$$
 N_n(v)=\sum_{I:\,|I|>h/L^6,\ t_I\in J,\ t_I<1}v(t_I),\qquad
 P_n(v)=\sum_{I:\,|I|\le h/L^6,\ l_I\in J}v(l_I).
$$
Each count uses the indicated endpoint, so a bin can cross a piece
boundary. The following conclusions hold along subsequences.

1. For every price with $\lambda/L\to1$ from either side,
   [EndpointLimit.uniform and mean](lean/Penalised/FastEndpointLimit.lean)
   prove
   $$
   \mathbb E\left|hN_n(v)-\int_J v/r\right|\to0,\qquad
   h\mathbb E N_n(v)\to\int_J v/r .
   $$
   The absolute error bound holds eventually for every observable
   one-unit fit, with the tolerance chosen before the fit.
2. At $\lambda=L+\frac53\log L+x$, where $x\to\infty$ and $x=o(L)$,
   [EndpointShort.mean](lean/Penalised/FastEndpointShort.lean) proves
   $$
   h\mathbb E P_n(v)=e^{-x/2}A_J(v)+o(e^{-x/2}+1/L),\qquad
   A_J(v)=\int_J\frac{v}{3\sqrt{2\pi}}.
   $$
   This gives a relative-scale estimate for $x\le 2\log L+O(1)$ and
   $h\mathbb E P_n(v)=o(1/L)$ if $x-2\log L\to+\infty$.
3. At $\lambda=L+\frac{11}3\log L+t$, with $t=o(L)$ and
   $2\log L+t\to\infty$, [EndpointPrice.weighted and power](lean/Penalised/FastEndpointPrice.lean)
   give
   $$
   \frac{hL\mathbb E P_n(v)-e^{-t/2} A_J(v)}{1+e^{-t/2}}\to0.
   $$
   In particular if $t\to t_0$ then for $v=f^\gamma$ the scaled
   expected count $hL\mathbb E P_n(f^\gamma)$ tends to
   $e^{-t_0/2}A_J(f^\gamma)$. This is a statement about weights at
   selected endpoints. The realized divergence also depends on
   the empirical height and the within-bin variation of the truth.

## Proof outline

* [EndpointWindow](lean/Penalised/FastEndpointWindow.lean) derives
  spacing around the local target with probability of failure at most
  $C/L^6$ per eligible tile. [EndpointGrid](lean/Penalised/FastEndpointGrid.lean)
  covers the slope by closed clipped tiles including both endpoints.
  Only a bounded number of boundary tiles are discarded.
* [EndpointCharge](lean/Penalised/FastEndpointCharge.lean) bounds the
  error in replacing the integral over one regular long bin by $h$
  times its endpoint weight. A short bin has negligible length.
  [EndpointSum](lean/Penalised/FastEndpointSum.lean) charges each bin
  meeting any successful tile at most once. For other bins,
  [EndpointCover](lean/Penalised/FastEndpointCover.lean) bounds their
  integral on the slope by the total length of failed tiles times a
  weight bound. [EndpointMean](lean/Penalised/FastEndpointMean.lean)
  uses the sparse-tile expectation estimate on both collections.
* [RawLaw.uniform](lean/Penalised/FastRawLaw.lean) supplies the two
  comparisons with interface weights padded by $\varepsilon$.
  [EndpointSqueeze](lean/Penalised/FastEndpointSqueeze.lean) cancels
  $r/(3\sqrt{2\pi})$ against $1/r$ in the limiting integral and
  lets the weight and scan tolerances go to zero. The additive error
  is retained when the expected short count is very small.

## Remaining work on the optimal penalty

[MarkedBase](lean/Penalised/FastMarkedBase.lean) defines the short-bin
loss and its scaled expectation with raw heights for positive powers
and a $1/n$ uniform mixture for twice forward KL. This module contains
definitions only. The next proof should compare that loss with the
weighted counts above on good bins, then control the exceptions using
the count and squared-noise estimates in [ShapeSparse](lean/Penalised/FastShapeSparse.lean).
This requires measurability and integrability for the restricted loss,
including a polynomial bound on the global exception. Combine the
finite pieces with a single assignment of junctions and bound the
flat contribution separately.

The [optimal-price argument](notes/critical-optimum.md) still needs
coarse price localisation and the long-bin risk response at nearby
prices, especially bounded offsets. A first-order limit of the long
endpoint count does not control that difference to order $1/L$.
The conditional argmin theorem therefore remains conditional.

## Reproduction

Run the following from the project root.

    lake build Penalised
    lake env lean oracle/lean/PenalisedEndpointAudit.lean

The endpoint audit prints dependencies for 44 results. The checked
dependencies were propext, Classical.choice and Quot.sound.
