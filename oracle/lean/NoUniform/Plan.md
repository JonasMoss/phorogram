# Plan: no rule is uniformly sharp on Lipschitz classes

The proof follows Proposition B of `oracle/notes/uniformity.md`, with
changes that remove Lemma 1 (local paths) and the exponential tails of Lemma 2.

## Changes to the paper proof

1. **Base density** 1 + b(x - 1/2) on [0,1]. All its slopes are b, so there is no zigzag, no K and
   no rho, and the constant c does not depend on L. Here
   b = min(L,1)/(1+24A) with an absolute A.
2. **The event is typical.** Let Z be centred with the base. For the sign + at j the mean of Z near
   x_j is the primitive of the bump. So "Z is close to the primitive of the bump" has probability at
   least 1/2 under the sign +. No Brownian motion is needed. The other sign is reached through the
   likelihood ratio.
3. **Fourth moments are enough.** The height A = y^3 of the bump is large. The event is
   |Z(u) - Phi_j(u)| <= (y^3 + y^2 |u|)/200 for all u. Its complement has probability of order y^-9
   by `window_pairs` on dyadic windows. Pieces of length up to y^2 stay one bin, longer ones are cut
   in the middle.
4. **One window at a time.** The partition is changed window by window from left to right. The
   partition before step j does not depend on the sign at j, so every step uses one window only.
5. **Everything is a pointwise inequality** in the sample, between products of densities. So the
   rule needs no measurability before the last integration. There a measurable majorant of its loss
   is enough.
6. **Bump** 6A u(1-u) on [0,1], minus the same on [1,2]. Its primitive is A(3u^2 - 2u^3).

Units: n b^2 l^3 = 1, where l is the unit of length. Losses are multiples of 1/n.

## Files

| File | Content | Lines |
|---|---|---|
| `Signs.lean` | average over signs: steps that win for one of two signs | 90 |
| `Ratio.lean` | the product density, the overlap of two product laws on an event | 165 |
| `Bump.lean` | the bump, its primitive, norms and integrals | 237 |
| `Family.lean` | the densities with signs, bounds, Lipschitz constant, primitives | 295 |
| `Tube.lean` | the tube around a point with probability at least 1/2 | 319 |
| `Pieces.lean` | new bins between two knots, one or two equal bins on a piece | 253 |
| `Site.lean` | the loss of the new bins in one window inside [lo,hi] | 288 |
| `Repair.lean` | the change of a partition in one window, on [lo,hi] and on [0,1] | 131 |
| `Event.lean` | the event at a bump, common mass of the two signs, oracle upper bound | 318 |
| `Main.lean` | the average, `no_uniform_lipschitz`, `no_uniform_mean` | 285 |

## State

Finished, no sorry. Constants: y from `exists_tube`, D = 400y+5, K = 1+24y^3, b = min(L,1)/K,
eta = b/2, l = (n b^2)^(-1/3), and c = y^6 q/(40 D (K^2+2)) with q = 1/(4(1+exp(96/5 y^6))). The
last one does not depend on L.
