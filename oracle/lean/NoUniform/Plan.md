# Plan: no rule is uniformly sharp on Lipschitz classes

Estimate: about 1300 lines. The proof follows Proposition B of `oracle/notes/uniformity.md`, with
changes that remove Lemma 1 (local paths) and the exponential tails of Lemma 2.

## Changes to the paper proof

1. **Base density** 1 + b(x - 1/2) on [0,1]. All its slopes are b, so there is no zigzag, no K and
   no rho, and the constant c does not depend on L. Here b is about min(L,1)/A with an absolute A.
2. **The event is typical.** Let Z be centred with the base. For the sign + at j the mean of Z near
   x_j is the primitive of the bump. So "Z is close to the primitive of the bump" has probability at
   least 1/2 under the sign +. No Brownian motion is needed. The other sign is reached through the
   likelihood ratio.
3. **Second moments are enough.** The height A = y^3 of the bump is large. The event is
   |Z(u) - Phi_j(u)| <= (y^3 + y^2 |u|)/200 for all u. Its complement has probability of order y^-9
   by `window_pairs` on dyadic windows. Pieces of length up to y^2 stay one bin, longer ones are cut
   in the middle.
4. **One window at a time.** The partition is changed window by window from left to right. The
   partition before step j does not depend on the sign at j, so every step uses one window only.
5. **Everything is a pointwise inequality** in the sample, between products of densities. So the rule
   needs no measurability before the last integration. There a measurable majorant of its loss is
   enough.
6. **Bump** 6A u(1-u) on [0,1], minus the same on [1,2]. Its primitive is A(3u^2 - 2u^3).

Units: n b^2 l^3 = 1, where l is the unit of length. Losses are multiples of 1/n.

## Files

| File | Content | Lines |
|---|---|---|
| `Signs.lean` | average over signs: steps that win for one of two signs | 90 |
| `Ratio.lean` | the product density, the overlap of two product laws on an event | 150 |
| `Bump.lean` | the bump, its primitive, norms, the densities f_s, Lipschitz bound | 280 |
| `Tube.lean` | the tube around a point with probability at least 1/2 | 220 |
| `Repair.lean` | the change of a partition in one window | 330 |
| `Main.lean` | upper bound for the oracle, points, sum, final statement | 250 |

## State and next steps (WIP)

- Done, no sorry: Signs, Ratio, Bump, Family (split off from Bump), Tube, Repair.
- `Event.lean` is WIP: statements with sorry and proof sketches, never compiled. It also holds the
  target `no_uniform_lipschitz`, which can move to `Main.lean`.
- Not needed: Lemma 1, the exponential tails of Lemma 2, zigzags, Egorov. The event is typical under
  the sign +, y is large, and the partition is repaired window by window.
- Next: `copy`, `typical_of_tube`, `window_of_typical`, `likely`, `oracle_fam`, `average`.
- Then the target: y = y₀ of `exists_tube`, D = 400y+5, b = min(L,1)/(1+24y³), η = b/2 (`fam_one`),
  l = (n b²)^(-1/3), M = ⌊1/(D l)⌋ ≥ 1/(2Dl), H j = union over σ with σ j = true of the sets of
  `exists_tube`. Transfer a.e. to unitVol by `ae_withDensity_iff` (the densities are positive).
- By contradiction: a bad majorant G_σ for every σ, g σ = (G_σ).toReal, then `average` and
  `oracle_fam`. With q = 1/(4(1+exp(96/5·y⁶))), K₀ = (1+24y³)²+2: c = y⁶q/(40·D·K₀).
- 0 < oracle risk: `Uniform.oracle_lower` with Γ = 1; integrability: `GeneralPilot.oracle_risk`.
- Then: axiom check, corollaries for a measurable or integrable loss, update the file table above.
