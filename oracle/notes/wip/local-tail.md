# S7 (Lemmas 7 and 8 of almost-sure-lean.md), state of work

**Proved** (built with lake, no sorry; axioms not printed yet)
* `IsState.extend` in `lean/AlmostSure/LocalExtend.lean`: a state on [a,b), 2v ≤ a, b+2v ≤ 1, extends to a free partition B that keeps its bins. Every other bin is at least v long and is (a+v, left), (right, b-v), or at most 3v long with e.1 ≤ a or b ≤ e.2. It uses `exists_regular` (`Regular.lean`, author of S1 to S5).
* Input from S6: `thin_majorant_tail` in `lean/AlmostSure/MomentMajorant.lean`.

**Unfinished.** Target: `price_tail`, exact statement in the contract of the S1 to S5 author, section S7 (|val at price 0 - val at price η/T| ≤ C blockBound for all J, `Sure`). No file below exists yet.
1. `LocalDensity.lean`, `exists_local`: Dens f g, f ≤ M on [0,1], 0 < ℓ ≤ 1/4, Mℓ ≤ 1/4, 0 ≤ a, a+ℓ ≤ 1. Then there is Dens F G with F ≤ M+4; F(1/2+y) = f(a+y) on [0,ℓ]; F ≥ 1/4 min(1, dist/(ℓ/4)) on both sides of the block; ∫|G| ≤ ∫|g| + 2(M+4); G² ≤ (g² moved to the block) + (4(M+4)/ℓ)². A draft was written but never saved or compiled.
2. `LocalLaw.lean`: the maps x to x on [a,a+ℓ), else a-1, and x to x-1/2+a on [1/2,1/2+ℓ), else a-1, send densLaw f and densLaw F to one law. Then the same for iidLaw.
3. `LocalTail.lean`: for F, occupied bins of every state ≤ V + 24T(cost + C(qTℓ + T∫g²)), with q = n^{1/75}.
4. `LocalPrice.lean`: Lemma 8 and `price_tail`.

**Next step.** Write 1. Put F = f(a-1/2+clamp) + P₁(γ-f a) + P₂(γ-f(a+ℓ)), where clamp is the nearest point of [1/2,1/2+ℓ] and P₁, P₂ are clamped linear functions. Then F = (1-P)f(clamp) + γP with P = P₁+P₂, and γ = (1-Q)/∫P with Q = ∫(1-P)f(clamp).

**Plan for 3 and 4**
* W is the ϱ-neighbourhood of the block, ϱ = 3√(ℓ/T), with 144 ≤ ℓT. `prim_lower` (`FewMoving.lean`) gives `Near`. Take A = 1 and r = 300 in the tail bound.
* Each occupied bin has an up-crossing (`bin_exists_up`, SharpCount), so no completion is needed.
* Lemma 8 without ε: tm ≤ tU + 24ηc for every state, so |Y| ≤ tU + 24ηW⁰, with t = η/T.

**Traps**
* `paste` bounds the total cost only. That is too large here, since the outer bins cost T^{1+ϖ}. Use the loss on W only.
* U_J is not known to be measurable. Transfer the event |Y_J| ≤ R + 2W⁰_J, measurable by `val_measurable` (S3). Apply `val_zero_le` and `reg_prob` afterwards under f, since the regular event sees points outside the block.
* `SharpCount.Near` needs its full name. `binCost_le` takes `Continuous f`, and `freeCost_le` reads n * ((r-l)² * ∫g²).
