# Where the bins are: statement and plan for Lean

This is Proposition 8 of [bin-budget.md](../../notes/bin-budget.md), section 7.

## Statement

```lean
/-- Bins per unit of length near x, divided by n^{1/3}: (f'²/f)^(1/3) P'(t/f). -/
def binDens (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (deriv f x ^ 2 / f x)^(1/3:ℝ) * deriv priceP (t / f x)

/-- Lemma 3 with the formula for the derivative. -/
theorem priceG_hasDeriv (h : H1Density f) (ht : 0 < t) :
    HasDerivAt (priceG f) (∫ x in (0:ℝ)..1, binDens f t x) t

/-- At a positive maximizer t the total is l. -/
theorem binDens_total (h : H1Density f) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t) :
    ∫ x in (0:ℝ)..1, binDens f t x = l

/-- Proposition 8. -/
theorem bins_place (h : H1Density f) (ht : 0 < t)
    (hm : ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Sure f fun n X => ∀ B : Bins, FreePartition B →
      (B.card:ℝ) ≤ (l+δ) * (n:ℝ)^(1/3:ℝ) →
      (n:ℝ)^(2/3:ℝ) * histLoss f X B ≤ budgetG f l + δ →
      |((B.filter fun e => u ≤ e.1 ∧ e.1 < v).card : ℝ) -
        (n:ℝ)^(1/3:ℝ) * ∫ x in u..v, binDens f t x| ≤ ε * (n:ℝ)^(1/3:ℝ)
```

## Check against the note

* The note has `m = θ P'(t/f)` where f > 0 and 0 elsewhere. In Lean x/0 = 0 and 0^(1/3) = 0, so
  `binDens` is 0 where f = 0.
* `deriv priceP` is 0 at a corner of P. The corners matter only where f is one of countably many
  numbers, and there f' = 0 almost everywhere. So both sides agree almost everywhere.
* The note fixes l > 0 and a maximizer t > 0. A maximizer exists for l > 0 (`priceG_max`). That it is
  positive follows from (3), which is proved in the files Small*. So t > 0 is a hypothesis here. The
  condition l > 0 is not needed once t is given.
* δ is chosen before n, and the statement holds for all B at once, as in the note.

## Proof in Lean

The note uses the price t' = t ± η in the blocks inside [u,v] and then treats the two blocks at u and
v separately. In Lean it is shorter to give each bin the price of its left end:
τ(x) = t' on [u,v) and τ(x) = t elsewhere. Then the count on [u,v) is exact, and only a lower bound
for the priced loss is needed.

1. `priceD` at the price τ(x): integrals, and mesh values above them.
2. Block prices are infima of τ. A pinned block has the infimum of τ over the block. A block of the
   mesh has the infimum over a neighborhood of the block. So the comparison (`block_compareP`) holds
   with the price of each block. The limit of the block means is the one of `blockP_limit`, since τ
   is constant near almost every x.
3. Cutting and pasting with a price for each block (`pin_cut_block`), and concentration
   (`concentrate`). Together: Sure, for all B,
   n L(B) + Σ τ(e.1) ≥ n^{1/3} (∫ h_τ(x)(x) dx - ε).
4. The derivative of ∫_u^v h_t dx, as in `priceG_deriv`, and the count.
