# Pinned block values: exact statements

Items 10 to 13 of section 6 of `oracle/notes/threshold.md`. All are proved. Import `Threshold.PinCut` for everything. The chain is PinVal, PinPaste, PinClip, PinCut.

Context in all files:

```lean
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount AlmostSure
variable {f : ℝ → ℝ} {t : ℝ} {n : ℕ}
```

The price per bin is `t` (θ in the note). The blocks are those of `oracle_near`: `ends n J` for `J < blockNum n`. The value uses `ext f`, as `val` does in `oracle_near`. The loss in `pin_paste` and `pin_cut` is `histLoss f X B` with `f` itself.

## Definitions (`Threshold/PinVal.lean`)

```lean
/-- The pinned value of [a,b): the least cost of a partition with the price t for each bin. -/
def pinVal (f : ℝ → ℝ) (n : ℕ) (t a b : ℝ) (w : Batch) : ℝ :=
  ⨅ P : {P : Bins // PartOn a b P}, ∑ e ∈ P.1, (binCost f n w e + t)

/-- The pinned value of the block J at sample size n. -/
def pinBlock (f : ℝ → ℝ) (t : ℝ) (n J : ℕ) (w : Batch) : ℝ :=
  pinVal (ext f) n t (ends n J) (ends n (J+1)) w
```

## Steps 1 to 3 (`Threshold/PinVal.lean`)

```lean
theorem pinBlock_measurable (h : H1Density f) (ht : 0 ≤ t) : ∀ᶠ n in atTop, ∀ J < blockNum n,
    Measurable[AlmostSure.regionField (ends n J) (ends n (J+1))] (pinBlock f t n J)

theorem pinBlock_sure (h : H1Density f) (ht : 0 ≤ t) : Sure f fun n X => ∀ J < blockNum n,
    |pinBlock f t n J (draw n X)| ≤ (4+t) * AlmostSure.blockBound f n J

/-- Step 3, directly from `concentrate`. -/
theorem pin_concentrate (h : H1Density f) (ht : 0 ≤ t) : ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε →
    Sure f fun n X => |∑ J ∈ Finset.range (blockNum n), pinBlock f t n J (draw n X) - c n| ≤
      ε * (n:ℝ)^(1/3:ℝ)
```

## Step 5 (`Threshold/PinPaste.lean`)

```lean
theorem pin_paste (h : H1Density f) (t : ℝ) (hn : 0 < n) (X : Fin n → ℝ) {m : ℝ}
    (hm : ∀ B : Bins, FreePartition B → m ≤ n * histLoss f X B + t * B.card) :
    m ≤ ∑ J ∈ Finset.range (blockNum n), pinBlock f t n J (draw n X)
```

## Step 6 (`Threshold/PinCut.lean`)

```lean
theorem pin_cut (h : H1Density f) (ht : 0 ≤ t) : ∃ r : ℕ → ℝ,
    Tendsto (fun n : ℕ => r n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, RegSample f n (draw n X) → ∀ B : Bins, FreePartition B →
      ∑ J ∈ Finset.range (blockNum n), pinBlock f t n J (draw n X) ≤
        n * histLoss f X B + t * B.card + r n
```

`RegSample f n (draw n X)` is `Sure` by `reg_sample h` (`AlmostSure/OracleLoss.lean`).

`SharpCount.Mesh.pin_cut` is another theorem. Inside `namespace OracleCount.Threshold` the short name means this one. Elsewhere write `Threshold.pin_cut`.

## Changes

None. The proved statements are the ones above, word for word.

## Objections

