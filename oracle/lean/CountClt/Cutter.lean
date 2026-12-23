module

public import CountClt.Splits
public import CountClt.Guards

/-! # Blocks that have a cut with positive probability

The interface between the shape of the path in one block (Lemmas 3 and 4 of
`oracle/notes/clt-lean.md`) and the localization (Lemma 5 and section 6). `HasCutter f` is the
statement of Lemma 4: `block_cut` proves it, and `run_prob`, `defect_variance` and `variance_upper`
use it. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- Lengths between b and 2b, in units of n^{-1/3}. -/
def IsBlock (n : ℕ) (b c d : ℝ) : Prop :=
  0 ≤ c ∧ d ≤ 1 ∧ b ≤ (n:ℝ)^(1/3:ℝ)*(d - c) ∧ (n:ℝ)^(1/3:ℝ)*(d - c) ≤ 2*b

/-- An event G and a position τ for each block. Both use the data in the block only. With the guard,
τ is a cut. It lies in the middle half of the block. So τ is one cut for all configurations that
have the same data in the block, if both have the guard. -/
structure Cutter (f : ℝ → ℝ) (b B p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch)
    (τ : ℕ → ℝ → ℝ → Batch → ℝ) (n : ℕ) : Prop where
  event : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d)
  likely : ∀ c d, IsBlock n b c d → p ≤ (poissonSample (densLaw f) n).real (G n c d)
  own : ∀ c d, IsBlock n b c d → ∀ w w' : Batch,
    (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) → τ n c d w' = τ n c d w
  middle : ∀ c d, IsBlock n b c d → ∀ w ∈ G n c d,
    (3*c + d)/4 ≤ τ n c d w ∧ τ n c d w ≤ (c + 3*d)/4
  cut : ∀ c d, IsBlock n b c d → ∀ w ∈ G n c d, Guard f n B c d w → Splits f n w c d (τ n c d w)

/-- **Lemma 4 as a statement.** For each height B of the guards there are a block length b and a
probability p, such that blocks have cuts for all large n. -/
def HasCutter (f : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ (b p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch) (τ : ℕ → ℝ → ℝ → Batch → ℝ),
    0 < b ∧ 0 < p ∧ ∀ᶠ n : ℕ in atTop, Cutter f b B p G τ n

end OracleCount.CLT
