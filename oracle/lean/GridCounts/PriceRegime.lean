module
public import GridCounts.PriceClose
public import GridCounts.RatioOne
import Mathlib.Tactic

/-! # Normalization for the larger polynomial grid range

For oracle/notes/ratio-one-general.md §1, Theorem 2. The power
assumption implies (1.2)'s logarithmic bound as well as the upper
grid condition on the lower tail of the oracle count.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}
  {a : ℝ} {L : ℝ≥0} {G : ℕ → ℕ}

theorem price_sample_regime
    (hg : Tendsto (fun n => (G n:ℝ)/cubeTime n) atTop atTop) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, (G n:ℝ) ≤ (n:ℝ)^a) :
    SampleRegime cubeTime (fun n => G n) := by
  have hu : ∀ᶠ n in atTop, 0 ≤ (G n:ℝ) ∧ (G n:ℝ) ≤ (n:ℝ)^a :=
    hG.mono fun _ h => ⟨Nat.cast_nonneg _,h⟩
  apply log_grid_regime (by norm_num : (1:ℝ) ≤ 11/10) hg
  simpa only [cubeTime,mul_div_assoc] using
    (osc_grid_scale hu (q := 11/10) (by norm_num) (by linarith) (by linarith)).2.1

theorem ratio_of_spread (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : Tendsto (fun n => (G n:ℝ)/cubeTime n) atTop atTop)
    (ha : a < 7/11) (hG : ∀ᶠ n : ℕ in atTop, (G n:ℝ) ≤ (n:ℝ)^a)
    (hs : PriceSpread f (fun n => G n)) :
    RatioOne f (fun n => kernelPilot (b n)) G := by
  have hr := price_sample_regime hg ha hG
  apply (price_count_close hf hp hl hb hr ha hG hs).ratioOne_of_upper
    (smooth_h1_density hf fun x hx => (hp x hx).le) hp hne hr
  filter_upwards [hG,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hn h
  exact hn.trans (rpow_le_rpow_of_exponent_le h (by linarith))

end OracleCount.GridCone
