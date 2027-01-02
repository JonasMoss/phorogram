module
public import GridCounts.TiePilotReflected
public import KernelSlope.OscRates
import Mathlib.Tactic

/-! # Fifth-root bandwidth in the near-tie comparison

For oracle/notes/ratio-one-general.md, §§1 and 5, Step 3a.
On the polynomial grid range of Theorem 1 both scaled errors
follow from the reflected pilot estimates.
-/

open MeasureTheory Set Filter Real
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0}
  {b G : ℕ → ℝ} {a ζ R : ℝ}

theorem tie_fifth_rates (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : SampleRegime cubeTime G) (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a) (hz : 0 < ζ) (hR : 0 < R) :
    Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5) * (log (n:ℝ)/cubeTime n))
      atTop (𝓝 0) ∧ TieOscillation f b G ζ R := by
  have hG' : ∀ᶠ n in atTop, 0 ≤ G n ∧ G n ≤ (n:ℝ)^a :=
    (hg.size.and hG).mono fun _ h => ⟨h.1.le,h.2⟩
  constructor
  · simpa only [cubeTime,mul_div_assoc] using
      (osc_grid_scale hG' (q := 17/5) (by norm_num) (by linarith) (by linarith)).2.1
  intro η hη δ hδ
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 8
  filter_upwards [reflected_rates_one hf hp hl hb ha hG' hz hR hη,
    ht.eventually (gt_mem_nhds hδ)] with n hn hδ'
  obtain ⟨_,V,hV,hpV,h⟩ := hn
  exact ⟨V,hV,hpV.trans (le_of_lt hδ'),fun X hX => (h X hX).2⟩

theorem tie_pilot_fifth (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : SampleRegime cubeTime G) (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a) (hz : 0 < ζ) (hR : 0 < R) :
    ∃ D ≥ (0:ℝ), ∃ ω : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ ω n) ∧
      Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5)*ω n) atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ {x l r : ℝ} {χ : ℝ → ℝ},
        x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ → ζ ≤ l → l ≤ r → r ≤ 1-ζ →
        x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n →
        TieSlopes f n l r x D (ω n) δ (kernelPilot (b n)) (cutSlope χ (b n) x) := by
  obtain ⟨hu,ho⟩ := tie_fifth_rates hf hp hl hb hg ha hG hz hR
  exact tie_pilot_reflected hf hp hb.bandwidth.1 hb.log_small hb.bandwidth.2 hg hu hz hR ho

end OracleCount.GridCone
