module
public import RegularSecond.Pilot.Selection

/-! # From regret to the realized gain of every minimizer -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot

variable {f : ℝ → ℝ} {R γ Φ : ℕ → ℝ} {g : Family}

/-- The integer oracle's realized gain tracks Φ. -/
def Tracks (f : ℝ → ℝ) (R γ Φ : ℕ → ℝ) :=
  ∀ ε > (0:ℝ), Likely f fun n X => |(R n - leastLoss f X) / γ n - Φ n| ≤ ε

theorem tracks_of_mean (hf : WeakDensity f)
    (hi : ∀ n : ℕ, 0 < n → Integrable (leastLoss (n := n) f) (sampleLaw f n))
    (hl : Tendsto (fun n : ℕ =>
      ∫ X, |(R n - leastLoss f X) / γ n - Φ n| ∂sampleLaw f n) atTop (𝓝 0)) :
    Tracks f R γ Φ := by
  intro ε he
  refine likely_of_bounds fun η hη => ?_
  filter_upwards [hl.eventually_le_const (mul_pos he hη),eventually_gt_atTop 0] with n hn hn0
  have := hf.isProbability_sample n
  let U (X : Fin n → ℝ) := |(R n - leastLoss f X) / γ n - Φ n|
  have hi' : Integrable U (sampleLaw f n) :=
    ((((integrable_const _).sub (hi n hn0)).div_const _).sub (integrable_const _)).abs
  have h := mul_meas_ge_le_integral_of_nonneg
    (show ∀ᵐ X ∂sampleLaw f n, 0 ≤ U X from .of_forall fun _ => abs_nonneg _) hi' ε
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_) (le_of_mul_le_mul_left
    (h.trans hn) he))
  exact fun _ hX => le_of_not_ge hX

theorem Tracks.one (ht : Tracks f R γ Φ) (h : Tendsto Φ atTop (𝓝 1)) :
    Tracks f R γ (fun _ => 1) := by
  intro ε he
  refine (ht _ (half_pos he)).mono ?_
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos he)] with n hn X hx
  rw [Real.dist_eq] at hn
  exact (abs_sub_le _ (Φ n) _).trans (by linarith)

theorem full_gain (hg : SmallRegret f γ g) (hγ : ∀ᶠ n in atTop, 0 < γ n)
    (ht : Tracks f R γ (fun _ => 1)) : FullGain f R γ g := by
  intro ε he
  refine ((hg _ (half_pos he)).and (ht _ (half_pos he))).mono ?_
  filter_upwards [hγ,menu_pos] with n h0 hm X hx p hp
  have h1 := hx.1 p hp
  have h2 : leastLoss f X ≤ lossAt f p X := least_le _ (hm _ hp.1) _
  obtain ⟨h3,h4⟩ := abs_le.mp hx.2
  rw [le_sub_iff_add_le,le_div_iff₀ h0] at h3
  rw [sub_le_iff_le_add,div_le_iff₀ h0] at h4
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ h0,sub_le_iff_le_add,div_le_iff₀ h0]
  constructor <;> linarith [mul_pos he h0]

end OracleCount.RegularSecond.Pilot
