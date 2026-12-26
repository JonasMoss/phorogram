module
public import Penalised.ProfileLimit
public import Penalised.ClockDrift
import Mathlib.Tactic

/-! Dominated convergence with an extra error vanishing in L¹. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem integral_limit_error {μ : Measure ℝ} {F E : ℕ → ℝ → ℝ} {g b : ℝ → ℝ}
    (hg : Integrable g μ) (hb : Integrable b μ) (hn : ∀ y, 0 ≤ b y)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (g y)))
    (hint : ∀ᶠ n in atTop, Integrable (F n) μ ∧ Integrable (E n) μ ∧
      ∀ y, 0 ≤ E n y ∧ |F n y| ≤ b y + E n y)
    (he : Tendsto (fun n => ∫ y, E n y ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, F n y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) := by
  let d := fun n y => min |F n y - g y| (b y + |g y|)
  have hd : ∀ᶠ n in atTop, Integrable (d n) μ := by
    filter_upwards [hint] with n h
    apply (hb.add hg.abs).mono
    · exact ((h.1.sub hg).abs.aemeasurable.min (hb.add hg.abs).aemeasurable).aestronglyMeasurable
    filter_upwards with y
    change ‖d n y‖ ≤ ‖b y + |g y|‖
    have := hn y
    rw [Real.norm_of_nonneg (show 0 ≤ d n y by unfold d; positivity),Real.norm_of_nonneg (by positivity)]
    exact min_le_right _ _
  have ht : Tendsto (fun n => ∫ y, d n y ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun y => b y + |g y|)
      (hd.mono fun _ h => h.aestronglyMeasurable) _ (hb.add hg.abs)
    · filter_upwards [hlim] with y hy
      have h := (hy.sub_const (g y)).abs.min (tendsto_const_nhds (x := b y + |g y|))
      simpa [d,min_eq_left (add_nonneg (hn y) (abs_nonneg (g y)))] using h
    · filter_upwards with n
      filter_upwards with y
      have := hn y
      rw [Real.norm_of_nonneg (show 0 ≤ d n y by unfold d; positivity)]
      exact min_le_right _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (by simpa using ht.add he)
  filter_upwards [hint,hd] with n h hdi
  dsimp
  rw [← integral_sub h.1 hg, ← integral_add hdi h.2.1]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (h.1.sub hg).norm (hdi.add h.2.1) ?_)
  intro y
  change ‖F n y - g y‖ ≤ d n y + E n y
  rw [Real.norm_eq_abs]
  unfold d
  rcases h.2.2 y with ⟨h₁,h₂⟩
  rw [← sub_le_iff_le_add]
  exact le_min (by linarith) (by linarith [abs_sub (F n y) (g y)])

end OracleCount.Penalised.Local
