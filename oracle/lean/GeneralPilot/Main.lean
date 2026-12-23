module

public import GeneralPilot.Excess
public import GeneralPilot.Rule
public import GeneralPilot.Pilot

/-! # Any accurate estimate gives a good histogram

First integration of the tracks. Start from any estimate q satisfying (R), possibly computed from
the same sample. Project it onto linear splines with about n^{1/3} cells and fit the histogram to
the projection. The fit has the risk of the oracle up to o(n^{-2/3}), all near fits have O(n^{2/3})
occupied bins, and the projection satisfies (P') and (D). No sharp constant is used. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
variable {f : ℝ → ℝ}

/-- **Condition (P').** (R) gives ‖g_n - f‖ = o(n^{-1/3}) in probability. -/
theorem PilotRisk.prob {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : PilotRisk f g) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | ε ≤ (n:ℝ)^(1/3:ℝ) * √(sqDist (g n X) f)}) atTop (𝓝 0) := by
  have h1 := hg.lim.div_const (ε^2)
  rw [zero_div] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ h1
  filter_upwards [hg.int, eventually_ge_atTop 1] with n hi hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have e : ((n:ℝ)^(1/3:ℝ))^2 = (n:ℝ)^(2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun X => sqDist_nonneg (g n X) f) hi (ε^2 / (n:ℝ)^(2/3:ℝ))
  have hs : {X | ε ≤ (n:ℝ)^(1/3:ℝ) * √(sqDist (g n X) f)} =
      {X | ε^2 / (n:ℝ)^(2/3:ℝ) ≤ sqDist (g n X) f} := by
    ext X
    have h0 := sqDist_nonneg (g n X) f
    simp only [mem_ofPred_eq]
    rw [div_le_iff₀ (by positivity), ← abs_of_pos hε,
      ← abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ) * √(sqDist (g n X) f)),
      ← sq_le_sq, mul_pow, Real.sq_sqrt h0, e, mul_comm, sq_abs]
  rw [hs, le_div_iff₀ (by positivity)]
  have h2 : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
  calc _ = (n:ℝ)^(2/3:ℝ) * (ε^2 / (n:ℝ)^(2/3:ℝ) * (sampleLaw f n).real
        {X | ε^2 / (n:ℝ)^(2/3:ℝ) ≤ sqDist (g n X) f}) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm h2.le

/-- What holds without the sharp constants, for a pilot g and tolerances τ: conditions (R), (P')
and (D), a common bound for the counts of all near fits, vanishing excess risk for every near fit
with measurable loss, and a near fit chosen by a measurable rule. -/
structure FitsWell (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (τ : ℕ → ℝ) : Prop where
  risk : PilotRisk f g
  prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (sampleLaw f n).real
    {X | ε ≤ (n:ℝ)^(1/3:ℝ) * √(sqDist (g n X) f)}) atTop (𝓝 0)
  slope : SlopeClose f g
  count : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ,
    Integrable V (sampleLaw f n) ∧ (∫ X, V X ∂sampleLaw f n) ≤ C * (n:ℝ)^(2/3:ℝ) ∧
    ∀ᵐ X ∂sampleLaw f n, ∀ B, PilotNear (g n X) X B (τ n) → (occupied X B : ℝ) ≤ V X
  excess : ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ n, ∀ᵐ X ∂sampleLaw f n, PilotNear (g n X) X (B n X) (τ n)) →
    (∀ n, AEStronglyMeasurable (fun X => histLoss f X (B n X)) (sampleLaw f n)) →
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0)
  rule : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, ∀ n, CountableRule (B n) ∧
    (∀ X, PilotNear (g n X) X (B n X) (τ n)) ∧ Measurable (fun X => histLoss f X (B n X)) ∧
    Measurable fun X => (occupied X (B n X) : ℝ)

/-- (R), (D) and continuous paths are enough. -/
theorem fitsWell (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : PilotRisk f g)
    (hs : SlopeClose f g) (hc : ∀ n X, Continuous (g n X)) {τ : ℕ → ℝ} (h0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) : FitsWell f g τ where
  risk := hg
  prob _ hε := hg.prob hε
  slope := hs
  count := compact_count_upper h hg (fun n => (h0 n).le) hτ
  excess _ hB hm := compact_excess h hg (fun n => (h0 n).le) hτ hB hm
  rule := by
    choose B h1 h2 _ h4 h5 using fun n => exists_rule (hg.l2 n) (hc n) (h0 n)
    exact ⟨B, fun n => ⟨h2 n, h1 n, h4 n f h, h5 n⟩⟩

/-- **Any accurate estimate becomes a good pilot after one projection.** -/
theorem projected_fitsWell (h : H1Density f) {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hq : PilotRisk f q) {τ : ℕ → ℝ} (h0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    FitsWell f (fun n X => hatProj (grid n) (q n X)) τ :=
  have hp := projected_pilot h hq
  fitsWell h hp.1 hp.2 (fun n X => (hq.l2 n).hatProj_cont _ X) h0 hτ

end OracleCount.GeneralPilot
