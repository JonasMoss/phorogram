module
public import PriceSides.AboveMean
public import Penalised.FastFlatExample
import Mathlib.Tactic

/-! **The loss at the price qL with q > 1**, for samples. With L = 2 log(n^{-1/3}/w) the scaled mean loss tends to
q^(2/3) times its limit just above L. The noise is of smaller order, and the bins are longer than the best ones by the
factor q^(1/3). With `price_jump` this gives the limit at every fixed multiple of L except q = 1. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real MeasureTheory Set Filter Topology Penalised Penalised.Extreme Penalised.Extreme.Fast MarkedPieces

section
variable {f g : ℝ → ℝ} {α γ M q s : ℝ} {w p ε : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

/-- The scaled loss converges in mean absolute error. At zero power mix with the uniform density. -/
theorem high_mean_abs (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) (hs : 1 < s)
    (hp : Tendsto p atTop (𝓝 (s^3))) (he : PriceRows f α w p E)
    (hm : LightMix w ε) (hz : γ = 0 → ε = fun n : ℕ => 1/(n:ℝ)) (hmeas : MeasurablePower f γ ε E) :
    (∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*powerLoss γ (ε n) f X (E n X)-s^2*(allocation f g γ/2)| ∂μ n) atTop (𝓝 0) := by
  have hprob := loss_prob h hw hg hs hp he hm
  have hs3 : 1 < s^3 := one_lt_pow₀ hs (by decide)
  have hv := envelope h hw (hp.eventually (Icc_mem_nhds hs3 (lt_add_one _))) he
  rcases hg.eq_or_lt with h0|hg'
  · subst γ
    have hε := hz rfl
    subst ε
    exact smooth_mean_abs h hw hv he hprob hmeas
  exact power_mean_abs h hg' hw hv he hm hprob hmeas

/-- The mean loss of the rule that sees only the sample. -/
theorem estimator_high {price : ℕ → ℝ} (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) (hs : 1 < s)
    (hpr : Tendsto (fun n => price n/Λ n) atTop (𝓝 (s^3))) :
    Tendsto (fun n => (δ n)^2*∫ X, powerLoss γ (1/n) f X (powerEstimator α w price n X) ∂μ n)
      atTop (𝓝 (s^2*(allocation f g γ/2))) := by
  have hs0 : 0 < s := by linarith
  have hpos : ∀ᶠ n in atTop, 0 ≤ price n := by
    filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),
      hpr.eventually (lt_mem_nhds (show 0 < s^3 by positivity))] with n h1 h2
    exact ((div_pos_iff_of_pos_right h1).mp h2).le
  have hP := powerEstimator_rows (price := price) h.power hw hpos
  obtain ⟨hi,ht⟩ := high_mean_abs (p := fun n => price n/Λ n) (ε := fun n : ℕ => 1/(n:ℝ)) h hw hg hs hpr
    (E := powerEstimator α w price) (by
      unfold PriceRows
      filter_upwards [hP,hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hΛ
      rw [div_mul_cancel₀ _ hΛ.ne']
      exact ae_of_all _ hn.2) hw.uniform_mix (fun _ => rfl) (by
      unfold MeasurablePower
      filter_upwards [hP] with n hn
      exact (coded_power_measurable hn.1 γ (1/n) f).aestronglyMeasurable)
  exact mean_of_abs h.dens hi ht
end

variable {F : ℝ → ℝ} {α γ q : ℝ} {w price : ℕ → ℝ}

theorem high_of_model {M : ℝ} (h : Model (ext F) (slope F) α M) (hγ : 0 ≤ γ) (hw : Dense w) (hq : 1 < q)
    (hp : Tendsto (fun n => price n/Fast.gap w n) atTop (𝓝 q)) :
    Tendsto (scaledRisk F α γ w price) atTop (𝓝 (q^(2/3:ℝ)*fastConst F γ)) := by
  have h0 : 0 < q := by linarith
  have e3 : (q^(1/3:ℝ))^3 = q := by rw [← rpow_natCast,← rpow_mul h0.le]; norm_num
  have e2 : (q^(1/3:ℝ))^2 = q^(2/3:ℝ) := by rw [← rpow_natCast,← rpow_mul h0.le]; norm_num
  have := estimator_high h hw hγ (one_lt_rpow hq (show (0:ℝ) < 1/3 by norm_num)) (e3.symm ▸ hp)
  rw [e2,allocation_slope] at this
  exact this

/-- **The loss above the critical price, for every smooth positive slope.** At prices λ with λ/L → q > 1
the scaled mean loss tends to q^(2/3) times the least limit. -/
theorem price_above (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0)
    (hmass : (∫ x in (0:ℝ)..1, F x) = 1) (hw : Dense w) (hq : 1 < q)
    (hp : Tendsto (fun n => price n/Fast.gap w n) atTop (𝓝 q)) :
    Tendsto (scaledRisk F α γ w price) atTop (𝓝 (q^(2/3:ℝ)*fastConst F γ)) := by
  obtain ⟨h⟩ := model_of_slope hF hα hpos hne hmass
  exact high_of_model h hγ hw hq hp

/-- The same with finitely many pieces, each flat or with slope bounded away from zero. -/
theorem price_above_pieces {D S : Bins} {l U : ℝ} (hF : H1Density F) (P : Conditions F D S l U) (hS : S.Nonempty)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hw : Dense w) (hq : 1 < q)
    (hp : Tendsto (fun n => price n/Fast.gap w n) atTop (𝓝 q)) :
    Tendsto (scaledRisk F α γ w price) atTop (𝓝 (q^(2/3:ℝ)*fastConst F γ)) := by
  obtain ⟨h⟩ := AttainedModel.build hF P hS hα
  exact high_of_model h hγ hw hq hp

/-- **No hypotheses left.** For f(x) = 1/2+x, w = n^(-1/2) and squared error, the price 8L costs four times the
least limit, which is positive. -/
theorem linear_above :
    let F : ℝ → ℝ := fun x => 1/2+x
    let w : ℕ → ℝ := fun n => (n:ℝ)^(-(1/2:ℝ))
    0 < fastConst F 1 ∧ Tendsto (scaledRisk F 1 1 w fun n => 8*Fast.gap w n) atTop (𝓝 (4*fastConst F 1)) := by
  intro F w
  have hd (x : ℝ) : deriv F x = 1 := by simp [F]
  have hF : ContDiff ℝ 2 F := by fun_prop
  have hmass : (∫ x in (0:ℝ)..1, F x) = 1 := by
    rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num
  refine ⟨linear_jump.1,?_⟩
  have h := price_above (α := 1) (γ := 1) (q := 8) hF zero_le_one zero_le_one
    (fun x hx => by show (0:ℝ) < 1/2+x; linarith [hx.1]) (fun x _ => by rw [hd]; norm_num) hmass dense_half (by norm_num)
    (price := fun n => 8*Fast.gap w n) (tendsto_const_nhds.congr' (by
      filter_upwards [dense_half.gap_top.eventually (eventually_gt_atTop 0)] with n hn
      exact (mul_div_cancel_right₀ _ hn.ne').symm))
  rwa [show (8:ℝ)^(2/3:ℝ) = 4 by
    rw [show (8:ℝ) = 2^(3:ℝ) by norm_num,← rpow_mul (by norm_num)]; norm_num] at h

end OracleCount.PriceSides
