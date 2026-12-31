import FixedPlaces.Best
import FrequencyRule.Compare
import Information.Achieve

/-! # Equal bins and Kogure's bins against the best fixed bins

* `equal_limit`: the best number of equal bins has the limit r_* (∫ f'^2)^(1/3).
* `equal_ge`, `equal_best_iff`: this is at least r_* ∫ (f|f'|)^(2/3), the limit for the best
  partitions fixed before the data, with equality exactly when f'^2 = a f for a constant a.
* `kogure_attains`: if f'^2 = 6 f (x r)³, then x n^(1/3) bins placed by r have the best limit.
* `only_kogure`: no other density of bins has it. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FixedPlaces
open GeneralPilot SharpRisk GridGeneral FewKnots BinNumber Information FrequencyRule
variable {f r : ℝ → ℝ} {c x : ℝ}

/-- The points of K equal bins. -/
def evenPoint (K i : ℕ) : ℝ := i/K

theorem even_placed {K : ℕ} (hK : 0 < K) : PlacedBy (fun _ => 1) (evenPoint K) K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨⟨fun i j hij _ => ?_, by simp [evenPoint], by simp [evenPoint, hK'.ne']⟩, fun i _ => ?_⟩
  · exact div_lt_div_of_pos_right (by exact_mod_cast hij) hK'
  · simp [prim, evenPoint]

theorem even_bins (K : ℕ) : binsOf (evenPoint K) K = evenBins K := by
  ext e
  simp only [binsOf, cutBins, evenBins, Finset.mem_image, Finset.mem_univ, true_and, evenPoint,
    Fin.val_castSucc, Fin.val_succ, Finset.mem_range]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, j.2, by push_cast; rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, by push_cast; rfl⟩

/-- The least mean loss of equal bins. -/
def equalRisk (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨅ k : {k : ℕ // 0 < k}, ∫ X, histLoss f X (evenBins k) ∂sampleLaw f n

theorem equalRisk_eq (f : ℝ → ℝ) (n : ℕ) : equalRisk f n = bestPlaced f evenPoint n := by
  simp only [equalRisk, bestPlaced, placedRisk, even_bins]

theorem mass_one (h : H1Density f) : ∫ y in (0:ℝ)..1, f y = 1 :=
  (intervalIntegral.integral_congr fun y hy => by
    rw [uIcc_of_le zero_le_one] at hy; exact (ext_eq hy).symm).trans h.dens.mass

theorem numberCost_one (h : H1Density f) : numberCost f (fun _ => 1) =
    classicalK * (∫ y in (0:ℝ)..1, (deriv f y)^2)^(1/3:ℝ) := by
  have h1 := mass_one h
  simp only [numberCost, one_pow, div_one, mul_one, h1]

/-- **Equal bins.** n^(2/3) times the least mean loss of equal bins tends to r_* (∫ f'^2)^(1/3). -/
theorem equal_limit (h : H1Density f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * equalRisk f n) atTop
      (𝓝 (3/(2*(6:ℝ)^(1/3:ℝ)) * (∫ y in (0:ℝ)..1, (deriv f y)^2)^(1/3:ℝ))) := by
  have := best_number h one_pos uniform_placement (p := evenPoint) fun K hK => even_placed hK
  rw [numberCost_one h] at this
  simp only [equalRisk_eq]; exact this

/-- **A given number of equal bins.** If K/n^(1/3) → x > 0, then n^(2/3) times the mean loss of K
equal bins tends to ∫ f'^2/(12x²) + x. -/
theorem equal_count (h : H1Density f) (hx : 0 < x) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (evenBins (K n)) ∂sampleLaw f n) atTop
      (𝓝 ((∫ y in (0:ℝ)..1, (deriv f y)^2)/(12*x^2) + x)) := by
  have h1 := placed_limit h one_pos uniform_placement (p := evenPoint) (fun K hK => even_placed hK) hx hK
  simp only [even_bins, placedCost, one_pow, div_one, mul_one, mass_one h] at h1
  rwa [div_div] at h1

/-- Equal bins are not better than the best fixed bins. -/
theorem equal_ge (h : H1Density f) : ∫ y in (0:ℝ)..1, (f y * |deriv f y|)^(2/3:ℝ) ≤
    (∫ y in (0:ℝ)..1, (deriv f y)^2)^(1/3:ℝ) := by
  have h1 := baseline_le_number h one_pos uniform_placement
  rw [numberCost_one h, baseline] at h1
  exact le_of_mul_le_mul_left h1 (by unfold classicalK; positivity)

/-- **When equal bins are as good as any fixed bins.** -/
theorem equal_best_iff (h : H1Density f) : (∫ y in (0:ℝ)..1, (deriv f y)^2)^(1/3:ℝ) =
    ∫ y in (0:ℝ)..1, (f y * |deriv f y|)^(2/3:ℝ) ↔
      ∃ a : ℝ, ∀ᵐ y ∂volume.restrict (Ioc (0:ℝ) 1), (deriv f y)^2 = a * f y := by
  set D := ∫ y in (0:ℝ)..1, (deriv f y)^2 with hD
  have hDu : D = ∫ y, (deriv f y)^2 ∂unitVol := by rw [hD, intervalIntegral.integral_of_le zero_le_one]; rfl
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall zero_le_one fun y => sq_nonneg _
  have hN : ∫ y in (0:ℝ)..1, f y * (fun _ => (1:ℝ)) y = 1 := by
    simp only [mul_one, mass_one h]
  have hK : (0:ℝ) < classicalK := by unfold classicalK; positivity
  have e : D^(1/3:ℝ) = ∫ y in (0:ℝ)..1, (f y * |deriv f y|)^(2/3:ℝ) ↔
      numberCost f (fun _ => 1) = baseline f := by
    rw [numberCost_one h, baseline, mul_right_inj' hK.ne']; rfl
  rw [e]
  rcases hD0.eq_or_lt with h0 | h0
  · have h1 : ∀ᵐ y ∂unitVol, (deriv f y)^2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) (slope_sq_int h)).1 (hDu ▸ h0.symm)
    refine iff_of_true ?_ ⟨0, h1.mono fun y hy => by rw [hy, zero_mul]⟩
    refine le_antisymm ?_ (baseline_le_number h one_pos uniform_placement)
    rw [numberCost_one h, ← hD, ← h0, Real.zero_rpow (by norm_num), mul_zero]
    unfold baseline J
    exact mul_nonneg hK.le (by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact integral_nonneg_of_ae ((ScoreWeight.h1_ae h).mono fun y hy =>
        Real.rpow_nonneg (mul_nonneg hy.1 (abs_nonneg _)) _))
  set x := (D/6)^(1/3:ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hx3 : x^3 = D/6 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [← (numberCost_eq_iff h one_pos uniform_placement hx0).2 (by
      rw [hN, hx3]; simp only [one_pow, div_one]; rw [← hD]; ring),
    placedCost_eq_iff h one_pos uniform_placement hx0]
  simp only [mul_one, hx3]
  constructor
  · intro h1; exact ⟨D, h1.mono fun y hy => by rw [hy]; ring⟩
  · rintro ⟨a, ha⟩
    have h1 : D = a := by
      have hfm : ∫ y, f y ∂unitVol = 1 := by
        rw [← hN, intervalIntegral.integral_of_le zero_le_one]; simp [unitVol]
      rw [hDu, integral_congr_ae (μ := unitVol) ha, integral_const_mul]
      exact (congrArg (a * ·) hfm).trans (mul_one a)
    exact ha.mono fun y hy => by rw [hy, h1]; ring

/-- **Kogure's bins attain the best limit.** Let r ≥ c > 0 be a density of bins and x > 0 with
f'^2 = 6 f (x r)³ almost everywhere, so that a bin at y has length about (6f/(n f'^2))^(1/3). Then
x n^(1/3) bins placed by r have the limit of the best partitions fixed before the data. -/
theorem kogure_attains (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x)
    (hk : ∀ᵐ y ∂unitVol, (deriv f y)^2 = 6 * f y * (x * r y)^3) {p : ℕ → ℕ → ℝ}
    (hp : ∀ K, 0 < K → PlacedBy r (p K) K) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (binsOf (p (K n)) (K n)) ∂sampleLaw f n) atTop
      (𝓝 (3/(2*(6:ℝ)^(1/3:ℝ)) * ∫ y in (0:ℝ)..1, (f y * |deriv f y|)^(2/3:ℝ))) := by
  have := placed_limit h hc hr hp hx hK
  rwa [(placedCost_eq_iff h hc hr hx).2 hk] at this

/-- Kogure's density of bins, x r = (f'^2/(6f))^(1/3), when this is bounded away from zero. -/
theorem kogure_placement (hc : 0 < c) (hf : ∀ᵐ y ∂unitVol, 0 < f y)
    (hi : IntervalIntegrable (fun y => ((deriv f y)^2/(6*f y))^(1/3:ℝ)) volume 0 1)
    (hl : ∀ᵐ y ∂unitVol, c ≤ ((deriv f y)^2/(6*f y))^(1/3:ℝ)) :
    ∃ x > 0, ∃ c' > 0, ∃ r, Placement r c' ∧
      ∀ᵐ y ∂unitVol, (deriv f y)^2 = 6 * f y * (x * r y)^3 := by
  set w := fun y => ((deriv f y)^2/(6*f y))^(1/3:ℝ) with hw
  have hx : 0 < ∫ y in (0:ℝ)..1, w y := by
    have h1 := intervalIntegral.integral_mono_ae_restrict zero_le_one
      (intervalIntegrable_const (c := c)) hi (by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hl)
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at h1
    exact hc.trans_le h1
  refine ⟨_, hx, c/∫ y in (0:ℝ)..1, w y, by positivity, fun y => w y/∫ y in (0:ℝ)..1, w y,
    ⟨hi.div_const _, hl.mono fun y hy => div_le_div_of_nonneg_right hy hx.le, ?_⟩, ?_⟩
  · rw [intervalIntegral.integral_div, div_self hx.ne']
  · filter_upwards [hf] with y hy
    have h1 : w y^3 = (deriv f y)^2/(6*f y) := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [mul_div_cancel₀ _ hx.ne', h1]; field_simp

/-- **Only Kogure's bins attain it.** If x n^(1/3) bins placed by r ≥ c > 0 have the best limit, then
f'^2 = 6 f (x r)³ almost everywhere. -/
theorem only_kogure (h : H1Density f) (hc : 0 < c) (hr : Placement r c) (hx : 0 < x)
    {p : ℕ → ℕ → ℝ} (hp : ∀ K, 0 < K → PlacedBy r (p K) K) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x))
    (hbest : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (binsOf (p (K n)) (K n)) ∂sampleLaw f n) atTop
      (𝓝 (3/(2*(6:ℝ)^(1/3:ℝ)) * ∫ y in (0:ℝ)..1, (f y * |deriv f y|)^(2/3:ℝ)))) :
    ∀ᵐ y ∂unitVol, (deriv f y)^2 = 6 * f y * (x * r y)^3 :=
  (placedCost_eq_iff h hc hr hx).1 (tendsto_nhds_unique (placed_limit h hc hr hp hx hK) hbest)

end OracleCount.FixedPlaces
