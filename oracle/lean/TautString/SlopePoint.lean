module

public import TautString.PointMean
public import TautString.Moment
public import TautString.NearString

/-! # The mean squared error of the slope at a point

`slope_point`: at almost every x, n^{2/3} E(s(x) - f(x))² → G (f|f'|)^{2/3}(x). Where f'(x) ≠ 0 this
is the limit law with bounded fourth moments, and where f'(x) = 0 it is `point_moment`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {ε lo hi : ℕ → ℝ} {S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} {x : ℝ}

/-- For large n, S n is measurable and equals the slope of a string for almost every sample. The
radius of the string is between lo n and hi n and may depend on the sample. -/
def SlopeOf (f : ℝ → ℝ) (lo hi : ℕ → ℝ) (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ᶠ n in atTop, Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2) ∧
    ∀ᵐ X ∂sampleLaw f n, ∃ r ∈ Icc (lo n) (hi n), ∃ B v, IsString X r B v ∧ ∀ x, stepFn B v x = S n X x

/-- The mean squared error at x, times n^{2/3}. -/
def pointRisk (f : ℝ → ℝ) (S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  cube n ^ 2 * ∫ X, |S n X x - ext f x| ^ 2 ∂sampleLaw f n

/-- The errors of S. -/
theorem slope_errors (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi) :
    ∃ Z : Finset ℝ, ↑Z ⊆ Icc (0:ℝ) 1 ∧ ∀ S, SlopeOf f lo hi S → ∀ η > 0, ∀ᶠ n : ℕ in atTop,
      ∃ K : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ K X) ∧ Integrable (fun X => K X ^ 2) (sampleLaw f n) ∧
        cube n * ∫ X, K X ^ 2 ∂sampleLaw f n ≤ η ∧ ∀ᵐ X ∂sampleLaw f n, ∀ x ∈ Ioo (0:ℝ) 1,
          |S n X x - ext f x| ≤ K X ∧ ErrAt f Z (lo n) (hi n) X x |S n X x - ext f x| := by
  obtain ⟨Z, hZ, h⟩ := string_errors hf hp hl hr
  refine ⟨Z, hZ, fun S hS η hη => ?_⟩
  filter_upwards [h η hη, hS] with n ⟨K, _, k2, _, k4, _, k6, k7⟩ ⟨_, s2⟩
  refine ⟨K, k2, k4, k6, ?_⟩
  filter_upwards [k7, s2] with X h1 ⟨r, hr', B, v, h2, h3⟩ x hx
  obtain ⟨e, he, hxe⟩ := h2.part.covers x ⟨hx.1.le, hx.2⟩
  rw [← h3 x, stepFn_eq h2.part v he hxe, ext_eq (Ioo_subset_Icc_self hx)]
  exact h1 r hr' B v h2 e he x ⟨hxe.1, hxe.2.le⟩

theorem slope_col {n : ℕ} (hS : Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) (x : ℝ) :
    Measurable fun X => S n X x := by
  have h : Measurable fun X : Fin n → ℝ => (X, x) := measurable_prodMk_right
  exact hS.comp h

/-- Away from finitely many points and where f'(x) ≠ 0, the sample carries a path around x as in
`slope_tendsto`, whose slope is S. -/
theorem slope_fits (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi) :
    ∃ T : Finset ℝ, ∀ x ∈ Ioo (0:ℝ) 1, x ∉ T → ∀ {d : ℝ}, HasDerivAt f d x → d ≠ 0 → ∀ S,
      SlopeOf f lo hi S → ∀ η : ℝ, 0 < η → ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ᶠ n : ℕ in atTop,
        (sampleLaw f n).real {X | ¬ ∃ r, Fits X r x (κ/cube n) d (S n X x)} ≤ η := by
  have := hf.prob
  obtain ⟨k, τ, hτ, hτ0, hτk, hpm⟩ := hp
  refine ⟨(Finset.range (k+1)).image τ, fun x hx hxτ d hd h0 S hS η hη => ?_⟩
  obtain ⟨i, hi, hxi⟩ : ∃ i < k, x ∈ Ioo (τ i) (τ (i+1)) := by
    have hτx (i) (hi : i ≤ k) : τ i ≠ x := fun h => hxτ
      (h ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have key (j : ℕ) (hj : j ≤ k) (h : x < τ j) : ∃ i < k, x ∈ Ioo (τ i) (τ (i+1)) := by
      induction j with
      | zero => rw [hτ0] at h; exact absurd h hx.1.not_gt
      | succ j ih =>
        rcases lt_or_ge x (τ j) with h' | h'
        · exact ih (by omega) h'
        · exact ⟨j, by omega, lt_of_le_of_ne h' (hτx j (by omega)), h⟩
    exact key k le_rfl (hτk ▸ hx.2)
  have hτi (i) (hi : i ≤ k) : τ i ∈ Icc (0:ℝ) 1 := ⟨hτ0 ▸ hτ (Nat.zero_le i), hτk ▸ hτ hi⟩
  obtain ⟨K₀, h⟩ := string_fits hf hl hr (hτi i hi.le).1 (hτi (i+1) hi).2 hxi (hpm i hi) hd h0 hη
  refine ⟨K₀, fun κ hκ => ?_⟩
  filter_upwards [h κ hκ, hS] with n h1 ⟨_, h2⟩
  refine le_trans ?_ h1
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h2] with X ⟨r, hr', B, v, h3, h4⟩ h5 h6
  exact h5 ⟨r, h4 x ▸ h6 r hr' B v h3⟩

/-- **The limit at almost every point.** -/
theorem slope_point (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    (hS : SlopeOf f lo hi S) : ∀ᵐ x ∂unitVol, Tendsto (fun n => pointRisk f S n x) atTop
      (𝓝 (tautG * (f x * |deriv f x|)^(2/3:ℝ))) := by
  have := hf.prob
  obtain ⟨Z, hZ, herr⟩ := slope_errors hf hp hl hr
  obtain ⟨T, hfit⟩ := slope_fits hf hp hl hr
  have hne (T : Finset ℝ) : ∀ᵐ x ∂unitVol, x ∉ T := by
    unfold unitVol
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (T.finite_toSet.measure_zero _))
  obtain ⟨C₂, hC₂, h2⟩ := point_moment hf hl hr (k := 2) le_rfl hZ
  obtain ⟨C₄, hC₄, h4⟩ := point_moment hf hl hr (k := 4) (by norm_num) hZ
  filter_upwards [deriv_ae hf, hne Z, hne T] with x ⟨hx, hd, hd2⟩ hxZ hxτ
  have hx01 := Ioo_subset_Icc_self hx
  have hfx : ext f x = f x := ext_eq hx01
  let Y (n : ℕ) (X : Fin n → ℝ) : ℝ := |S n X x - ext f x|
  have hY : ∀ᶠ n in atTop, Measurable (Y n) ∧ (∀ X, 0 ≤ Y n X) ∧
      ∀ᵐ X ∂sampleLaw f n, ErrAt f Z (lo n) (hi n) X x (Y n X) := by
    filter_upwards [hS, herr S hS 1 one_pos] with n hn ⟨K, _, _, _, h⟩
    exact ⟨continuous_abs.measurable.comp ((slope_col hn.1 x).sub_const _), fun _ => abs_nonneg _, h.mono fun X hX => (hX x hx).2⟩
  rcases eq_or_ne (deriv f x) 0 with h0 | h0
  · -- a point with f'(x) = 0
    rw [h0, abs_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero]
    rw [Metric.tendsto_atTop']
    intro η hη
    have hK : 0 < 9*C₂*3/η + 1 := by positivity
    have h3 := h2 x hx01 hxZ (deriv f x) hd2 _ hK Y hY (η/3) (by positivity)
    obtain ⟨M, hM⟩ := h3.exists_forall_of_atTop
    refine ⟨M, fun n hn => ?_⟩
    have h5 := (hM n hn.le).2
    rw [h0] at h5
    have h6 : (1/√(9*C₂*3/η + 1))^2 = 1/(9*C₂*3/η + 1) := by
      rw [div_pow, one_pow, Real.sq_sqrt hK.le]
    have h7 : 9*C₂*(1/(9*C₂*3/η + 1)) ≤ η/3 := by
      rw [mul_one_div, div_le_iff₀ hK]
      have : η/3*(9*C₂*3/η + 1) = 9*C₂ + η/3 := by field_simp
      linarith
    have h8 : 0 ≤ pointRisk f S n x :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity)
    rw [h6] at h5
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.sqrt_zero,
      zero_add] at h5
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h8]
    unfold pointRisk
    simp only [Y] at h5
    linarith
  · -- the limit law
    have hpos := pos_of_deriv hf hx hd h0
    have hs := hfit x hx hxτ hd h0 S hS
    obtain ⟨C, hC⟩ : ∃ C, C = 3^4*(√(1^2*(2*deriv f x^2))^4 + C₄*(1/√1)^4) + 1 := ⟨_, rfl⟩
    have h := risk_point hf hx hd h0 hpos (fun n X => S n X x) hs
      (hS.mono fun n hn => (slope_col hn.1 x).aemeasurable) (C := C) (by rw [hC]; positivity) (by
        filter_upwards [h4 x hx01 hxZ (deriv f x) hd2 1 one_pos Y hY 1 one_pos] with n ⟨h5, h6⟩
        have e (X : Fin n → ℝ) : (cube n * (S n X x - f x))^4 = cube n ^ 4 * Y n X ^ 4 := by
          simp only [Y]
          rw [Even.pow_abs (by decide : Even 4), hfx, mul_pow]
        simp only [e]
        rw [← ofReal_integral_eq_lintegral_ofReal (h5.const_mul _) (ae_of_all _ fun X => by positivity),
          integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (by rw [hC]; exact h6))
    refine h.congr fun n => ?_
    have e : (n:ℝ)^(2/3:ℝ) = cube n ^ 2 := by
      rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    simp only [pointRisk, sq_abs, hfx, e]

end OracleCount.TautString
