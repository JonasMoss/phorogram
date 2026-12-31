module

public import TautString.SlopePoint
public import GridGeneral.PlacedSum

/-! # The risk of the slope

`slope_risk`: n^{2/3} E ∫ (s-f)² → G ∫ (f|f'|)^{2/3}. The scaled mean squared error at x is at most
`domFn` plus a term with a small integral near the ends of the pieces of f (`slope_dom`, Lemmas 4
and 5). The integrals of `domFn` converge, so Pratt's lemma applies. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {lo hi : ℕ → ℝ} {S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} {x : ℝ}

instance : IsProbabilityMeasure unitVol := by
  unfold unitVol; exact ⟨by simp⟩

/-- A bump of height c and width r at q. -/
def bump (q r c x : ℝ) : ℝ := c * (1 + ((x-q)/r)^2)⁻¹

theorem bump_nonneg {q r c : ℝ} (hc : 0 ≤ c) : 0 ≤ bump q r c x := by unfold bump; positivity

theorem bump_integral {q r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    Integrable (bump q r c) unitVol ∧ ∫ x, bump q r c x ∂unitVol ≤ c*(r*Real.pi) := by
  have h1 : Integrable (fun x : ℝ => (1 + (x/r)^2)⁻¹) := integrable_inv_one_add_sq.comp_div hr.ne'
  have h2 : Integrable (bump q r c) := (h1.comp_sub_right q).const_mul c
  refine ⟨h2.restrict, (setIntegral_le_integral h2 (ae_of_all _ fun x => bump_nonneg hc)).trans
    (le_of_eq ?_)⟩
  unfold bump
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x/r)^2)⁻¹) q,
    Measure.integral_comp_div (fun x : ℝ => (1 + x^2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos hr, smul_eq_mul]

/-- The zone term is below a bump. -/
theorem zone_bump {A B q r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) :
    (if |x-q| < r then A else B/|x-q|^2) ≤ bump q r (2*(A + B/r^2)) x := by
  have e : bump q r (2*(A + B/r^2)) x = 2*(A*r^2+B)/(r^2+(x-q)^2) := by
    unfold bump; field_simp
  have h0 : 0 < r^2+(x-q)^2 := by positivity
  rw [e]
  split_ifs with h
  · have h1 : (x-q)^2 ≤ r^2 := by rw [← sq_abs]; gcongr
    rw [le_div_iff₀ h0]; nlinarith
  · have h1 : r^2 ≤ (x-q)^2 := by rw [← sq_abs (x-q)]; gcongr; exact not_lt.mp h
    have h2 : 0 < (x-q)^2 := (by positivity : 0 < r^2).trans_le h1
    rw [sq_abs, div_le_div_iff₀ h2 h0]
    nlinarith [mul_nonneg hA (mul_nonneg (sq_nonneg r) h2.le), mul_le_mul_of_nonneg_left h1 hB]

/-- The dominating function of Lemma 5. -/
def domFn (f : ℝ → ℝ) (C : ℝ) (lo : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  9*(winEnergy f (1/cube n) x / (1/cube n) + C + C*(cube n*(1/(n*lo n)))^2)

theorem domFn_cont (hf : H1Density f) (C : ℝ) (n : ℕ) : Continuous (domFn f C lo n) := by
  have := winEnergy_cont hf (1/cube n)
  unfold domFn; fun_prop

theorem domFn_int (hf : H1Density f) (C : ℝ) (n : ℕ) : Integrable (domFn f C lo n) unitVol :=
  ((domFn_cont hf C n).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self

theorem unit_width : Tendsto (fun n => 1/cube n) atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, 0 < 1/cube n :=
  ⟨unit_tendsto 1, (eventually_gt_atTop 0).mono fun _ hn => one_div_pos.mpr (cube_pos hn)⟩

theorem domFn_point (hf : H1Density f) (hε : Radius lo) (C : ℝ) : ∀ᵐ x ∂unitVol,
    Tendsto (fun n => domFn f C lo n x) atTop (𝓝 (9*(2*deriv f x^2 + C))) := by
  filter_upwards [deriv_ae hf] with x ⟨_, _, h⟩
  have h1 := (((winEnergy_point h unit_width.1 unit_width.2).add_const C).add
    (((rate_noise hε).pow 2).const_mul C)).const_mul 9
  rwa [zero_pow two_ne_zero, mul_zero, add_zero] at h1

theorem deriv_sq_int (hf : H1Density f) : Integrable (fun x => 2*deriv f x^2) unitVol := by
  have h := (slopeIn_int hf 0 1).1.const_mul 2
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [slopeIn, indicator_of_mem hx]

theorem domFn_integral (hf : H1Density f) (hε : Radius lo) (C : ℝ) :
    Tendsto (fun n => ∫ x, domFn f C lo n x ∂unitVol) atTop
      (𝓝 (∫ x, 9*(2*deriv f x^2 + C) ∂unitVol)) := by
  have h1 := (((winEnergy_integral hf unit_width.1 unit_width.2).add_const C).add
    (((rate_noise hε).pow 2).const_mul C)).const_mul 9
  have hw (n : ℕ) : Integrable (fun x => winEnergy f (1/cube n) x / (1/cube n)) unitVol :=
    (((winEnergy_cont hf _).div_const _).continuousOn.integrableOn_Icc
      (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have e0 : ∫ x, 9*(2*deriv f x^2 + C) ∂unitVol = 9*(∫ x, 2*deriv f x^2 ∂unitVol + C) := by
    rw [integral_const_mul, integral_add (deriv_sq_int hf) (integrable_const _)]; simp
  have e (n : ℕ) : ∫ x, domFn f C lo n x ∂unitVol = 9*(∫ x, winEnergy f (1/cube n) x / (1/cube n) ∂unitVol
      + C + C*(cube n*(1/(n*lo n)))^2) := by
    have h2 : Integrable (fun x => winEnergy f (1/cube n) x / (1/cube n) + C) unitVol :=
      (hw n).add (integrable_const _)
    unfold domFn
    rw [integral_const_mul, integral_add h2 (integrable_const _),
      integral_add (hw n) (integrable_const _)]
    simp
  rw [zero_pow two_ne_zero, mul_zero, add_zero] at h1
  simp only [e, e0]
  exact h1

/-- **Lemmas 4 and 5 in mean.** The scaled mean squared error at x is at most `domFn` plus a term
with a small integral. -/
theorem slope_dom (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr' : Radius hi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S, SlopeOf f lo hi S → ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∃ z : ℝ → ℝ,
      Integrable z unitVol ∧ (∀ x, 0 ≤ z x) ∧ ∫ x, z x ∂unitVol ≤ η ∧ ∀ x ∈ Ioo (0:ℝ) 1,
        Integrable (fun X => |S n X x - ext f x|^2) (sampleLaw f n) ∧
        pointRisk f S n x ≤ domFn f C lo n x + z x := by
  obtain ⟨Z, hZ, herr⟩ := slope_errors hf hp hl hr'
  obtain ⟨C, N₀, hC, hmom⟩ := error_moment hf (k := 2) le_rfl
  obtain ⟨_, _, _, hln⟩ := hl.basic
  obtain ⟨c, hc, -, hεn⟩ := hr'.basic
  refine ⟨C, hC, fun S hS η hη => ?_⟩
  let W : ℝ := Z.card * (2*Real.pi) + 1
  have hW : 0 < W := by have := Real.pi_pos; positivity
  let D : ℝ := 4*(4*c^2 + C)
  have hD : 0 ≤ D := by positivity
  let L : ℝ := D*(2*W)/η + 1
  have hL1 : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hL : 0 < L := one_pos.trans_le hL1
  have hDL : W*(D/L) ≤ η/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hL]
    have : η/2*L = D*W + η/2 := by simp only [L]; field_simp
    rw [this]; linarith
  filter_upwards [herr S hS (η/(2*W*L)) (by positivity), hS, hln, hεn, hl.eventually_large N₀,
    eventually_ge_atTop 2, cube_atTop.eventually_ge_atTop 1]
    with n ⟨K, k1, k2, k3, k4⟩ ⟨hSm, _⟩ ⟨l1, _, _⟩ ⟨e1, _, e3⟩ hN hn hT1
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hT := cube_pos hn0
  have big (a : ℝ) (ha : 1 ≤ a) : 1 ≤ (n:ℝ)*(a/cube n) := by
    have : (n:ℝ)*(a/cube n) = cube n^2*a := by
      nth_rewrite 1 [← cube_pow n]; field_simp
    rw [this]; nlinarith [one_le_pow₀ hT1 (n := 2)]
  let r := L/cube n
  have hr : 0 < r := by positivity
  let A := cube n^2 * ∫ X, K X^2 ∂sampleLaw f n
  let B := cube n^2 * (2^2*((2*hi n)^2 + C*√(1/n)^2))
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hB : 0 ≤ B := by positivity
  have hc0 : 0 ≤ 2*(A + B/r^2) := by positivity
  have hAr : A*r ≤ η/(2*W) := by
    have : A*r = L*(cube n * ∫ X, K X^2 ∂sampleLaw f n) := by simp only [A, r]; field_simp
    rw [this]
    calc _ ≤ L*(η/(2*W*L)) := by gcongr
      _ = _ := by field_simp
  have hBr : B/r ≤ D/L := by
    have h1 : √(1/(n:ℝ))^2 = 1/n := Real.sq_sqrt (by positivity)
    have h2 : B/r = 4*(4*(hi n*√(n:ℝ))^2 + C)/L := by
      have h3 : √(n:ℝ)^2 = n := Real.sq_sqrt hn'.le
      simp only [B, r]
      rw [h1, mul_pow (hi n), h3]
      have h4 : cube n^3 = n := cube_pow n
      field_simp
      rw [h4]; field_simp; ring
    rw [h2]; simp only [D]
    have : 0 ≤ hi n*√(n:ℝ) := by positivity
    gcongr
  refine ⟨fun x => ∑ q ∈ Z, bump q r (2*(A + B/r^2)) x,
    integrable_finsetSum Z fun q _ => (bump_integral hr hc0).1,
    fun x => Finset.sum_nonneg fun q _ => bump_nonneg hc0, ?_, fun x hx => ?_⟩
  · rw [integral_finsetSum Z fun q _ => (bump_integral hr hc0).1]
    refine (Finset.sum_le_card_nsmul Z _ _ fun q _ => (bump_integral hr hc0).2).trans ?_
    have e : 2*(A + B/r^2)*(r*Real.pi) = 2*Real.pi*(A*r + B/r) := by field_simp
    have h0 : 0 ≤ A*r + B/r := by positivity
    rw [nsmul_eq_mul, e]
    calc Z.card*(2*Real.pi*(A*r+B/r)) ≤ W*(A*r+B/r) := by simp only [W]; nlinarith
      _ ≤ W*(η/(2*W) + D/L) := by gcongr
      _ = η/2 + W*(D/L) := by field_simp
      _ ≤ η := by linarith
  · have hx01 := Ioo_subset_Icc_self hx
    obtain ⟨g1, g2⟩ := hmom n hn (lo n) (hi n) l1 hN.1 e1.le (1/cube n) (by positivity) (big 1 le_rfl) r hr
      (big L hL1) x hx01 Z hZ K (fun X => |S n X x - ext f x|)
      (continuous_abs.measurable.comp ((slope_col hSm x).sub_const _)) (fun _ => abs_nonneg _) k1 k2
      (k4.mono fun X h => ⟨fun _ _ _ => (h x hx).1, (h x hx).2⟩)
    refine ⟨g1, (mul_le_mul_of_nonneg_left g2 (sq_nonneg (cube n))).trans ?_⟩
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun q _ => ?_)
    · have h1 := rate_far hn0 one_pos
      rw [Real.sqrt_one, div_one] at h1
      have h2 : cube n^2 * √(1/(n*(1/cube n)))^2 = 1 := by rw [← mul_pow, h1, one_pow]
      have h3 : cube n^2 * modulus f (1/cube n) x^2 = winEnergy f (1/cube n) x / (1/cube n) := by
        rw [modulus_sq hf (by positivity)]; field_simp
      rw [domFn, ← h3]
      linear_combination (9*C)*h2
    · refine le_trans (le_of_eq ?_) (zone_bump hA hB hr)
      split_ifs
      · rfl
      · simp only [B]; ring

theorem pointRisk_nonneg (n : ℕ) (x : ℝ) : 0 ≤ pointRisk f S n x :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity)

theorem err_measurable (hf : H1Density f) {n : ℕ}
    (hS : Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) :
    Measurable fun p : (Fin n → ℝ) × ℝ => |S n p.1 p.2 - ext f p.2|^2 :=
  (continuous_abs.measurable.comp
    (hS.sub (hf.dens.cont.measurable.comp measurable_snd))).pow_const 2

theorem pointRisk_meas (hf : H1Density f) {n : ℕ}
    (hS : Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) : Measurable (pointRisk f S n) := by
  have := hf.prob
  have h := (err_measurable hf hS).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_left (μ := sampleLaw f n)
    (f := fun X x => |S n X x - ext f x|^2) h).measurable.const_mul _

/-- **The risk of the slope**, with the integral over the sample inside. -/
theorem slope_risk (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr' : Radius hi)
    (hS : SlopeOf f lo hi S) :
    (∀ᶠ n in atTop, Integrable (fun p : (Fin n → ℝ) × ℝ => |S n p.1 p.2 - ext f p.2|^2)
      ((sampleLaw f n).prod unitVol) ∧ Integrable (pointRisk f S n) unitVol) ∧
    Tendsto (fun n => ∫ x, pointRisk f S n x ∂unitVol) atTop (𝓝 (tautG * roughness f)) := by
  have := hf.prob
  obtain ⟨C₁, hC₁, hdom⟩ := slope_dom hf hp hl hr'
  obtain ⟨Z, hZ, herr⟩ := slope_errors hf hp hl hr'
  obtain ⟨C₂, hC₂, h2⟩ := point_moment hf hl hr' (k := 2) le_rfl hZ
  have hI : ∀ᵐ x ∂unitVol, x ∈ Ioo (0:ℝ) 1 := (deriv_ae hf).mono fun x h => h.1
  have hint : ∀ᶠ n in atTop, Integrable (pointRisk f S n) unitVol := by
    filter_upwards [hS, hdom S hS 1 one_pos] with n ⟨hSm, _⟩ ⟨z, z1, _, _, z4⟩
    refine ((domFn_int (lo := lo) hf C₁ n).add z1).mono' (pointRisk_meas hf hSm).aestronglyMeasurable ?_
    filter_upwards [hI] with x hx
    rw [Real.norm_of_nonneg (pointRisk_nonneg n x)]
    exact (z4 x hx).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hS, hdom S hS 1 one_pos, hint, eventually_gt_atTop 0]
      with n ⟨hSm, _⟩ ⟨z, _, _, _, z4⟩ h3 hn
    refine ⟨(integrable_prod_iff' (err_measurable hf hSm).aestronglyMeasurable).mpr
      ⟨hI.mono fun x hx => (z4 x hx).1, ?_⟩, h3⟩
    have hT := cube_pos hn
    refine (h3.const_mul (1/cube n^2)).congr (ae_of_all _ fun x => ?_)
    simp only [pointRisk, norm_pow, norm_abs_eq_norm, Real.norm_eq_abs]
    field_simp
  -- the limit
  let C := C₁ + C₂
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  let φ (n : ℕ) (x : ℝ) : ℝ := min (pointRisk f S n x) (domFn f C lo n x)
  have hd0 (n : ℕ) (x : ℝ) : 0 ≤ domFn f C lo n x := by
    have hT := cube_nonneg n
    have := winEnergy_nonneg (x := x) hf (one_div_nonneg.mpr hT)
    unfold domFn; positivity
  have hdC (n : ℕ) (x : ℝ) : domFn f C₁ lo n x ≤ domFn f C lo n x := by
    have : C₁ ≤ C := le_add_of_nonneg_right hC₂
    unfold domFn; gcongr
  have hpt := slope_point hf hp hl hr' hS
  have hne : ∀ᵐ x ∂unitVol, x ∉ Z := by
    unfold unitVol
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Z.finite_toSet.measure_zero _))
  have hlim : ∀ᵐ x ∂unitVol, Tendsto (fun n => φ n x) atTop
      (𝓝 (tautG * (f x * |deriv f x|)^(2/3:ℝ))) := by
    filter_upwards [hpt, domFn_point hf hl C, deriv_ae hf, hne] with x h3 h4 ⟨hx, _, hd2⟩ hxZ
    have h5 : tautG * (f x * |deriv f x|)^(2/3:ℝ) ≤ 9*(2*deriv f x^2 + C) := by
      refine le_of_forall_pos_le_add fun η hη => le_of_tendsto h3 ?_
      have h6 := h2 x (Ioo_subset_Icc_self hx) hxZ (deriv f x) hd2 1 one_pos
        (fun n X => |S n X x - ext f x|) (by
          filter_upwards [hS, herr S hS 1 one_pos] with n hn ⟨K, _, _, _, h⟩
          exact ⟨continuous_abs.measurable.comp ((slope_col hn.1 x).sub_const _),
            fun _ => abs_nonneg _, h.mono fun X hX => (hX x hx).2⟩) η hη
      filter_upwards [h6] with n ⟨_, h7⟩
      refine h7.trans ?_
      rw [Real.sq_sqrt (by positivity), Real.sqrt_one]
      simp only [C]; linarith
    have h6 := h3.min h4
    rwa [min_eq_left h5] at h6
  have hφ : Tendsto (fun n => ∫ x, φ n x ∂unitVol) atTop (𝓝 (tautG * roughness f)) := by
    have h := GridGeneral.pratt_eventually (φ := φ) (H := domFn f C lo)
      (((deriv_sq_int hf).add (integrable_const C)).const_mul 9)
      (hS.mono fun n hn => ⟨((pointRisk_meas hf hn.1).min
        (domFn_cont hf C n).measurable).aestronglyMeasurable, domFn_int hf C n,
        fun x => ⟨le_min (pointRisk_nonneg n x) (hd0 n x), min_le_right _ _⟩⟩)
      hlim (domFn_point hf hl C) (domFn_integral hf hl C)
    rwa [integral_const_mul, unitVol, ← intervalIntegral.integral_of_le zero_le_one] at h
  have hdiff : Tendsto (fun n => ∫ x, pointRisk f S n x ∂unitVol - ∫ x, φ n x ∂unitVol) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro η hη
    obtain ⟨M, hM⟩ := (hint.and (hS.and (hdom S hS (η/2) (by positivity)))).exists_forall_of_atTop
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨h3, ⟨hSm, _⟩, z, z1, z2, z3, z4⟩ := hM n hn.le
    have h4 : Integrable (φ n) unitVol := h3.mono' ((pointRisk_meas hf hSm).min
      (domFn_cont hf C n).measurable).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_min (pointRisk_nonneg n x) (hd0 n x))]
        exact min_le_left _ _)
    rw [← integral_sub h3 h4, Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x =>
      sub_nonneg.mpr (min_le_left _ _))]
    refine lt_of_le_of_lt ((integral_mono_ae (h3.sub h4) z1 ?_).trans z3) (by linarith)
    filter_upwards [hI] with x hx
    have h5 := (z4 x hx).2.trans (add_le_add_left (hdC n x) (z x))
    simp only [Pi.sub_apply, φ]
    rcases min_choice (pointRisk f S n x) (domFn f C lo n x) with h | h <;> rw [h]
    · simpa using z2 x
    · linarith
  simpa using hdiff.add hφ

end OracleCount.TautString
