module

public import HalfRisk.Lower
public import HalfRisk.Measurable
public import LineRisk.Tails

/-! # The lower bound on the half-line

The windows [2^j a, 2^(j+1) a] have a positive distance from 0 compared with their length. The
variables of `win_lower` for these windows are added. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open GeneralPilot LineRisk SharpRisk
variable {f F φ γ : ℝ → ℝ} {o W : ℝ}

/-! ### The integrand of the limit -/

/-- The integrand of the limit, zero at negative arguments. -/
def risk (f : ℝ → ℝ) (x : ℝ) : ℝ := (cut f x * |slope f x|)^(2/3:ℝ)

theorem risk_eq {x : ℝ} (hx : 0 < x) : risk f x = (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [risk, cut_eq hx.le, slope, indicator_of_mem (mem_Ioi.mpr hx)]

theorem risk_nn (h : HalfH1 f) (x : ℝ) : 0 ≤ risk f x :=
  Real.rpow_nonneg (mul_nonneg (h.density.nonneg x) (abs_nonneg _)) _

theorem cut_measurable (h : HalfH1 f) : Measurable (cut f) := by
  have h2 : cut f = (Ici (0:ℝ)).indicator (ext f) := indicator_congr fun x hx => (ext_eq hx).symm
  rw [h2]; exact (ext_cont h).measurable.indicator measurableSet_Ici

theorem risk_int (h : HalfH1 f) : Integrable (risk f) := by
  have hm : Measurable (risk f) := ((cut_measurable h).mul (continuous_abs.measurable.comp
    ((measurable_deriv f).indicator measurableSet_Ioi))).pow_const _
  refine (h.density.integrable.add (slope_sq h)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 := rpow_young (h.density.nonneg x) (abs_nonneg (slope f x))
  rw [sq_abs] at h1
  rw [Real.norm_of_nonneg (risk_nn h x)]
  exact h1

theorem risk_neg {x : ℝ} (hx : x ≤ 0) : risk f x = 0 := by
  rw [risk, slope, indicator_of_notMem (notMem_Ioi.mpr hx), abs_zero, mul_zero,
    Real.zero_rpow (by norm_num)]

theorem risk_indicator (f : ℝ → ℝ) :
    risk f = (Ioi 0).indicator fun x => (f x * |deriv f x|)^(2/3:ℝ) := funext fun x => by
  rcases le_or_gt x 0 with hx | hx
  · rw [risk_neg hx, indicator_of_notMem (notMem_Ioi.mpr hx)]
  · rw [risk_eq hx, indicator_of_mem (mem_Ioi.mpr hx)]

theorem halfLimit_eq (f : ℝ → ℝ) : halfLimit f = sharpC * ∫ x, risk f x := by
  rw [halfLimit, integral_Ici_eq_integral_Ioi, risk_indicator, integral_indicator measurableSet_Ioi]

/-! ### One window -/

/-- The lower bound with a factor close to one. -/
theorem win_lower_factor (h : HalfH1 f) (hFH : LineH1 F) (h0 : 0 ≤ o+W*(1/8))
    (hF : ∀ x ∈ Icc (o+W*(1/8)) (o+W*(7/8)), F x = ext f x) (hD : Dens φ γ) (hW : 0 < W)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*F (o+W*y))
    (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv F (o+W*y)) {ε ς : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hς : 0 < ς) : ∀ᶠ n : ℕ in atTop, ∃ Z, WinBelow f o W n Z ∧
      sharpC * (∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ)) - 22*ς ≤
        (1+3*ε) * ((n:ℝ)^(2/3:ℝ) * (W * ∫ X, Z X ∂sampleLaw n (tailLaw (cut f)))) := by
  obtain ⟨M, hM, hcm⟩ := win_compare_mean
  obtain ⟨δ, hδ, hcm⟩ := hcm h hFH h0 hF hD hW hφ hγ hς
  have hγ0 : 0 ≤ ∫ x in (0:ℝ)..1, γ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨T, k, η, hT, hk, hη, hη1, hkη, hTδ, e1, e2, e3⟩ :=
    params (S := 2 + ∫ x in (0:ℝ)..1, γ x ^ 2) (M := M) hγ0 hε hς hδ
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have hlim := (midSum_tendsto hD hT0 hk).sub (errors_tendsto hT0 (8*T/(ε*η^2)) (√(M*T*k))
    ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k) (16*√M) (3*(2 + ∫ x in (0:ℝ)..1, γ x ^ 2)*√T)
    (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2))
  have hlt : sharpC * (∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ)) - 22*ς <
      (∫ x in (1/4:ℝ)..3/4, modelRisk |γ x| (φ x) (1/k) (T*k)) / T -
        (8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k)) / T +
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, γ x ^ 2)*√T) / T +
        (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2) := by
    have h1 := mid_mesh_ge hD hT0 hk
    have h2 : 8*T/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k)) / T =
        8/(ε*η^2) * (√(M*T*k) * ((2 + ∫ x in (0:ℝ)..1, γ x ^ 2)/k)) := by field_simp
    have h3 : (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2) * (T:ℝ)^2 =
        2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)*T + 18*ς := by field_simp
    rw [h2, h3]
    linarith
  filter_upwards [hlim.eventually_const_lt hlt, hcm T k ε η hT hTδ hk hε hε1 hη hη1 hkη,
    eventually_gt_atTop 0] with n h1 ⟨Z, hZ, h2⟩ hn
  refine ⟨Z, hZ, ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT0 hn
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  refine h1.le.trans ?_
  rw [scaled_eq hn, ← sub_div, ← mul_div_assoc (1+3*ε)]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h3 : (2*η*(∫ x in (0:ℝ)..1, γ x ^ 2)/T + 18*ς/(T:ℝ)^2)*n/(blocks T n:ℝ)^2 =
      2*η*n/((blocks T n:ℝ)^2*T) * (∫ x in (0:ℝ)..1, γ x ^ 2) +
        9*n/((blocks T n:ℝ)*T)^2 * (2*ς) := by field_simp; ring
  rw [h3]
  linarith

/-- The constant on the window in terms of f. -/
theorem win_const (hFH : LineH1 F) (hW : 0 < W) (h0 : 0 ≤ o+W*(1/8))
    (hF : ∀ x ∈ Icc (o+W*(1/8)) (o+W*(7/8)), F x = ext f x)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*F (o+W*y))
    (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv F (o+W*y)) :
    ∫ y in (1/4:ℝ)..3/4, (φ y * |γ y|)^(2/3:ℝ) =
      W * ∫ x in o+W*(1/4)..o+W*(3/4), risk f x := by
  rw [mid_const hFH hW hφ hγ]
  refine congrArg _ (intervalIntegral.integral_congr fun x hx => ?_)
  rw [uIcc_of_le (by linarith)] at hx
  have hx1 : x ∈ Ioo (o+W*(1/8)) (o+W*(7/8)) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx0 := h0.trans_lt hx1.1
  simp only [risk_eq hx0, deriv_agree h0 hF hx1, hF x (Ioo_subset_Icc_self hx1), ext_eq hx0.le]

/-- **Lower bound on one window.** -/
theorem win_lower (h : HalfH1 f) (hW : 0 < W) (h0 : 0 < o+W*(1/8)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ Z, WinBelow f o W n Z ∧
      sharpC * (∫ x in o+W*(1/4)..o+W*(3/4), risk f x) - ε ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, Z X ∂sampleLaw n (tailLaw (cut f)) := by
  obtain ⟨F, hFH, hF⟩ := exists_line h (show o+W*(1/8) ≤ o+W*(7/8) by linarith) h0
    (ext_mass h (by linarith) (by linarith))
  obtain ⟨φ, γ, hD, hφ, hγ⟩ := exists_embed hFH o hW
  have hc := win_const hFH hW h0.le hF hφ hγ
  set Λ := sharpC * (∫ x in o+W*(1/4)..o+W*(3/4), risk f x) with hΛe
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg
    (intervalIntegral.integral_nonneg_of_forall (by linarith) (risk_nn h))
  let e := min (1/3) (ε/(6*(Λ+1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : 6*(e*Λ) ≤ ε := by
    have h1 : e ≤ ε/(6*(Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [win_lower_factor h hFH h0.le hF hD hW hφ hγ he (min_le_left _ _)
    (show 0 < W*(ε/44) by positivity)] with n ⟨Z, hZ, h1⟩
  refine ⟨Z, hZ, ?_⟩
  rw [hc] at h1
  have h1' : W*(Λ - ε/2) ≤ W*((1+3*e) *
      ((n:ℝ)^(2/3:ℝ) * ∫ X, Z X ∂sampleLaw n (tailLaw (cut f)))) := by
    rw [hΛe]; linarith
  have h1 := le_of_mul_le_mul_left h1' hW
  by_contra! h2
  have h3 := mul_le_mul_of_nonneg_left (h2.le.trans (sub_le_self Λ hε.le)) he.le
  linarith

/-! ### All windows -/

/-- Dyadic windows carry almost all of the limit. -/
theorem exists_dyadic (h : HalfH1 f) {ε : ℝ} (hε : 0 < ε) : ∃ (a : ℝ) (m : ℕ), 0 < a ∧
    halfLimit f - ε < sharpC * ∫ x in a..2^m*a, risk f x := by
  have hi := risk_int h
  have hp : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h1 : Tendsto (fun k : ℕ => ∫ x in (0:ℝ)..2^k, risk f x) atTop (𝓝 (∫ x, risk f x)) := by
    have h2 := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn hp
    have h3 : ∫ x in Ioi 0, risk f x = ∫ x, risk f x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => risk_neg (not_lt.mp hx)
    rwa [h3] at h2
  have h2 : Tendsto (fun k : ℕ => ∫ x in (0:ℝ)..((2:ℝ)^k)⁻¹, risk f x) atTop (𝓝 0) := by
    have hc := (intervalIntegral.continuous_primitive
      (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0).tendsto 0
    rw [intervalIntegral.integral_same] at hc
    exact hc.comp (tendsto_inv_atTop_zero.comp hp)
  have h3 := (h1.sub h2).const_mul sharpC
  rw [sub_zero, ← halfLimit_eq] at h3
  obtain ⟨k, hk⟩ := (h3.eventually_const_lt (sub_lt_self _ hε)).exists
  refine ⟨((2:ℝ)^k)⁻¹, 2*k, by positivity, ?_⟩
  rw [intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable] at hk
  have e : (2:ℝ)^(2*k)*((2:ℝ)^k)⁻¹ = 2^k := by rw [two_mul, pow_add]; field_simp
  rwa [e]

/-- **Lower bound on the half-line.** -/
theorem half_lower (h : HalfH1 f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, halfLimit f - ε ≤
    (n:ℝ)^(2/3:ℝ) * ∫ X, halfOracle f X ∂sampleLaw n (tailLaw (cut f)) := by
  obtain ⟨a, m, ha, ham⟩ := exists_dyadic h (half_pos hε)
  have hη : 0 < ε/(2*(m+1)) := by positivity
  have hw (j : ℕ) := win_lower h (o := 2^j*a/2) (W := 2*(2^j*a)) (by positivity) (by positivity) hη
  have e1 (j : ℕ) : 2^j*a/2 + 2*(2^j*a)*(1/4) = 2^j*a := by ring
  have e2 (j : ℕ) : 2^j*a/2 + 2*(2^j*a)*(3/4) = 2^(j+1)*a := by ring
  filter_upwards [(Finset.eventually_all (Finset.range m)).mpr fun j _ => hw j] with n hn
  choose! Z hZ hZe using hn
  simp only [e1, e2] at hZe
  have hi : Integrable (fun X => ∑ j ∈ Finset.range m, Z j X) (sampleLaw n (tailLaw (cut f))) :=
    integrable_finsetSum _ fun j hj => (hZ j hj).1
  have h1 : ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)),
      ∑ j ∈ Finset.range m, Z j X ≤ halfOracle f X := by
    filter_upwards [(Finset.eventually_all (Finset.range m)).mpr fun j hj => (hZ j hj).2,
      sample_pos h n] with X hX hX0
    obtain ⟨B₀, hB₀⟩ := exists_halfFit fun i => (hX0 i).le
    have : Nonempty {B : Bins // HalfFit X B} := ⟨⟨B₀, hB₀⟩⟩
    refine le_ciInf fun B => ?_
    have hB := B.2
    rw [halfLoss_eq f hB]
    have hBi := half_err_integrable h hB.1
    refine (Finset.sum_le_sum fun j hj => hX j hj B.1 hB.1).trans ?_
    simp only [winLoss, e1, e2]
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (2:ℝ)^j*a)
      fun j _ => hBi.intervalIntegrable]
    refine interval_le_integral hBi (fun _ => sq_nonneg _) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.zero_le m)) ha.le
  have h2 := integral_mono_ae hi (halfOracle_integrable h n) h1
  rw [integral_finsetSum _ fun j hj => (hZ j hj).1] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)
  rw [Finset.mul_sum] at h3
  have h4 := (Finset.sum_le_sum hZe).trans h3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (2:ℝ)^j*a) fun j _ => (risk_int h).intervalIntegrable, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, pow_zero, one_mul] at h4
  have h5 : (m:ℝ)*(ε/(2*(m+1))) ≤ ε/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end OracleCount.HalfRisk
