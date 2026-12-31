module

public import EdgePlaces.ConjEnd
public import PhiFinite.LawFinal
import Mathlib.Tactic

/-! # Long menus: `ends_limit` with ψ = φ and p = 1/2

`placeRisk` is ∫ θ f φ(ν ρ/θ) (`placeRisk_curve`), and φ comes down to C like c r^(-1/2) (`menu_end`).
So √ν times the least excess tends to c I_{1/2}^(3/2) (`menus_least`), also over the densities ρ that
are bounded below by a positive number (`menus_least_placed`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight PhiFinite
variable {f ρ : ℝ → ℝ} {ν : ℝ}

open scoped Classical in
/-- φ(r) for r > 0, and ∞ without edges. -/
def menuCurve (r : ℝ) : ℝ≥0∞ := if 0 < r then ENNReal.ofReal (phi r) else ⊤

theorem menuCurve_pos {r : ℝ} (hr : 0 < r) : menuCurve r = ENNReal.ofReal (phi r) :=
  ite_eq_left hr

theorem sharpC_nonneg : 0 ≤ sharpC := by
  rw [← Budget.priceP_zero]; exact Budget.priceP_nonneg le_rfl

/-- **φ is a curve with p = 1/2.** -/
theorem menu_end : EndLaw menuCurve sharpC lawC (1/2) := by
  have hlim : Tendsto (fun r : ℝ => r^(1/2:ℝ) * ((menuCurve r).toReal - sharpC)) atTop
      (𝓝 lawC) := by
    refine phi_limit.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [menuCurve_pos hr, ENNReal.toReal_ofReal (GridGeneral.phi_nonneg hr), Real.sqrt_eq_rpow]
  refine ⟨sharpC_nonneg, lawC_pos, by norm_num, hlim, fun R => ?_,
    below_of_bias sharpC_nonneg hlim fun r hr => ?_⟩
  · -- divide the cells until there are at least M per unit of length
    obtain ⟨R₀, h1⟩ := eventually_atTop.1 (phi_limit.eventually_const_lt (half_lt_self lawC_pos))
    set M := max (max R R₀) 1
    have hM : 0 < M := one_pos.trans_le (le_max_right _ _)
    have hc := lawC_pos
    refine ⟨lawC/2/√(2*M), by positivity, fun r _ hr => ?_⟩
    unfold menuCurve
    split_ifs with h0
    · refine ENNReal.ofReal_le_ofReal ?_
      have hrM : r ≤ M := hr.trans ((le_max_left _ _).trans (le_max_left _ _))
      have hk : 0 < ⌈M/r⌉₊ := Nat.ceil_pos.2 (by positivity)
      have h2 : M ≤ ⌈M/r⌉₊ * r := (div_le_iff₀ h0).1 (Nat.le_ceil _)
      have h3 : ⌈M/r⌉₊ * r ≤ 2*M := by
        have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ M/r by positivity)).le h0.le
        rw [add_mul, div_mul_cancel₀ _ h0.ne', one_mul] at this
        linarith
      have h4 := h1 _ (((le_max_right _ _).trans (le_max_left _ _)).trans h2)
      have h5 : 0 < √(⌈M/r⌉₊ * r) := Real.sqrt_pos.2 (hM.trans_le h2)
      have h6 : lawC/2/√(2*M) ≤ lawC/2/√(⌈M/r⌉₊ * r) := by gcongr
      have h7 := (div_lt_iff₀' h5).2 h4
      linarith [phi_refine h0 hk]
    · exact le_top
  · rw [menuCurve_pos hr]; exact ENNReal.ofReal_le_ofReal (phi_le hr)

/-- The limit constant of a menu is ∫ θ f φ(ν ρ/θ). -/
theorem placeRisk_curve (h : H1Density f) (hν : 0 < ν) (hρ : Alloc ρ) :
    placeRisk f (deriv f) ρ ν = curveLoss f menuCurve fun x => ν * ρ x / theta f x := by
  refine lintegral_congr_ae ?_
  filter_upwards [h1_ae h, hρ.nonneg] with x h1 h2
  rcases (abs_nonneg (deriv f x)).eq_or_lt with h3 | h3
  · rw [← h3, placeCost_flat h1.1, theta, ← h3]; simp
  have hf : 0 < f x := h1.1.lt_of_ne' fun h4 => h3.ne' (h1.2 h4)
  have hθ : 0 < theta f x := unitOf_pos h3 hf
  rcases (mul_nonneg hν.le h2).eq_or_lt with h4 | h4
  · rw [← h4, placeCost_none h3 hf le_rfl, zero_div, menuCurve, ite_eq_right (lt_irrefl _),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
  · have h5 := gridC_phi h3 hf (div_pos h4 hθ)
    change gridC _ _ (1/(theta f x * _)) = theta f x * _ at h5
    rw [mul_div_cancel₀ _ hθ.ne'] at h5
    rw [placeCost_pos _ _ h4, menuCurve_pos (div_pos h4 hθ), ← ENNReal.ofReal_mul (by positivity), h5,
      mul_assoc]

theorem edgeInt_half (h : H1Density f) : (edgeInt f (1/2)).toReal = scoreJ f := by
  rw [← edgeW_integral h, scoreJ_eq]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [edgeW, scoreW]
  rw [mul_comm]; norm_num

theorem freeLoss_eq (h : H1Density f) (C : ℝ) :
    freeLoss f C = C * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [freeLoss, intervalIntegral.integral_of_le zero_le_one]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h1_ae h] with x ⟨h1, h2⟩
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
  · rcases (abs_nonneg (deriv f x)).eq_or_lt with h4 | h4
    · simp [theta, ← h4]
    · rw [mul_comm (f x) |deriv f x|]; exact unitOf_mul h4 h3

/-- **Long menus.** √ν times the least excess over all densities of allowed edges tends to
c I_{1/2}^(3/2), for every density f in H¹[0,1]. -/
theorem menus_least (h : H1Density f) :
    Tendsto (fun ν : ℝ => √ν * ((⨅ ρ : {ρ : ℝ → ℝ // Alloc ρ},
      placeRisk f (deriv f) ρ ν).toReal - freeConst f)) atTop (𝓝 (lawC * scoreJ f ^ (3/2:ℝ))) := by
  have h1 := ends_limit menu_end h (edgeInt_le_two h (by norm_num) (by norm_num))
  rw [edgeInt_half h, show (1:ℝ) + 1/2 = 3/2 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ν hν
  rw [freeLoss_eq h, Real.sqrt_eq_rpow, leastLoss,
    iInf_congr fun ρ : {ρ : ℝ → ℝ // Alloc ρ} => (placeRisk_curve h hν ρ.2).symm]
  rfl

/-- **The bound is attained by densities that are bounded below**, those of Theorem 5 on menus. -/
theorem menus_least_placed (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) {y : ℝ}
    (hy : lawC * scoreJ f ^ (3/2:ℝ) < y) : ∀ᶠ ν : ℝ in atTop, ∃ a > 0, ∃ ρ, Placement ρ a ∧
      placedConst f (deriv f) ρ ν ≤ freeConst f + y/√ν := by
  have hI := edgeInt_le_two (p := 1/2) h (by norm_num) (by norm_num)
  have h1 := ends_upper menu_end h hI (ENNReal.toReal_pos (edgeInt_pos h hne _) hI) (y := y)
    (by rw [edgeInt_half h, show (1:ℝ) + 1/2 = 3/2 by norm_num]; exact hy)
  filter_upwards [h1, eventually_gt_atTop 0] with ν ⟨ρ, hρ, h2, h3⟩ hν
  obtain ⟨a, ha, hP⟩ := h2 (by norm_num)
  have h4 : 0 ≤ freeConst f := by
    have := freeLoss_nonneg h sharpC_nonneg
    rwa [freeLoss_eq h] at this
  have h5 : 0 ≤ y := le_trans (mul_nonneg lawC_pos.le (Real.rpow_nonneg (by
    rw [← edgeInt_half h]; exact ENNReal.toReal_nonneg) _)) hy.le
  refine ⟨a, ha, ρ, hP, ?_⟩
  rw [← placeRisk_curve h hν hρ, h1_placeRisk_eq h hP ha hν, freeLoss_eq h, Real.rpow_neg hν.le,
    ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h4 (by positivity))).1 h3

end OracleCount.EdgePlaces
