module

public import Information.SharpLowFine
public import Information.PoissonFloor
import Mathlib.Tactic

@[expose] public section

/-! # Blocks shrinking to a point of differentiability satisfy `Loc` -/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

theorem densLaw_ext (f : ℝ → ℝ) : densLaw (ext f) = densLaw f := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [ext_eq (Ioc_subset_Icc_self hx)]

theorem dens_mass (hf : H1Density f) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (densLaw f).real (Ico u v) = prim (ext f) v - prim (ext f) u := by
  rw [← densLaw_ext]; exact densLaw_Ico hf.dens hu huv hv

theorem loc_eventually (hf : H1Density f) {x d t₀ : ℝ} (hd : HasDerivAt (ext f) d x)
    (hf0 : 0 < ext f x) (ht : 0 < t₀) (ht3 : t₀^3*d^2 = 6*ext f x) {σ L : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≤ 1/4) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ x → x < b → b ≤ 1 → widthScale n*(b-a) ≤ L →
      Loc (densLaw f) (fun u v => bias (ext f) u v) n (widthScale n) (ext f x) t₀ σ a b := by
  set f₀ := ext f x
  have hc := hf.dens.cont
  -- slope error
  obtain ⟨κ,hκ,hκ1⟩ : ∃ κ : ℝ, 0 < κ ∧ (4*|d| *κ+4*κ^2)*L^2 ≤ f₀*σ/t₀ := by
    have hc : Continuous (fun t : ℝ => (4*|d| *t + 4*t^2)*L^2) := by fun_prop
    have he := (hc.tendsto 0).eventually (gt_mem_nhds (by simp; positivity :
      (fun t : ℝ => (4*|d| *t + 4*t^2)*L^2) 0 < f₀*σ/t₀))
    obtain ⟨t,ht,h⟩ := (Eventually.and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)
      (he.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,ht,le_of_lt h⟩
  obtain ⟨ρ₁,hρ₁,h1⟩ := Metric.eventually_nhds_iff.mp (hasDerivAt_iff_isLittleO.mp hd |>.def hκ)
  obtain ⟨ρ₂,hρ₂,h2⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) (σ*f₀) (by positivity)
  have e1 : ∀ᶠ n : ℕ in atTop, L/min ρ₁ ρ₂ < widthScale n := scale_top.eventually_gt_atTop _
  have e2 : ∀ᶠ n : ℕ in atTop, 10/(σ*f₀*t₀) < widthScale n := scale_top.eventually_gt_atTop _
  have e3 : ∀ᶠ n : ℕ in atTop, 1 < widthScale n := scale_top.eventually_gt_atTop _
  filter_upwards [e1,e2,e3,eventually_gt_atTop 0] with n h3 h4 h5 hn a b ha hax hxb hb hw
  have hm : 0 < widthScale n := by linarith
  have hab : a < b := by linarith
  have hba := sub_pos.mpr hab
  have hbr : b-a < min ρ₁ ρ₂ := by
    rw [div_lt_iff₀ (by positivity)] at h3
    exact lt_of_mul_lt_mul_left (hw.trans_lt h3) hm.le
  have hdist {y : ℝ} (h : a ≤ y) (h' : y ≤ b) : |y-x| ≤ b-a := abs_le.mpr ⟨by linarith,by linarith⟩
  have hval {y : ℝ} (h : a ≤ y) (h' : y ≤ b) : |ext f y - f₀| ≤ σ*f₀ :=
    (h2 ((hdist h h').trans_lt (hbr.trans_le (min_le_right _ _)))).le
  refine ⟨hn,hm,hf0,ht,hσ,hσ1,ha,hab,hb,⟨mul_nonneg (by linarith) hf0.le,?_⟩,?_,?_⟩
  · intro u v hu huv hv
    rw [dens_mass hf (ha.trans hu) huv (hv.trans hb), prim_sub hc]
    have i1 := hc.intervalIntegrable (μ := volume) u v
    have k1 := intervalIntegral.integral_mono_on huv (intervalIntegrable_const (c := (1-σ)*f₀)) i1
      fun y hy => by linarith [(abs_le.mp (hval (hu.trans hy.1) (hy.2.trans hv))).1]
    have k2 := intervalIntegral.integral_mono_on huv i1 (intervalIntegrable_const (c := (1+σ)*f₀))
      fun y hy => by linarith [(abs_le.mp (hval (hu.trans hy.1) (hy.2.trans hv))).2]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at k1 k2
    constructor <;> linarith
  · intro u v hu huv hv
    have hvu := sub_pos.mpr huv
    have hvb : v-u ≤ b-a := by linarith
    have hb' : ∀ y ∈ Icc u v, |ext f y - ((f₀ - d*x) + d*y)| ≤ κ*(b-a) := by
      intro y hy
      have hD := hdist (hu.trans hy.1) (hy.2.trans hv)
      have h := h1 (y := y) (hD.trans_lt (hbr.trans_le (min_le_left _ _)))
      simp only [Real.norm_eq_abs, smul_eq_mul] at h
      rw [show ext f y - ((f₀ - d*x) + d*y) = ext f y - f₀ - (y - x)*d by ring]
      exact h.trans (mul_le_mul_of_nonneg_left hD hκ.le)
    have hnear := (abs_le.mp (bias_near hc huv hb')).1
    set m := widthScale n
    have hm3 : (n:ℝ) = m^3 := (scale_cube n).symm
    have err : m^3*((v-u)*(2*|d| *(v-u)*(2*(κ*(b-a))) + (2*(κ*(b-a)))^2)) ≤ f₀*(σ*(m*(v-u)/t₀)) := by
      have b1 : (v-u)*(2*|d| *(v-u)*(2*(κ*(b-a))) + (2*(κ*(b-a)))^2) ≤
          (v-u)*((4*|d| *κ+4*κ^2)*(b-a)^2) := by
        refine mul_le_mul_of_nonneg_left ?_ hvu.le
        have : 2*|d| *(v-u)*(2*(κ*(b-a))) ≤ 2*|d| *(b-a)*(2*(κ*(b-a))) := by gcongr
        linarith
      calc _ ≤ m^3*((v-u)*((4*|d| *κ+4*κ^2)*(b-a)^2)) := by gcongr
        _ = m*(v-u)*((4*|d| *κ+4*κ^2)*(m*(b-a))^2) := by ring
        _ ≤ m*(v-u)*((4*|d| *κ+4*κ^2)*L^2) := by gcongr
        _ ≤ m*(v-u)*(f₀*σ/t₀) := by gcongr
        _ = _ := by ring
    have main : m^3*(d^2*(v-u)^3/12) = f₀*((m*(v-u)/t₀)^3/2) := by
      have : f₀ = t₀^3*d^2/6 := by linarith
      rw [this]; field_simp; ring
    rw [hm3]
    have := mul_le_mul_of_nonneg_left hnear (pow_pos hm 3).le
    linarith
  · have h6 : 10 < σ*f₀*t₀*widthScale n := by
      rw [div_lt_iff₀ (by positivity)] at h4; linarith
    have hm3 : (n:ℝ) = widthScale n^3 := (scale_cube n).symm
    calc 10*widthScale n ≤ (σ*f₀*t₀*widthScale n)*widthScale n := by gcongr
      _ = σ*f₀*t₀*widthScale n^2 := by ring
      _ ≤ σ*f₀*t₀*widthScale n^3 := by gcongr <;> first | exact h5.le | norm_num
      _ = σ*n*f₀*t₀ := by rw [hm3]; ring

end OracleCount.Information
