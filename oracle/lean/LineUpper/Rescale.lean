module

public import LineUpper.Piece
public import H1Counts.Public
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Rescaling a density on an interval. The energy of the rescaled conditional density is
w³/q² ∫ f'². It is bounded in terms of L alone when |f'| ≤ (L/w) f. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {u w q L : ℝ}

theorem exists_piece (hw : 0 < w) (hf : ∀ x ∈ Icc u (u+w), 0 ≤ f x)
    (hac : AbsolutelyContinuousOnInterval f u (u+w))
    (hsq : IntervalIntegrable (fun x => deriv f x ^ 2) volume u (u+w))
    (hq : (∫ x in u..u+w, f x) = q) (hq0 : 0 < q) :
    ∃ φ γ, Piece f u w q φ γ ∧
      (∫ x in (0:ℝ)..1, γ x ^ 2) = w^3/q^2*∫ x in u..u+w, deriv f x ^ 2 := by
  let ψ : ℝ → ℝ := fun x => w/q*f (u+w*x)
  let g : ℝ → ℝ := fun x => w^2/q*deriv f (u+w*x)
  have hle : u ≤ u+w := by linarith
  have hmem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : u+w*x ∈ Icc u (u+w) := by
    constructor <;> nlinarith [hx.1, hx.2]
  have e0 : u+w*0 = u := by ring
  have e1 : u+w*1 = u+w := by ring
  have hcomp {F : ℝ → ℝ} (hF : IntervalIntegrable F volume u (u+w)) :
      IntervalIntegrable (fun x => F (u+w*x)) volume 0 1 := by
    have h1 := (hF.comp_add_left u).comp_mul_left (c := w)
    simpa [hw.ne'] using h1
  have hgi : IntervalIntegrable g volume 0 1 := (hcomp hac.intervalIntegrable_deriv).const_mul _
  have hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 := by
    simp only [g, mul_pow]; exact (hcomp hsq).const_mul _
  have hftc (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ψ x = ψ 0 + ∫ t in (0:ℝ)..x, g t := by
    have h1 := (hac.mono (c := u) (d := u+w*x) (by
      rw [uIcc_of_le (hmem hx).1, uIcc_of_le hle]
      exact Icc_subset_Icc_right (hmem hx).2)).integral_deriv_eq_sub
    have h2 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := x) (deriv f) w u
    rw [e0, h1, smul_eq_mul] at h2
    simp only [g, ψ, e0]
    rw [intervalIntegral.integral_const_mul]
    have h3 : (∫ x in (0:ℝ)..x, deriv f (u+w*x)) = (f (u+w*x) - f u)/w := by
      rw [eq_div_iff hw.ne', ← h2]; ring
    rw [h3]; field_simp; ring
  obtain ⟨h1, h2⟩ := h1_iff.mpr ⟨g, hgi, hg2, hftc⟩
  have hD : H1Density ψ := by
    refine ⟨h1, h2, fun x hx => mul_nonneg (by positivity) (hf _ (hmem hx)), ?_⟩
    have h3 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f w u
    rw [e0, e1, hq, smul_eq_mul] at h3
    simp only [ψ]
    rw [intervalIntegral.integral_const_mul, div_mul_eq_mul_div, h3, div_self hq0.ne']
  refine ⟨_, _, ⟨hw, hq0, hD.dens, fun x hx => ?_⟩, ?_⟩
  · rw [ext_eq hx]; simp only [ψ]; field_simp
  · have hder (x : ℝ) : deriv ψ x = g x := by
      have h3 : deriv (fun x => f (u+w*x)) x = w*deriv f (u+w*x) := by
        have h4 := deriv_comp_mul_left w (fun y => f (u+y)) x
        rw [smul_eq_mul, deriv_comp_const_add] at h4
        exact h4
      simp only [ψ, g]
      rw [deriv_const_mul_field, h3]; ring
    have h3 : (∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv ψ) x ^ 2) = ∫ x in (0:ℝ)..1, g x ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le zero_le_one] at hx
      rw [indicator_of_mem hx, hder]
    rw [h3]
    have h4 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (fun x => deriv f x ^ 2) w u
    rw [e0, e1, smul_eq_mul] at h4
    simp only [g, mul_pow]
    rw [intervalIntegral.integral_const_mul, ← h4]
    field_simp

/-- When |f'| ≤ (L/w) f on an interval of length w, the rescaled energy is at most L² e^{2L}. -/
theorem energy_le (hw : 0 < w) (hL : 0 ≤ L) (hpos : ∀ x ∈ Icc u (u+w), 0 < f x)
    (hd : ∀ x ∈ Icc u (u+w), DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Icc u (u+w), |deriv f x| ≤ L/w*f x)
    (hsq : IntervalIntegrable (fun x => deriv f x ^ 2) volume u (u+w))
    (hq : (∫ x in u..u+w, f x) = q) :
    w^3/q^2*(∫ x in u..u+w, deriv f x ^ 2) ≤ L^2*Real.exp L^2 := by
  have hle : u ≤ u+w := by linarith
  have hc : ContinuousOn f (Icc u (u+w)) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hcomp {x y : ℝ} (hx : x ∈ Icc u (u+w)) (hy : y ∈ Icc u (u+w)) : f x ≤ Real.exp L*f y := by
    have h1 := (convex_Icc u (u+w)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L/w)
      (f := fun z => Real.log (f z)) (f' := fun z => deriv f z/f z)
      (fun z hz => ((hd z hz).hasDerivAt.log (hpos z hz).ne').hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos z hz), div_le_iff₀ (hpos z hz)]
        exact hb z hz) hy hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : |x-y| ≤ w := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h3 : L/w*|x-y| ≤ L := by
      calc _ ≤ L/w*w := by gcongr
        _ = L := by field_simp
    have h4 : Real.log (f x) ≤ L + Real.log (f y) := by linarith [le_abs_self (Real.log (f x) - Real.log (f y))]
    have h5 := Real.exp_le_exp.mpr h4
    rwa [Real.exp_add, Real.exp_log (hpos x hx), Real.exp_log (hpos y hy)] at h5
  have hfi : IntervalIntegrable f volume u (u+w) := by
    refine ContinuousOn.intervalIntegrable ?_; rwa [uIcc_of_le hle]
  have hsup {x : ℝ} (hx : x ∈ Icc u (u+w)) : w*f x ≤ Real.exp L*q := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hle (intervalIntegrable_const (c := f x))
      (hfi.const_mul (Real.exp L)) fun y hy => hcomp hx hy
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hq, smul_eq_mul] at h1
    linarith
  have hu : u ∈ Icc u (u+w) := ⟨le_rfl, hle⟩
  have hq0 : 0 < q := by
    have h1 := (mul_pos hw (hpos u hu)).trans_le (hsup hu)
    exact pos_of_mul_pos_right h1 (Real.exp_pos L).le
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hle hsq
    (intervalIntegrable_const (c := (L*(Real.exp L*q)/w^2)^2)) fun x hx => by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((hb x hx).trans ?_) 2
      calc L/w*f x = L*(w*f x)/w^2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsup hx) hL) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  calc _ ≤ w^3/q^2*((u+w-u)*(L*(Real.exp L*q)/w^2)^2) := by gcongr
    _ = _ := by field_simp; ring

end OracleCount
