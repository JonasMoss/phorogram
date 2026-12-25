module

public import Information.SharpLowGain
import Mathlib.Tactic

@[expose] public section

/-! # Choice of the parameters

With tilt θ = q⁴, blocks of scaled length q⁻⁶, exponent s₀ = q³ and cap 1/(2q³), all remainders
of `block_fine` are of smaller order than θ, uniformly over densities and optimal widths in a
compact range. -/

open Real Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information

theorem fine_value {f₀ R e η δ q σ X θ Θ φ : ℝ} {p : ℕ} (hf : 0 < f₀) (hfR : f₀ ≤ R) (hR : 1 ≤ R)
    (he : 0 < e) (hη : 0 < η) (hη1 : η ≤ 1/4) (hδ : 0 ≤ δ) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1/4) (hθ : θ = q^4) (hΘ0 : 0 ≤ Θ) (hΘ : Θ*(1+η) ≤ θ*(1+2*η))
    (hφ : φ = Θ*(1+η)*f₀) (hφ1 : φ ≤ 1/4) (hX1 : 1/(R*q^6) ≤ X) (hX2 : X ≤ 2*R/q^6)
    (c1 : 7*R^2*η ≤ e) (c2 : 400*R^2*δ ≤ e) (c3 : 640*R^2*(1/p) ≤ e)
    (c4 : 100*R^2*q ≤ e) (c5 : 40*((1+1/η)*(momC*(5/4*R)^4))*q ≤ e/2)
    (c6 : 3840*R*exp (375*R^3)*q ≤ e/2) (c7 : 10*σ*R*(12+R/q^6) ≤ q^4*e) :
    X*(3/2*f₀ - θ*(f₀^2/3+e)) ≤
      f₀*(X*(3/2+φ/3-(10*σ+φ*(20*δ+30*(1/p)))) - 4 - 24*φ) -
        φ*f₀*(1+σ)^2*(X*(2/3+1/p)) - φ*σ*f₀*X^2/2 - rm f₀ θ Θ η (q^3) (1/(2*q^3)) X := by
  have hR0 : 0 < R := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hX1
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hp1 : 1/(p:ℝ) ≤ 1 := by rw [div_le_one hp']; exact_mod_cast hp
  have hΘ2 : Θ ≤ 2*θ := by nlinarith
  have hφ0 : 0 ≤ φ := by rw [hφ]; positivity
  have hφθ : φ ≤ θ*(1+2*η)*f₀ := by rw [hφ]; gcongr
  have hφ2 : φ*f₀ ≤ 2*θ*R^2 := by
    calc φ*f₀ ≤ (θ*(1+2*η)*f₀)*f₀ := by gcongr
      _ ≤ (θ*2*R)*R := by gcongr; linarith
      _ = _ := by ring
  have t1 : (φ*f₀ - θ*f₀^2)/3 ≤ θ*e/10 := by
    have h1 : φ*f₀ ≤ θ*(1+2*η)*f₀*f₀ := by gcongr
    have h2 : θ*(2*η)*f₀^2 ≤ θ*(2*η)*R^2 := by gcongr
    have h3 := mul_le_mul_of_nonneg_left c1 hθ0.le
    nlinarith
  have t2 : 20*δ*(φ*f₀) ≤ θ*e/10 := by
    have h1 : 20*δ*(φ*f₀) ≤ 20*δ*(2*θ*R^2) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left c2 hθ0.le
    linarith
  have t3 : 32*(1/(p:ℝ))*(φ*f₀) ≤ θ*e/10 := by
    have h1 : 32*(1/(p:ℝ))*(φ*f₀) ≤ 32*(1/(p:ℝ))*(2*θ*R^2) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left c3 hθ0.le
    linarith
  have t4 : f₀*(4+24*φ) ≤ X*(θ*e/10) := by
    have h1 : f₀*(4+24*φ) ≤ R*10 := by gcongr; linarith
    have h2 : 1/(R*q^6)*(θ*(100*R^2*q)/10) ≤ X*(θ*e/10) := by gcongr
    have h3 : 1/(R*q^6)*(θ*(100*R^2*q)/10) = R*10/q := by rw [hθ]; field_simp; norm_num
    have h4 : R*10 ≤ R*10/q := le_div_self (by positivity) hq hq1
    linarith
  have t5 : rm f₀ θ Θ η (q^3) (1/(2*q^3)) X ≤ X*(θ*e/10) := by
    have hm := momC_pos
    have h1 : Θ/2*((1+1/η)*(X*(momC*(5/4*f₀)^4/(1/(2*q^3))^2))) ≤ X*(θ*e/20) := by
      have a1 : Θ/2*((1+1/η)*(X*(momC*(5/4*f₀)^4/(1/(2*q^3))^2))) ≤
          (2*θ)/2*((1+1/η)*(X*(momC*(5/4*R)^4/(1/(2*q^3))^2))) := by gcongr
      have a2 : (2*θ)/2*((1+1/η)*(X*(momC*(5/4*R)^4/(1/(2*q^3))^2))) =
          X*(θ*(4*((1+1/η)*(momC*(5/4*R)^4))*q^6)) := by field_simp; ring
      have a3 : 4*((1+1/η)*(momC*(5/4*R)^4))*q^6 ≤ 4*((1+1/η)*(momC*(5/4*R)^4))*q := by
        gcongr; exact pow_le_of_le_one hq.le hq1 (by norm_num)
      have a4 : 4*((1+1/η)*(momC*(5/4*R)^4))*q^6 ≤ e/20 := by
        have : 0 ≤ (1+1/η)*(momC*(5/4*R)^4)*q := by positivity
        linarith
      rw [a2] at a1
      refine a1.trans ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a4 hθ0.le) hX.le
      linarith
    have h2 : 48/θ*(Θ/q^3)^3*exp (20*(q^3)^2*(5/4*f₀)^2*(6*X)) ≤ X*(θ*e/20) := by
      have a1 : 20*(q^3)^2*(5/4*f₀)^2*(6*X) ≤ 375*R^3 := by
        calc _ ≤ 20*(q^3)^2*(5/4*R)^2*(6*(2*R/q^6)) := by gcongr
          _ = _ := by field_simp; norm_num
      have a2 : 48/θ*(Θ/q^3)^3*exp (20*(q^3)^2*(5/4*f₀)^2*(6*X)) ≤
          48/θ*((2*θ)/q^3)^3*exp (375*R^3) := by gcongr
      have a3 : 48/θ*((2*θ)/q^3)^3*exp (375*R^3) = 384/q*exp (375*R^3) := by
        rw [hθ]; field_simp; norm_num
      have a4 : 1/(R*q^6)*(θ*(3840*R*exp (375*R^3)*q)/10) ≤ X*(θ*(e/2)/10) := by gcongr
      have a5 : 1/(R*q^6)*(θ*(3840*R*exp (375*R^3)*q)/10) = 384/q*exp (375*R^3) := by
        rw [hθ]; field_simp; norm_num
      rw [a5] at a4
      rw [a3] at a2
      linarith
    unfold rm
    linarith
  have t6 : 10*σ*f₀ + φ*f₀*((1+σ)^2-1)*(2/3+1/p) + φ*σ*f₀*X/2 ≤ θ*e/10 := by
    have h1 : (1+σ)^2-1 ≤ 3*σ := by nlinarith
    have h0 : 0 ≤ (1+σ)^2-1 := by nlinarith
    have h2 : φ*f₀*((1+σ)^2-1)*(2/3+1/p) ≤ 1/4*R*(3*σ)*2 := by gcongr; linarith
    have h3 : φ*σ*f₀*X/2 ≤ 1/4*σ*R*(2*R/q^6)/2 := by gcongr
    have h4 : 10*σ*f₀ ≤ 10*σ*R := by gcongr
    have h5 : 1/4*σ*R*(2*R/q^6)/2 ≤ σ*R*(R/q^6) := by
      have : 0 ≤ σ*R*(R/q^6) := by positivity
      linarith [show 1/4*σ*R*(2*R/q^6)/2 = 1/4*(σ*R*(R/q^6)) by ring]
    rw [hθ]
    have : 0 < σ*R := by positivity
    linarith
  have tot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t1 t2) t3) t6) hX.le
  have hpos : 0 ≤ X*(1/(p:ℝ))*(φ*f₀) := by positivity
  have hXe : 0 ≤ X*(θ*e) := by positivity
  linarith

/-- The parameters that depend on the compact range and the accuracy, and the smallness of q. -/
theorem tune (R e θ₁ : ℝ) (hR : 1 ≤ R) (he : 0 < e) (hθ₁ : 0 < θ₁) :
    ∃ (η δ : ℝ) (p : ℕ), 0 < η ∧ η ≤ 1/4 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < p ∧
      7*R^2*η ≤ e ∧ 400*R^2*δ ≤ e ∧ 640*R^2*(1/p) ≤ e ∧
      ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ q ≤ 1/4 ∧ q^4 < θ₁ ∧ 100*R^2*q ≤ e ∧
        40*((1+1/η)*(momC*(5/4*R)^4))*q ≤ e/2 ∧ 3840*R*exp (375*R^3)*q ≤ e/2 ∧
        q^4*(θ₁/(θ₁-q^4))*(1+η) ≤ q^4*(1+2*η) ∧ q^4*(1+2*η)*R ≤ 1/4 ∧ q^4*(1+2*η)*R ≤ δ^2 := by
  have hR0 : 0 < R := by linarith
  obtain ⟨p,hp⟩ := exists_nat_gt (640*R^2/e)
  have hp' : (0:ℝ) < p := lt_trans (by positivity) hp
  refine ⟨min (1/4) (e/(7*R^2)), min (1/4) (e/(400*R^2)), p, by positivity, min_le_left _ _,
    by positivity, min_le_left _ _, by exact_mod_cast hp', ?_, ?_, ?_, ?_⟩
  · calc _ ≤ 7*R^2*(e/(7*R^2)) := by gcongr; exact min_le_right _ _
      _ = e := by field_simp
  · calc _ ≤ 400*R^2*(e/(400*R^2)) := by gcongr; exact min_le_right _ _
      _ = e := by field_simp
  · rw [mul_one_div, div_le_iff₀ hp']
    rw [div_lt_iff₀ he] at hp; linarith
  set η := min (1/4) (e/(7*R^2))
  set δ := min (1/4) (e/(400*R^2))
  have hη : 0 < η := by positivity
  have hδ : 0 < δ := by positivity
  have lin (C c : ℝ) (hc : 0 < c) : ∀ᶠ q : ℝ in 𝓝[>] 0, C*q < c :=
    (((by fun_prop : Continuous fun q : ℝ => C*q).tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hc))
  have four (C c : ℝ) (hc : 0 < c) : ∀ᶠ q : ℝ in 𝓝[>] 0, C*q^4 < c :=
    (((by fun_prop : Continuous fun q : ℝ => C*q^4).tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hc))
  filter_upwards [self_mem_nhdsWithin, lin 1 (1/4) (by norm_num), four 1 θ₁ hθ₁,
    lin (100*R^2) e he, lin (40*((1+1/η)*(momC*(5/4*R)^4))) (e/2) (by positivity),
    lin (3840*R*exp (375*R^3)) (e/2) (by positivity), four (1+2*η) (θ₁*η) (by positivity),
    four ((1+2*η)*R) (1/4) (by norm_num), four ((1+2*η)*R) (δ^2) (by positivity)]
    with q h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h1' : 0 < q := h1
  refine ⟨h1, by linarith, by linarith, h4.le, h5.le, h6.le, ?_, by linarith, by linarith⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

end OracleCount.Information
