import RandomCuts.Chance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A small shift of a normal variable does not matter for even functions

If G is even, bounded by M and zero outside [-ρ,ρ], the means of G(mζ+α) and of G(ζ) for a standard normal ζ
differ by at most a constant times Mρ(1+ρ²)(α² + |m-1|). The shift enters by its square. This replaces the
symmetry argument of oracle/notes/window-cuts.md for the ends of a bin. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts

variable {m α ρ M u t y : ℝ} {G : ℝ → ℝ}

/-- The second difference of exp(-u²/2). -/
theorem second (u t : ℝ) : |Real.exp (-(u-t)^2/2) + Real.exp (-(u+t)^2/2) - 2*Real.exp (-u^2/2)| ≤ 4*t^2 := by
  have e1 : ∀ x : ℝ, Real.exp (-x^2/2) ≤ 1 := fun x => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have p1 : ∀ x : ℝ, 0 < Real.exp (-x^2/2) := fun x => Real.exp_pos _
  have h : Real.exp (-(u-t)^2/2) + Real.exp (-(u+t)^2/2) =
      Real.exp (-u^2/2) * (Real.exp (-t^2/2) * (2*Real.cosh (u*t))) := by
    rw [Real.cosh_eq]
    have a1 : Real.exp (-(u-t)^2/2) = Real.exp (-u^2/2) * Real.exp (-t^2/2) * Real.exp (u*t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have a2 : Real.exp (-(u+t)^2/2) = Real.exp (-u^2/2) * Real.exp (-t^2/2) * Real.exp (-(u*t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [a1, a2]; ring
  have lo : -(4*t^2) ≤ Real.exp (-(u-t)^2/2) + Real.exp (-(u+t)^2/2) - 2*Real.exp (-u^2/2) := by
    rw [h]
    have c := Real.one_le_cosh (u*t)
    have d := Real.add_one_le_exp (-t^2/2)
    have b1 := e1 u
    have b2 := p1 u
    have b3 := p1 t
    have : Real.exp (-t^2/2) * 2 ≤ Real.exp (-t^2/2) * (2*Real.cosh (u*t)) := by gcongr; linarith
    have : Real.exp (-u^2/2) * (Real.exp (-t^2/2) * 2) ≤ Real.exp (-u^2/2) * (Real.exp (-t^2/2) * (2*Real.cosh (u*t))) := by gcongr
    nlinarith [sq_nonneg t]
  have up : Real.exp (-(u-t)^2/2) + Real.exp (-(u+t)^2/2) - 2*Real.exp (-u^2/2) ≤ 4*t^2 := by
    rcases le_total (1/2) (t^2) with ht | ht
    · linarith [e1 (u-t), e1 (u+t), p1 u]
    · rw [h]
      have c := Real.cosh_le_exp_half_sq (u*t)
      set v := u^2*t^2/2
      have hv : 0 ≤ v := by positivity
      have b3 := e1 t
      have k1 : Real.exp (-t^2/2) * (2*Real.cosh (u*t)) ≤ 1*(2*Real.exp v) := by
        have : (u*t)^2/2 = v := by simp only [v]; ring
        rw [this] at c
        have := Real.cosh_pos (u*t)
        gcongr
      have k2 : Real.exp v - 1 ≤ v*Real.exp v := by
        have := Real.add_one_le_exp (-v)
        have e : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos v]
      have k3 : Real.exp (-u^2/2) * Real.exp v ≤ Real.exp (-(u^2/4)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; simp only [v]; nlinarith [sq_nonneg u]
      have k4 : u^2/4*Real.exp (-(u^2/4)) ≤ 1 := by
        have := Real.add_one_le_exp (u^2/4)
        have e : Real.exp (-(u^2/4)) * Real.exp (u^2/4) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-(u^2/4))]
      have k5 : Real.exp (-u^2/2) * (Real.exp (-t^2/2) * (2*Real.cosh (u*t))) ≤ Real.exp (-u^2/2) * (1*(2*Real.exp v)) :=
        mul_le_mul_of_nonneg_left k1 (p1 u).le
      have k6 : Real.exp (-u^2/2) * (Real.exp v - 1) ≤ v * Real.exp (-(u^2/4)) := by
        calc _ ≤ Real.exp (-u^2/2) * (v*Real.exp v) := mul_le_mul_of_nonneg_left k2 (p1 u).le
          _ = v*(Real.exp (-u^2/2) * Real.exp v) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left k3 hv
      have k7 : v * Real.exp (-(u^2/4)) ≤ 2*t^2 := by
        have : v * Real.exp (-(u^2/4)) = 2*t^2*(u^2/4*Real.exp (-(u^2/4))) := by simp only [v]; ring
        rw [this]; nlinarith [sq_nonneg t]
      linarith
  exact abs_le.mpr ⟨lo, up⟩

/-- The effect of the scale on [-ρ,ρ]. -/
theorem scale_dens (hm : |m-1| ≤ 1/2) (hy : |y| ≤ ρ) :
    |m⁻¹*Real.exp (-(m⁻¹*y)^2/2) - Real.exp (-y^2/2)| ≤ (2+3*ρ^2)*|m-1| := by
  have hm' := abs_le.mp hm
  have m0 : 1/2 ≤ m := by linarith
  have mi : m⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have mp : 0 < m⁻¹ := by positivity
  have h1 : |m⁻¹ - 1| ≤ 2*|m-1| := by
    have : m⁻¹ - 1 = -(m⁻¹*(m-1)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos mp]; gcongr
  have ex {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : |Real.exp (-A) - Real.exp (-B)| ≤ |A-B| := by
    wlog h : A ≤ B generalizing A B
    · rw [abs_sub_comm, abs_sub_comm A]; exact this hB hA (le_of_not_ge h)
    have k := Real.add_one_le_exp (-(B-A))
    have e : Real.exp (-B) = Real.exp (-A) * Real.exp (-(B-A)) := by rw [← Real.exp_add]; congr 1; ring
    have k2 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have k3 : Real.exp (-(B-A)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by rw [e]; nlinarith [Real.exp_pos (-A)]), abs_of_nonpos (by linarith), e]
    nlinarith [Real.exp_pos (-A)]
  have h2 : |Real.exp (-(m⁻¹*y)^2/2) - Real.exp (-y^2/2)| ≤ 3*ρ^2*|m-1| := by
    have := ex (A := (m⁻¹*y)^2/2) (B := y^2/2) (by positivity) (by positivity)
    rw [show -(m⁻¹*y)^2/2 = -((m⁻¹*y)^2/2) by ring, show -y^2/2 = -(y^2/2) by ring]
    refine this.trans ?_
    have e : (m⁻¹*y)^2/2 - y^2/2 = y^2/2*((m⁻¹-1)*(m⁻¹+1)) := by ring
    have hy2 : y^2 ≤ ρ^2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y^2/2), abs_of_pos (by linarith : 0 < m⁻¹+1)]
    calc y^2/2*(|m⁻¹-1| * (m⁻¹+1)) ≤ ρ^2/2*((2*|m-1|) * 3) := by gcongr; linarith
      _ = _ := by ring
  have h3 : m⁻¹*Real.exp (-(m⁻¹*y)^2/2) - Real.exp (-y^2/2) =
      (m⁻¹-1)*Real.exp (-(m⁻¹*y)^2/2) + (Real.exp (-(m⁻¹*y)^2/2) - Real.exp (-y^2/2)) := by ring
  have h4 : Real.exp (-(m⁻¹*y)^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (m⁻¹*y)])
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have : |m⁻¹-1| * Real.exp (-(m⁻¹*y)^2/2) ≤ (2*|m-1|)*1 := by gcongr
  linarith

theorem dens_exp (x : ℝ) : dens x = (√(2*Real.pi))⁻¹ * Real.exp (-x^2/2) := by
  rw [dens_eq]; congr 2; ring

/-- The mean of G(mζ+α) as an integral over the value. -/
theorem moved (hm : 0 < m) (G : ℝ → ℝ) (α : ℝ) :
    ∫ z, G (m*z+α) ∂nor = ∫ y, m⁻¹*dens (m⁻¹*y-m⁻¹*α) * G y := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let g : ℝ → ℝ := fun y => dens (m⁻¹*y-m⁻¹*α) * G y
  have e (z : ℝ) : dens z • G (m*z+α) = (fun y => g (y+α)) (m*z) := by
    simp only [g, smul_eq_mul]; congr 2; field_simp; ring
  simp only [e]
  rw [Measure.integral_comp_mul_left (fun y => g (y+α)) m, integral_add_right_eq_self g α, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hm), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [g]; ring

/-- **Even functions see a shift only through its square.** -/
theorem even_shift (hG : Measurable G) (he : ∀ y, G (-y) = G y) (hρ : 0 ≤ ρ) (hM : ∀ y, |G y| ≤ M)
    (h0 : ∀ y, ρ < |y| → G y = 0) (hm : |m-1| ≤ 1/2) :
    |∫ z, G (m*z+α) ∂nor - ∫ z, G z ∂nor| ≤ 13*M*ρ*(1+ρ^2)*(α^2+|m-1|) := by
  have hm' := abs_le.mp hm
  have m0 : 0 < m := by linarith
  have mi : m⁻¹ ≤ 2 := by rw [inv_le_comm₀ m0 two_pos]; linarith
  have mp : 0 < m⁻¹ := by positivity
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hi (φ : ℝ → ℝ) (hφ : Continuous φ) : Integrable fun y => φ y * G y := by
    have h1 : IntegrableOn (fun y => φ y * G y) (Icc (-ρ) ρ) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-ρ) ρ) hφ.continuousOn
      refine Integrable.mono' (integrable_const (B*M)) (hφ.measurable.mul hG).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y hy => ?_))
      rw [norm_mul]
      exact mul_le_mul (hB y hy) (hM y) (norm_nonneg _) ((norm_nonneg _).trans (hB y hy))
    refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).mp h1
    by_contra h
    refine hy ?_
    have : ρ < |y| := by rw [← not_le, abs_le]; exact h
    simp [h0 y this]
  have c1 (s : ℝ) : Continuous fun y : ℝ => m⁻¹*dens (m⁻¹*y-m⁻¹*s) :=
    continuous_const.mul (dens_cont.comp (by fun_prop))
  have flip : ∫ y, m⁻¹*dens (m⁻¹*y-m⁻¹*α) * G y = ∫ y, m⁻¹*dens (m⁻¹*y-m⁻¹*(-α)) * G y := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [he]
    have : dens (m⁻¹*(-y)-m⁻¹*α) = dens (m⁻¹*y-m⁻¹*(-α)) := by
      rw [dens_eq, dens_eq]; congr 3; ring
    rw [this]
  have base : ∫ z, G z ∂nor = ∫ y, dens y * G y := integral_gaussianReal_eq_integral_smul one_ne_zero
  have key : 2*(∫ z, G (m*z+α) ∂nor - ∫ z, G z ∂nor) =
      ∫ y in Icc (-ρ) ρ, (m⁻¹*dens (m⁻¹*y-m⁻¹*α) + m⁻¹*dens (m⁻¹*y-m⁻¹*(-α)) - 2*dens y) * G y := by
    have s1 := integral_add (hi _ (c1 α)) (hi _ (c1 (-α)))
    have s2 := integral_sub ((hi _ (c1 α)).add (hi _ (c1 (-α)))) ((hi _ dens_cont).const_mul 2)
    simp only [Pi.add_apply] at s2
    rw [integral_const_mul, s1, ← flip, ← moved m0, ← base] at s2
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_]
    · rw [mul_sub, two_mul]
      refine s2.symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      simp only []; ring
    · have : ρ < |y| := by rw [← not_le, abs_le]; exact hy
      simp [h0 y this]
  have pt : ∀ y ∈ Icc (-ρ) ρ, ‖(m⁻¹*dens (m⁻¹*y-m⁻¹*α) + m⁻¹*dens (m⁻¹*y-m⁻¹*(-α)) - 2*dens y) * G y‖ ≤
      2/5*(32*α^2 + 2*(2+3*ρ^2)*|m-1|)*M := by
    intro y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have k0 : (√(2*Real.pi))⁻¹ ≤ 2/5 := by have := dens_le 0; rwa [dens_eq, show -((0:ℝ)^2/2) = 0 by norm_num, Real.exp_zero, mul_one] at this
    have k1 := second (m⁻¹*y) (m⁻¹*α)
    have k2 := scale_dens (y := y) hm (abs_le.mpr hy)
    have e : m⁻¹*dens (m⁻¹*y-m⁻¹*α) + m⁻¹*dens (m⁻¹*y-m⁻¹*(-α)) - 2*dens y = (√(2*Real.pi))⁻¹*
        (m⁻¹*(Real.exp (-(m⁻¹*y-m⁻¹*α)^2/2) + Real.exp (-(m⁻¹*y+m⁻¹*α)^2/2) - 2*Real.exp (-(m⁻¹*y)^2/2)) +
          2*(m⁻¹*Real.exp (-(m⁻¹*y)^2/2) - Real.exp (-y^2/2))) := by
      rw [dens_exp, dens_exp, dens_exp, show m⁻¹*y-m⁻¹*(-α) = m⁻¹*y+m⁻¹*α by ring]; ring
    refine mul_le_mul ?_ (hM y) (abs_nonneg _) (by positivity)
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < (√(2*Real.pi))⁻¹)]
    refine mul_le_mul k0 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_mul, abs_of_pos mp, abs_two]
    have j1 := mul_le_mul mi k1 (abs_nonneg _) two_pos.le
    have j2 : (m⁻¹*α)^2 ≤ 4*α^2 := by rw [mul_pow]; gcongr; nlinarith
    linarith
  have fin := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-ρ) ρ) (by simp) pt
  rw [← key, Real.norm_eq_abs, abs_mul, abs_two, Real.volume_real_Icc_of_le (by linarith)] at fin
  have pos := abs_nonneg (m-1)
  have : 2/5*(32*α^2 + 2*(2+3*ρ^2)*|m-1|)*M*(ρ-(-ρ)) ≤ 2*(13*M*ρ*(1+ρ^2)*(α^2+|m-1|)) := by
    have : 2*(13*M*ρ*(1+ρ^2)*(α^2+|m-1|)) - 2/5*(32*α^2 + 2*(2+3*ρ^2)*|m-1|)*M*(ρ-(-ρ)) =
      M*ρ*((26*(1+ρ^2)-128/5)*α^2 + (26*(1+ρ^2) - 8/5*(2+3*ρ^2))*|m-1|) := by ring
    have q1 : 0 ≤ 26*(1+ρ^2)-128/5 := by nlinarith [sq_nonneg ρ]
    have q2 : 0 ≤ 26*(1+ρ^2) - 8/5*(2+3*ρ^2) := by nlinarith [sq_nonneg ρ]
    have : 0 ≤ M*ρ*((26*(1+ρ^2)-128/5)*α^2 + (26*(1+ρ^2) - 8/5*(2+3*ρ^2))*|m-1|) := by positivity
    linarith
  linarith

end OracleCount.RandomCuts.WindowCuts
