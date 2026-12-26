module
public import Penalised.FastPower
import Mathlib.Tactic

/-! Bounds for truth-first density power divergences including zero fitted heights. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real Set

abbrev powerDev (γ x y : ℝ) := Bias.residual (Bias.phi γ) (Bias.psi γ) x y

variable {γ x y z m U K : ℝ}

theorem power_formula (hg : 0 < γ) (hy : 0 ≤ y) :
    powerDev γ x y = 2/(γ*(1+γ)) *
      (x^(1+γ) + γ*y^(1+γ) - (1+γ)*x*y^γ) := by
  have he : y^(1+γ) = y*y^γ := by
    rcases hy.eq_or_lt with h|h
    · rw [← h,zero_rpow (by positivity : 1+γ ≠ 0),zero_mul]
    rw [rpow_add h,rpow_one]
  simp only [powerDev,Bias.residual,Bias.phi,Bias.psi,hg.ne',↓reduceIte,he]
  ring

theorem power_nonneg (hg : 0 < γ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ powerDev γ x y := by
  rcases hy.eq_or_lt with h|h
  · rw [power_formula hg hy,← h,zero_rpow hg.ne',zero_rpow (by positivity : 1+γ ≠ 0)]
    simp only [mul_zero,add_zero,sub_zero]
    positivity
  simpa using Bias.curvature hg.le hx h (k := 0) (fun z hz =>
    rpow_nonneg ((lt_min hx h).trans_le hz.1).le _)

theorem power_crude (hg : 0 < γ) {N : ℝ} (hn : 1 ≤ N)
    {k : ℕ} (hk : γ ≤ (k:ℝ)) (hx : x ∈ Icc 0 N) (hy : y ∈ Icc 0 N) :
    powerDev γ x y ≤ (2/(γ*(1+γ))*(1+γ))*N^(k+1) := by
  have bound (t : ℝ) (ht : t ∈ Icc 0 N) : t^(1+γ) ≤ N^(k+1) := by
    rw [← rpow_natCast]
    refine (rpow_le_rpow ht.1 ht.2 (by positivity : 0 ≤ 1+γ)).trans
      (rpow_le_rpow_of_exponent_le hn ?_)
    push_cast
    linarith
  rw [power_formula hg hy.1,mul_assoc _ (1+γ) (N^(k+1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hxx := hx.1
  have := hy.1
  linarith only [bound _ hx,mul_le_mul_of_nonneg_left (bound _ hy) hg.le,
    show 0 ≤ (1+γ)*x*y^γ by positivity]

theorem curvature_cap (hm : 0 < m) (hu : m ≤ U) (γ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc m U, x^(γ-1) ≤ K := by
  have hc : ContinuousOn (fun t : ℝ => t^(γ-1)) (Icc m U) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (hm.trans_le ht.1).ne'
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu) hc
  exact ⟨_,rpow_pos_of_pos (hm.trans_le hx.1) _,fun _ ht => hmax ht⟩

theorem power_quadratic (hg : 0 ≤ γ) (hm : 0 < m)
    (hk : ∀ t ∈ Icc m U, t^(γ-1) ≤ K) (hx : x ∈ Icc m U) (hy : y ∈ Icc m U) :
    powerDev γ x y ≤ K*(x-y)^2 :=
  Bias.upper_curvature hg (hm.trans_le hx.1) (hm.trans_le hy.1)
    (fun t ht => hk t (uIcc_subset_Icc hx hy ht))

/-- Moving the second argument on a fixed positive compact interval. -/
theorem power_move (hg : 0 ≤ γ) (hm : 0 < m) (hK : 0 < K)
    (hk : ∀ t ∈ Icc m U, t^(γ-1) ≤ K) (hx : x ∈ Icc m U)
    (hy : y ∈ Icc m U) (hz : z ∈ Icc m U) :
    |powerDev γ x z - powerDev γ x y| ≤ (2*K*U)*|z-y| := by
  let F := fun t => powerDev γ x t
  let G := fun t => -(2*t^(γ-1))*(x-t)
  have hd (t) (ht : t ∈ uIcc z y) : HasDerivAt F (G t) t := by
    have hp := hm.trans_le (uIcc_subset_Icc hz hy ht).1
    have h := ((hasDerivAt_const t (Bias.phi γ x)).sub (Bias.phi_deriv hp γ)).sub
      ((Bias.psi_deriv hg hp).mul ((hasDerivAt_const t x).sub (hasDerivAt_id' t)))
    convert h using 1
    · rfl
    simp [G]
  have hb (t) (ht : t ∈ uIcc z y) : ‖G t‖ ≤ 2*K*U := by
    have ht' := uIcc_subset_Icc hz hy ht
    have hp := hm.trans_le ht'.1
    unfold G
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*t^(γ-1))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk _ ht') (by norm_num))
      (abs_le.mpr ⟨by linarith [ht'.2,hx.1],by linarith [hx.2]⟩)
      (abs_nonneg _) (by positivity)
  simpa [Real.norm_eq_abs,F] using
    (convex_uIcc z y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hb (right_mem_uIcc) (left_mem_uIcc)

end OracleCount.Penalised.Extreme.Fast
