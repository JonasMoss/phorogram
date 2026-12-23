module

public import ScoreWeight.Phi
public import ScoreWeight.Point

/-! # The lower bound for all densities of allowed knots

`low_all`: if φ(r) - C ≥ κ (r+M)^(-1/2) for all r > 0, then for large l every ρ has excess at least
(κ J^(3/2) - ε)/√l. How large l must be does not depend on ρ. The proof is weak duality at the price
κ A³/2 per knot, with A = √(J/l). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk GeneralPilot
variable {f ρ : ℝ → ℝ} {l κ M A ε : ℝ}

/-- The score weight with the factor lost where f is small. -/
def cutW (f : ℝ → ℝ) (A M x : ℝ) : ℝ := scoreW f x * cut (f x) A M

theorem cut_mem (b A : ℝ) (hM : 0 ≤ M) : 0 ≤ cut b A M ∧ cut b A M ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem cutW_aesm (h : H1Density f) (A M : ℝ) : AEStronglyMeasurable (cutW f A M) unitVol := by
  have h1 := (h1_aemeas h).snd
  have h2 : AEMeasurable (fun x => cut (f x) A M) unitVol :=
    aemeasurable_const.max (aemeasurable_const.sub (aemeasurable_const.div
      (((h1.pow_const _).pow_const 2).const_mul 3)))
  exact (scoreW_int h).aestronglyMeasurable.mul h2.aestronglyMeasurable

theorem cutW_bound (h : H1Density f) (A : ℝ) (hM : 0 ≤ M) :
    ∀ᵐ x ∂unitVol, ‖cutW f A M x‖ ≤ scoreW f x := by
  filter_upwards [scoreW_nonneg h] with x hx
  have h1 := cut_mem (f x) A hM
  rw [cutW, Real.norm_of_nonneg (mul_nonneg hx h1.1)]
  exact mul_le_of_le_one_right hx h1.2

theorem cutW_int (h : H1Density f) (A : ℝ) (hM : 0 ≤ M) : Integrable (cutW f A M) unitVol :=
  (scoreW_int h).mono' (cutW_aesm h A M) (cutW_bound h A hM)

/-- The loss vanishes as l → ∞. -/
theorem cutW_tendsto (h : H1Density f) (hM : 0 ≤ M) (J : ℝ) :
    Tendsto (fun l : ℝ => ∫ x, cutW f (√(J/l)) M x ∂unitVol) atTop (𝓝 (scoreJ f)) := by
  rw [scoreJ_eq]
  refine tendsto_integral_filter_of_dominated_convergence (scoreW f)
    (Eventually.of_forall fun l => cutW_aesm h _ M)
    (Eventually.of_forall fun l => cutW_bound h _ hM) (scoreW_int h) (ae_of_all _ fun x => ?_)
  have h1 : Tendsto (fun l : ℝ => √(J/l)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_id.const_div_atTop J)
    rwa [Real.sqrt_zero] at this
  have h2 : Continuous fun A : ℝ => scoreW f x * cut (f x) A M := by
    unfold cut; fun_prop
  have h3 := (h2.tendsto 0).comp h1
  have e : scoreW f x * cut (f x) 0 M = scoreW f x := by simp [cut]
  rw [e] at h3
  exact h3

/-- Weak duality for one l and one price. -/
theorem low_price (h : H1Density f) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hφ : ∀ r, 0 < r → κ/√(r+M) ≤ GridGeneral.phi r - sharpC) (hA : 0 < A) (hl : 0 < l)
    (hρ : Alloc ρ) : ENNReal.ofReal (freeConst f + κ*(3/2)*A*(∫ x, cutW f A M x ∂unitVol) -
      κ/2*A^3*l) ≤ placeRisk f (deriv f) ρ l := by
  have hi : Integrable (fun x => sharpC * freeW f x + κ*(3/2)*A * cutW f A M x) unitVol :=
    ((freeW_int h).const_mul sharpC).add ((cutW_int h A hM).const_mul (κ*(3/2)*A))
  have h0 : ∀ᵐ x ∂unitVol, 0 ≤ sharpC * freeW f x + κ*(3/2)*A * cutW f A M x := by
    filter_upwards [scoreW_nonneg h, h1_ae h] with x h1 h2
    have h3 := (cut_mem (f x) A hM).1
    have h4 : 0 ≤ freeW f x := Real.rpow_nonneg (mul_nonneg h2.1 (abs_nonneg _)) _
    have h5 := sharpC_nonneg
    unfold cutW; positivity
  have h1 : ∫⁻ x, ENNReal.ofReal (sharpC * freeW f x + κ*(3/2)*A * cutW f A M x) ∂unitVol ≤
      ∫⁻ x, (placeCost |deriv f x| (f x) (l * ρ x) + ENNReal.ofReal (κ/2*A^3 * (l * ρ x)))
        ∂unitVol := by
    refine lintegral_mono_ae ?_
    filter_upwards [h1_ae h] with x hx
    exact point_low (abs_nonneg _) hx.1 hx.2 hκ hM hφ hA (l * ρ x)
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0,
    lintegral_add_right' _ (((hρ.int.aestronglyMeasurable.aemeasurable.const_mul l).const_mul
      _).ennreal_ofReal)] at h1
  have h2 : ∫⁻ x, ENNReal.ofReal (κ/2*A^3 * (l * ρ x)) ∂unitVol = ENNReal.ofReal (κ/2*A^3*l) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hρ.int.const_mul l).const_mul _)
      (hρ.nonneg.mono fun x hx => mul_nonneg (by positivity) (mul_nonneg hl.le hx)),
      integral_const_mul, integral_const_mul, hρ.mass, mul_one]
  have h3 : ∫ x, (sharpC * freeW f x + κ*(3/2)*A * cutW f A M x) ∂unitVol =
      freeConst f + κ*(3/2)*A*(∫ x, cutW f A M x ∂unitVol) := by
    rw [integral_add ((freeW_int h).const_mul _) ((cutW_int h A hM).const_mul _),
      integral_const_mul, integral_const_mul, freeConst_eq]
  rw [h2] at h1
  rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right, ← h3]
  exact h1

theorem rpow_three_half {J : ℝ} (hJ : 0 ≤ J) : J^(3/2:ℝ) = J*√J := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hJ (by norm_num)]; norm_num

/-- **The lower bound, uniform in ρ.** -/
theorem low_all (h : H1Density f) (hJ : 0 < scoreJ f) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hφ : ∀ r, 0 < r → κ/√(r+M) ≤ GridGeneral.phi r - sharpC) (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
      ENNReal.ofReal (freeConst f + (κ * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l := by
  set J := scoreJ f
  have h1 : Tendsto (fun l : ℝ => κ*(3/2)*√J*(∫ x, cutW f (√(J/l)) M x ∂unitVol) - κ/2*(J*√J))
      atTop (𝓝 (κ*(3/2)*√J*J - κ/2*(J*√J))) :=
    ((cutW_tendsto h hM J).const_mul _).sub_const _
  have h2 : κ * J^(3/2:ℝ) - ε < κ*(3/2)*√J*J - κ/2*(J*√J) := by
    rw [rpow_three_half hJ.le]; linarith
  filter_upwards [h1.eventually (lt_mem_nhds h2), eventually_gt_atTop 0] with l h3 hl ρ hρ
  have hs := Real.sqrt_pos.2 hl
  have hsJ := Real.sqrt_pos.2 hJ
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (low_price h hκ hM hφ (Real.sqrt_pos.2 (div_pos hJ hl)) hl hρ)
  set I := ∫ x, cutW f (√(J/l)) M x ∂unitVol
  have e : κ*(3/2)*√(J/l)*I - κ/2*(√(J/l))^3*l = (κ*(3/2)*√J*I - κ/2*(J*√J))/√l := by
    have e1 : (√(J/l))^3*l = √(J/l)*J := by
      rw [pow_succ, Real.sq_sqrt (div_pos hJ hl).le]; field_simp
    rw [mul_assoc (κ/2), e1, Real.sqrt_div hJ.le]
    field_simp
  rw [add_sub_assoc, e]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h3.le hs.le)

end OracleCount.ScoreWeight
