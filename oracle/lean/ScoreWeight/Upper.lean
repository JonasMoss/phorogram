module

public import ScoreWeight.Phi
public import ScoreWeight.Point
public import ScoreWeight.Lower

/-! # The upper bound for the score weight

`up_mix`: if φ(r) - C ≤ κ r^(-1/2) + K r^(-2) for all r > 0, then the score weight with a uniform
share l^(-1/2) has excess at most (κ J^(3/2) + ε)/√l for large l. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.ScoreWeight
open GridGeneral SharpRisk GeneralPilot
variable {f : ℝ → ℝ} {l κ K ε : ℝ}

theorem mix_placement (h : H1Density f) (hJ : 0 < scoreJ f) (hl : 1 < l) :
    Placement (scoreMix f l) (1/√l) :=
  score_placement h hJ ((div_le_one (Real.sqrt_pos.2 (by linarith))).2
    (Real.one_le_sqrt.2 hl.le))

/-- The bound for one l > 1. -/
theorem up_one (h : H1Density f) (hJ : 0 < scoreJ f) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hφ : ∀ r, 0 < r → GridGeneral.phi r - sharpC ≤ κ/√r + K/r^2) (hl : 1 < l) :
    placedConst f (deriv f) (scoreMix f l) l ≤ freeConst f +
      κ/√(l*(1-1/√l)/scoreJ f) * scoreJ f + K/l * ∫ x, |deriv f x|^2 ∂unitVol := by
  set J := scoreJ f
  have hl0 : 0 < l := by linarith
  have hs := Real.sqrt_pos.2 hl0
  have hs1 : 1/√l < 1 := by rw [div_lt_one hs]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hq : 0 < 1 - 1/√l := sub_pos.2 hs1
  have hβ : 0 < l*(1-1/√l)/J := by positivity
  set β := l*(1-1/√l)/J
  have hσ : l * (1/√l) = √l := by
    rw [mul_one_div, div_eq_iff hs.ne', Real.mul_self_sqrt hl0.le]
  have i1 := (freeW_int h).const_mul sharpC
  have i2 := (scoreW_int h).const_mul (κ/√β)
  have i3 := (sq_int h).const_mul (K/l)
  have e : ∫ x, (sharpC * freeW f x + κ/√β * scoreW f x + K/l * |deriv f x|^2) ∂unitVol =
      freeConst f + κ/√β * J + K/l * ∫ x, |deriv f x|^2 ∂unitVol := by
    have i4 : Integrable (fun x => sharpC * freeW f x + κ/√β * scoreW f x) unitVol := i1.add i2
    rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, freeConst_eq, ← scoreJ_eq]
  rw [← e, placedConst, intervalIntegral.integral_of_le zero_le_one]
  have hmix : ∀ᵐ x ∂unitVol, β * scoreW f x ≤ l * scoreMix f l x ∧ √l ≤ l * scoreMix f l x := by
    filter_upwards [scoreW_nonneg h] with x hx
    have e1 : l * scoreMix f l x = β * scoreW f x + √l := by
      rw [scoreMix, mul_add, hσ]
      change l * ((1-1/√l) * (scoreW f x / J)) + √l = _
      simp only [β]; ring
    rw [e1]
    exact ⟨le_add_of_nonneg_right hs.le, le_add_of_nonneg_left (mul_nonneg hβ.le hx)⟩
  refine integral_mono_of_nonneg (μ := unitVol) ?_ ((i1.add i2).add i3) ?_
  · filter_upwards [h1_ae h, hmix] with x h1 h2
    exact gridC_nonneg _ h1.1 (one_div_pos.2 (hs.trans_le h2.2)).le
  · filter_upwards [h1_ae h, hmix] with x h1 h2
    have := point_up (abs_nonneg (deriv f x)) h1.1 h1.2 hκ hK hφ hβ hs h2.1 h2.2
    rwa [Real.sq_sqrt hl0.le] at this

/-- **The upper bound.** -/
theorem up_mix (h : H1Density f) (hJ : 0 < scoreJ f) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hφ : ∀ r, 0 < r → GridGeneral.phi r - sharpC ≤ κ/√r + K/r^2) (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, placedConst f (deriv f) (scoreMix f l) l ≤
      freeConst f + (κ * (scoreJ f)^(3/2:ℝ) + ε)/√l := by
  set J := scoreJ f
  set D := ∫ x, |deriv f x|^2 ∂unitVol
  have hu : Tendsto (fun l : ℝ => 1/√l) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop 1
  have hF : ContinuousAt (fun u : ℝ => κ/√((1-u)/J)*J + K*D*u) 0 := by
    have h1 : ContinuousAt (fun u : ℝ => √((1-u)/J)) 0 := by fun_prop
    have h2 : √((1-0)/J) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    exact ((continuousAt_const.div h1 h2).mul continuousAt_const).add
      (continuousAt_const.mul continuousAt_id)
  have h1 := hF.tendsto.comp hu
  have h2 : κ/√((1-0)/J)*J + K*D*0 < κ * J^(3/2:ℝ) + ε := by
    rw [rpow_three_half hJ.le, sub_zero, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_zero,
      add_zero, div_div_eq_mul_div, div_one]
    linarith
  filter_upwards [h1.eventually (gt_mem_nhds h2), eventually_gt_atTop 1] with l h3 hl
  have hl0 : 0 < l := by linarith
  have hs := Real.sqrt_pos.2 hl0
  refine (up_one h hJ hκ hK hφ hl).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h3.le hs.le))
  have hq : 0 < 1 - 1/√l := by
    rw [sub_pos, div_lt_one hs]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have e1 : √(l*(1-1/√l)/J) = √l * √((1-1/√l)/J) := by
    rw [mul_div_assoc, Real.sqrt_mul hl0.le]
  have hz : 0 < √((1-1/√l)/J) := Real.sqrt_pos.2 (by positivity)
  have e2 : K/l = K*(1/√l)/√l := by
    rw [mul_one_div, div_div, Real.mul_self_sqrt hl0.le]
  change κ/√(l*(1-1/√l)/J)*J + K/l*D = (κ/√((1-1/√l)/J)*J + K*D*(1/√l))/√l
  rw [e1, e2]
  generalize √((1-1/√l)/J) = z at hz
  field_simp

end OracleCount.ScoreWeight
