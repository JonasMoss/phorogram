module

public import PseudoRegular.RunLawInfinite
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open scoped ENNReal
open Budget PriceLimit

variable {f T : ℝ → ℝ} {E : Set ℝ}

/-- When Q is infinite the normalized starts escape every set of finite q-mass. -/
theorem Maximizes.escape (hm : Maximizes f T) (h : H1Density f) (hQ : budgetQ f = ⊤)
    (hi : IntegrableOn (qDens f) E unitVol) :
    Tendsto (fun l => ∫ x in E, |startDens f (T l) x / l| ∂unitVol) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := rightU_bound
  have hv := (tendsto_const_nhds (x := ∫ x in E, qDens f x * K ∂unitVol)).div_atTop
    (hm.scale_slow h hQ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => integral_nonneg fun x => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have ht := (hm l hl).1
  have hw : 0 < l * (T l)^(1/6:ℝ) := by positivity
  rw [← integral_div]
  refine integral_mono_ae (((startDens_int h ht).restrict.div_const l).abs)
    ((hi.mul_const K).div_const _) (ae_restrict_of_ae ?_)
  filter_upwards [ScoreWeight.h1_ae h,startDens_right h ht] with x hx he
  rw [← he, abs_div, abs_of_pos hl, div_le_div_iff₀ hl hw]
  have ht' : 0 < (T l)^(1/6:ℝ) := by positivity
  have hs : |(T l)^(1/6:ℝ) * rightStart f (T l) x| ≤ qDens f x * K := by
    rw [rightStart_scaled hx.1 ht]
    rcases hx.1.eq_or_lt with hz | hz
    · simp [qDens, ← hz]
    obtain ⟨hz1,hz2⟩ := hb _ (div_pos ht hz)
    rw [abs_of_nonneg (mul_nonneg (qDens_nonneg hz.le) hz1)]
    exact mul_le_mul_of_nonneg_left hz2 (qDens_nonneg hz.le)
  rw [abs_mul, abs_of_pos ht'] at hs
  linarith [mul_le_mul_of_nonneg_right hs hl.le]


/-- All the mass concentrates at small positive values of the density.
The set where the density actually vanishes carries no starts. -/
theorem Maximizes.small_values (hm : Maximizes f T) (h : H1Density f) (hQ : budgetQ f = ⊤)
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun l => ∫ x in {x | 0 < f x ∧ f x < δ}, startDens f (T l) x / l ∂unitVol)
      atTop (𝓝 1) := by
  let S := {x | 0 < f x ∧ f x < δ}
  have hs : NullMeasurableSet S unitVol := (dens_ae h).nullMeasurable measurableSet_Ioo
  have hi : IntegrableOn (qDens f) Sᶜ unitVol := by
    have hi' : Integrable (fun x => (1 + deriv f x ^ 2) * δ^(-(1/6):ℝ)) unitVol :=
      ((intervalIntegrable_const.add h.sq).mul_const _).1
    refine hi'.restrict.mono' (qDens_meas h).restrict ?_
    filter_upwards [ae_restrict_mem₀ hs.compl, ae_restrict_of_ae (ScoreWeight.h1_ae h)] with x hx hx'
    rw [Real.norm_eq_abs, abs_of_nonneg (qDens_nonneg hx'.1)]
    rcases hx'.1.eq_or_lt with hz | hz
    · simp only [qDens, ← hz, Real.zero_rpow (by norm_num : (-(1/6):ℝ) ≠ 0), mul_zero]
      positivity
    have hf : δ ≤ f x := le_of_not_gt fun hlt => hx ⟨hz,hlt⟩
    have h1 := GridGeneral.rpow_two_thirds_le (abs_nonneg (deriv f x))
    rw [sq_abs] at h1
    exact mul_le_mul h1 (Real.rpow_le_rpow_of_nonpos hd hf (by norm_num : (-(1/6):ℝ) ≤ 0))
      (by positivity) (by positivity)
  have hv : Tendsto (fun l => ∫ x in Sᶜ, startDens f (T l) x / l ∂unitVol) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => abs_nonneg _)
      (fun _ => abs_integral_le_integral_abs) (hm.escape h hQ hi))
  have hw := hv.const_sub 1
  rw [sub_zero] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  obtain ⟨ht,hmax⟩ := hm l hl
  apply sub_eq_of_eq_add
  rw [integral_add_compl₀ hs ((startDens_int h ht).div_const l), integral_div, ← unit_integral,
    startDens_total h ht hmax, div_self hl.ne']


/-- The right-derivative version tends to zero pointwise wherever f is nonnegative. -/
theorem Maximizes.pointwise_escape (hm : Maximizes f T) (h : H1Density f) (hQ : budgetQ f = ⊤)
    {x : ℝ} (hx : 0 ≤ f x) :
    Tendsto (fun l => rightStart f (T l) x / l) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := rightU_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := qDens f x * K)).div_atTop (hm.scale_slow h hQ)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with l hl
    have ht := (hm l hl).1
    apply div_nonneg _ hl.le
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (T l)^(1/6:ℝ))
    rw [rightStart_scaled hx ht]
    rcases hx.eq_or_lt with hz | hz
    · simp [← hz]
    exact mul_nonneg (qDens_nonneg hx) (hb _ (div_pos ht hz)).1
  · filter_upwards [eventually_gt_atTop 0] with l hl
    have ht := (hm l hl).1
    rw [div_le_div_iff₀ hl (by positivity), mul_comm l, ← mul_assoc, mul_comm (rightStart _ _ _),
      rightStart_scaled hx ht]
    apply mul_le_mul_of_nonneg_right _ hl.le
    rcases hx.eq_or_lt with hz | hz
    · simp [qDens, ← hz]
    exact mul_le_mul_of_nonneg_left (hb _ (div_pos ht hz)).2 (qDens_nonneg hx)


/-- In particular the L¹ distance from every fixed probability density
tends to two, the largest possible distance. -/
theorem Maximizes.escape_distance (hm : Maximizes f T) (h : H1Density f) (hQ : budgetQ f = ⊤)
    {g : ℝ → ℝ} (hg : Integrable g unitVol) :
    Tendsto (fun l => ∫ x, |startDens f (T l) x / l - g x| ∂unitVol) atTop
      (𝓝 (1 + ∫ x, |g x| ∂unitVol)) := by
  let F := fun l x => rightStart f (T l) x / l
  have hv : Tendsto (fun l => ∫ x, (|F l x - g x| - |F l x|) ∂unitVol) atTop
      (𝓝 (∫ x, |g x| ∂unitVol)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|)
      ?_ ?_ hg.abs ?_
    · filter_upwards [eventually_gt_atTop 0] with l hl
      have hi : AEStronglyMeasurable (F l) unitVol := by
        simp only [F,div_eq_mul_inv]
        exact (rightStart_meas h (hm l hl).1).mul_const _
      exact (hi.sub hg.aestronglyMeasurable).norm.sub hi.norm
    · filter_upwards with l
      filter_upwards with x
      rw [Real.norm_eq_abs]
      simpa using abs_abs_sub_abs_le_abs_sub (F l x - g x) (F l x)
    · filter_upwards [ScoreWeight.h1_ae h] with x hx
      have hx' := hm.pointwise_escape h hQ hx.1
      simpa [F] using ((hx'.sub_const (g x)).abs.sub hx'.abs)
  obtain ⟨K,_,hb⟩ := rightU_bound
  refine (hv.const_add 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  obtain ⟨ht,hmax⟩ := hm l hl
  have hi := (startDens_int h ht).div_const l
  have he : (∫ x, (|F l x - g x| - |F l x|) ∂unitVol) =
      ∫ x, (|startDens f (T l) x / l - g x| - startDens f (T l) x / l) ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [startDens_right h ht, ScoreWeight.h1_ae h] with x hx hx'
    simp only [F, ← hx]
    rw [abs_of_nonneg (div_nonneg _ hl.le : 0 ≤ rightStart f (T l) x / l)]
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (T l)^(1/6:ℝ))
    rw [rightStart_scaled hx'.1 ht]
    rcases hx'.1.eq_or_lt with hz | hz
    · simp [← hz]
    exact mul_nonneg (qDens_nonneg hx'.1) (hb _ (div_pos ht hz)).1
  have hii : Integrable (fun x => |startDens f (T l) x / l - g x|) unitVol := (hi.sub hg).abs
  have htot : ∫ x, startDens f (T l) x ∂unitVol = l := by
    rw [← unit_integral, startDens_total h ht hmax]
  rw [he, integral_sub hii hi, integral_div, htot, div_self (ne_of_gt hl)]
  ring

end OracleCount.PseudoRegular
