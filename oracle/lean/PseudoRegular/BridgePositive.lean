module

public import PseudoRegular.SegmentMoment
public import PseudoRegular.BridgePaths
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem positive_ball_somewhere (μ : Measure Path) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) : ∃ x, 0 < μ (Metric.ball x r) := by
  by_contra! hn
  have hz := measure_iUnion_null (μ := μ) (fun i : ℕ =>
    nonpos_iff_eq_zero.mp (hn (denseSeq Path i)))
  have he : (⋃ i, Metric.ball (denseSeq Path i) r) = univ := by
    ext x
    obtain ⟨n,h⟩ := (denseRange_denseSeq Path).exists_dist_lt x hr
    exact iff_of_true (mem_iUnion.mpr ⟨n,h⟩) (mem_univ _)
  rw [he,measure_univ] at hz
  exact one_ne_zero hz

/-- Two independent copies in a common small ball have a small difference.
Rotation invariance converts this to a centered small ball. -/
theorem brownian_small_ball (h : IsBrownianReal W P) {r : ℝ} (hr : 0 < r) :
    0 < (P.map (brownianWindow W 0 1)) (Metric.ball 0 r) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let μ := P.map (brownianWindow W 0 1)
  obtain ⟨x,hx⟩ := positive_ball_somewhere μ (half_pos hr)
  let B := Metric.ball x (r/2)
  let R := ContinuousLinearMap.rotation (E := Path) (-(π/4))
  let S := (Metric.ball (0:Path) r) ×ˢ (univ : Set Path)
  have hi : B ×ˢ B ⊆ R ⁻¹' S := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    refine ⟨?_,mem_univ _⟩
    simp only [R,ContinuousLinearMap.rotation_apply,cos_neg,sin_neg,cos_pi_div_four,
      sin_pi_div_four,neg_smul,← sub_eq_add_neg,← smul_sub,Metric.mem_ball,dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ √2 / 2)]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [← dist_eq_norm]
    exact (dist_triangle_right y z x).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)).trans_eq (add_halves r))
  have hm : MeasurableSet S := measurableSet_ball.prod .univ
  have hp : 0 < (μ.prod μ) (R ⁻¹' S) := by
    refine lt_of_lt_of_le ?_ (measure_mono hi)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hx.ne' hx.ne'
  rw [← Measure.map_apply R.continuous.measurable hm] at hp
  have he : (μ.prod μ).map R = μ.prod μ := window_rotation h _
  rw [he] at hp
  simpa [S,μ,Measure.prod_prod] using hp

theorem windowMk_unitLaw (h : IsBrownianReal W P) :
    P.map (windowMk h 0 1) = P.map (brownianWindow W 0 1) := by
  rw [windowMk_law h (le_refl (0:ℝ)) (show (0:ℝ) < 1 by norm_num)]
  simp

theorem bridge_small_ball (h : IsBrownianReal W P) {r : ℝ} (hr : 0 < r) :
    0 < ((P.map (windowMk h 0 1)).map unitBridge) (Metric.ball 0 r) := by
  rw [windowMk_unitLaw h,Measure.map_apply unitBridge_meas measurableSet_ball]
  refine lt_of_lt_of_le (brownian_small_ball h (show 0 < r/3 by positivity)) (measure_mono ?_)
  intro x hx
  have hx' : ‖x‖ < r/3 := by simpa using hx
  rw [mem_preimage,Metric.mem_ball,dist_zero_right]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ 2*r/3)).mpr ?_)
    (by linarith)
  intro u
  change ‖x u - u.val * x 1‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_eq_abs u.val,abs_of_nonneg u.property.1]
  have hl := mul_le_of_le_one_left (norm_nonneg (x 1)) u.property.2
  linarith [x.norm_coe_le_norm u, x.norm_coe_le_norm 1]

/-- Positive endpoints give positive probability of staying strictly positive
on the entire bridge. -/
theorem bridge_positive (h : IsBrownianReal W P) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (P.map (windowMk h 0 1)) {x | ∀ t : I, 0 < bridgeLevel a b x t} := by
  have hp := bridge_small_ball h (lt_min ha hb)
  rw [Measure.map_apply unitBridge_meas measurableSet_ball] at hp
  refine lt_of_lt_of_le hp (measure_mono ?_)
  intro x hx t
  have hs : ‖unitBridge x‖ < min a b := by simpa using hx
  have hn := ((unitBridge x).norm_coe_le_norm t).trans_lt hs
  rw [Real.norm_eq_abs,abs_lt] at hn
  unfold bridgeLevel
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b)
    (sub_nonneg.mpr t.property.2),mul_le_mul_of_nonneg_left (min_le_right a b) t.property.1]

end OracleCount.PseudoRegular
