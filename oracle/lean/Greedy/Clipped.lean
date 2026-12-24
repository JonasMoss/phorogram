import Greedy.Line
import GeneralPilot.Loss

/-!
# Sample-based affine pilot on the unit interval

The slope is twelve times the sample mean minus six, clipped to [0,2].
The pilot is fitted to the same data as the histogram. Its risk is
bounded by 1/n for every positive sample size, uniformly in the true
slope. Both constant and triangular densities are included.
-/

open MeasureTheory Filter Set OracleCount OracleCount.GeneralPilot
open scoped Topology
noncomputable section
namespace GreedyAffine

variable {b : ℝ} {n : ℕ}

/-- Unconstrained method-of-moments estimate. -/
def rawSlope (X : Fin n → ℝ) : ℝ := 12 * ((∑ i, X i) / (n : ℝ) - 1/2)

def clippedSlope (X : Fin n → ℝ) : ℝ := max 0 (min 2 (rawSlope X))

def clippedPilot (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := line (clippedSlope X)

@[fun_prop]
theorem clippedSlope_cont : Continuous (clippedSlope (n := n)) := by
  unfold clippedSlope rawSlope
  fun_prop

theorem clippedSlope_bounds (X : Fin n → ℝ) : 0 ≤ clippedSlope X ∧ clippedSlope X ≤ 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clippedPilot_density (X : Fin n → ℝ) : H1Density (clippedPilot n X) :=
  GreedyAffine.density (clippedSlope_bounds X).1 (clippedSlope_bounds X).2

theorem clippedPilot_l2 (n : ℕ) : L2Pilot (clippedPilot n) := by
  have hc : Continuous (Function.uncurry (clippedPilot n)) := by
    unfold Function.uncurry clippedPilot line
    fun_prop
  refine ⟨hc.measurable, ?_⟩
  intro X
  have h := clippedSlope_bounds X
  have hcont : Continuous (clippedPilot n X) := by unfold clippedPilot line; fun_prop
  have : IsProbabilityMeasure unitVol := unitVol_isProb
  refine MemLp.of_bound hcont.aestronglyMeasurable 2 ?_
  filter_upwards [unit_ae] with x hx
  rw [Real.norm_of_nonneg ((clippedPilot_density X).nonneg x (Ioc_subset_Icc_self hx))]
  unfold clippedPilot line
  linarith only [h.2, mul_le_mul_of_nonneg_left hx.2 h.1]

private def centered (x : ℝ) : ℝ := x - 1/2

private theorem centered_pow (m : ℕ) :
    (∫ x in (0:ℝ)..1, centered x ^ m) =
      ((1-1/2:ℝ)^(m+1) - (0-1/2:ℝ)^(m+1)) / (m+1 : ℝ) := by
  unfold centered
  rw [intervalIntegral.integral_comp_sub_right (fun x => x^m) (1/2), integral_pow]

/-- Exact loss between two lines, before or after fitting. -/
theorem sqDist_line (c b : ℝ) : sqDist (line c) (line b) = (c-b)^2/12 := by
  have he (x : ℝ) : (line c x - line b x)^2 = (c-b)^2 * centered x ^ 2 := by
    unfold line centered
    ring
  simp_rw [sqDist,he]
  rw [intervalIntegral.integral_const_mul,centered_pow]
  norm_num
  ring

private theorem line_expectation (h : H1Density (line b)) (g : ℝ → ℝ) :
    (∫ x, g x ∂densLaw (line b)) = ∫ x in (0:ℝ)..1, g x * line b x := by
  have hm : Measurable (line b) := by unfold line; fun_prop
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [ENNReal.toReal_ofReal (h.nonneg x (Ioc_subset_Icc_self hx)), smul_eq_mul, mul_comm]

private theorem centered_moments (h : H1Density (line b)) :
    (∫ x, centered x ∂densLaw (line b)) = b/12 ∧
    (∫ x, centered x ^ 2 ∂densLaw (line b)) = 1/12 := by
  have hi (m : ℕ) : IntervalIntegrable (fun x => centered x^m) volume 0 1 :=
    (show Continuous (fun x => centered x^m) by unfold centered; fun_prop).intervalIntegrable _ _
  have hm (m : ℕ) : IntervalIntegrable (fun x => b * centered x^m) volume 0 1 :=
    (show Continuous (fun x => b * centered x^m) by unfold centered; fun_prop).intervalIntegrable _ _
  constructor
  · have he (x : ℝ) : centered x * line b x = centered x^1 + b*centered x^2 := by
      unfold centered line
      ring
    rw [line_expectation h]
    simp_rw [he]
    rw [intervalIntegral.integral_add (hi 1) (hm 2),intervalIntegral.integral_const_mul,
      centered_pow, centered_pow]
    norm_num
    ring
  · have he (x : ℝ) : centered x ^ 2 * line b x = centered x^2 + b*centered x^3 := by
      unfold centered line
      ring
    rw [line_expectation h]
    simp_rw [he]
    rw [intervalIntegral.integral_add (hi 2) (hm 3),intervalIntegral.integral_const_mul,
      centered_pow, centered_pow]
    norm_num

private theorem centered_memLp (h : H1Density (line b)) :
    MemLp centered 2 (densLaw (line b)) := by
  have := h.prob
  have hc : Continuous centered := by unfold centered; fun_prop
  have hs : ∀ᵐ x ∂densLaw (line b), x ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  refine MemLp.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs]
  unfold centered
  exact abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])

private theorem raw_difference (h : H1Density (line b)) (hn : 0 < n) (X : Fin n → ℝ) :
    rawSlope X - b = 12 * devMean (densLaw (line b)) centered X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [rawSlope,devMean,(centered_moments h).1]
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Projection onto the slope interval cannot increase the estimation error. -/
theorem clippedSlope_contract (hb : 0 ≤ b) (hb' : b ≤ 2) (X : Fin n → ℝ) :
    (clippedSlope X - b)^2 ≤ (rawSlope X - b)^2 := by
  rw [sq_le_sq]
  unfold clippedSlope
  rcases le_total (rawSlope X) 2 with hu|hu
  · rw [min_eq_right hu]
    rcases le_total 0 (rawSlope X) with hl|hl
    · rw [max_eq_right hl]
    · rw [max_eq_left hl, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left hu, max_eq_right (by norm_num), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

/-- A finite-sample L² bound on the slope error. -/
theorem clippedSlope_mse (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) :
    Integrable (fun X => (clippedSlope X - b)^2) (sampleLaw (line b) n) ∧
    (∫ X, (clippedSlope X - b)^2 ∂sampleLaw (line b) n) ≤ 12 / (n:ℝ) := by
  have h := GreedyAffine.density hb hb'
  have := h.prob
  obtain ⟨hd,hm⟩ := devMean_sq_le hn (centered_memLp h)
  have he (X : Fin n → ℝ) :
      (clippedSlope X - b)^2 ≤ 144 * devMean (densLaw (line b)) centered X ^ 2 := by
    apply (clippedSlope_contract hb hb' X).trans_eq
    rw [raw_difference h hn X]
    ring
  have hcont : Continuous (fun X : Fin n → ℝ => (clippedSlope X - b)^2) := by fun_prop
  have hi := hd.const_mul (144:ℝ)
  have hfit : Integrable (fun X => (clippedSlope X - b)^2) (sampleLaw (line b) n) := by
    apply hi.mono' hcont.aestronglyMeasurable
    filter_upwards with X
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he X
  refine ⟨hfit, (integral_mono hfit hi he).trans ?_⟩
  rw [integral_const_mul]
  rw [(centered_moments h).2] at hm
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 144)).trans_eq (by ring)

/-- The squared L² distance is exactly one twelfth of the squared slope error. -/
theorem clippedPilot_mise (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n) :
    Integrable (fun X => sqDist (clippedPilot n X) (line b)) (sampleLaw (line b) n) ∧
    (∫ X, sqDist (clippedPilot n X) (line b) ∂sampleLaw (line b) n) ≤ 1 / (n:ℝ) := by
  obtain ⟨hi,h⟩ := clippedSlope_mse hb hb' hn
  simp only [clippedPilot,sqDist_line]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by ring)

/-- The clipped, same-sample line pilot satisfies the repository's risk
condition (R), with no extra hypotheses on the input distribution. -/
theorem clippedPilot_risk (hb : 0 ≤ b) (hb' : b ≤ 2) :
    PilotRisk (line b) clippedPilot where
  l2 := clippedPilot_l2
  int := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (clippedPilot_mise hb hb' hn).1
  lim := by
    have hlim : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(1/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
    · exact mul_nonneg (by positivity) (integral_nonneg fun X => sqDist_nonneg _ _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      apply (mul_le_mul_of_nonneg_left (clippedPilot_mise hb hb' hn).2
        (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))).trans_eq
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn']
      norm_num

/-- Distribution-free in the slope parameter, for every positive threshold. -/
theorem clippedSlope_tail (hb : 0 ≤ b) (hb' : b ≤ 2) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) :
    (sampleLaw (line b) n).real {X | ε ≤ |clippedSlope X - b|} ≤ 12 / n / ε^2 := by
  have := (GreedyAffine.density hb hb').prob
  obtain ⟨hi,hm⟩ := clippedSlope_mse hb hb' hn
  have htail := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    (fun _ => sq_nonneg _)) hi (ε^2)).trans hm
  apply le_trans (b := (sampleLaw (line b) n).real {X | ε^2 ≤ (clippedSlope X - b)^2})
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro X hX
    change ε^2 ≤ (clippedSlope X - b)^2
    rw [← sq_abs (clippedSlope X - b)]
    exact pow_le_pow_left₀ he.le hX 2
  · rw [le_div_iff₀ (pow_pos he 2),mul_comm]
    exact htail

/-- A direct bound for the slope factor in the drift estimate. In the
coordinates of the greedy tree, T is the cube root of the sample size. -/
theorem clippedSlope_scaled_tail (hb : 0 ≤ b) (hb' : b ≤ 2) {T ε : ℝ}
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (he : 0 < ε) :
    (sampleLaw (line b) n).real {X | ε ≤ T * |b - clippedSlope X|} ≤ 12 / (T * ε^2) := by
  have hn' : 0 < n := by
    exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  have hh := clippedSlope_tail hb hb' hn' (div_pos he hT)
  have hs : {X : Fin n → ℝ | ε ≤ T * |b - clippedSlope X|} =
      {X | ε / T ≤ |clippedSlope X - b|} := by
    ext X
    simp only [Set.mem_ofPred_eq, div_le_iff₀ hT, abs_sub_comm b, mul_comm T]
  rw [hs]
  apply hh.trans_eq
  rw [hn]
  field_simp

/-- The pilot slope obeys the repository's condition (D) as well. -/
theorem clippedPilot_slopeClose (hb : 0 ≤ b) (hb' : b ≤ 2) :
    SlopeClose (line b) clippedPilot := by
  let w := fun (n : ℕ) (X : Fin n → ℝ) (_ : ℝ) => |clippedSlope X - b|
  refine ⟨fun _ _ => 0,w,w,?_⟩
  refine ⟨fun n X => (clippedPilot_density X).ac,
    fun _ _ => le_rfl, fun _ => intervalIntegrable_const, ?_,
    fun _ _ _ => abs_nonneg _, ?_, fun _ _ _ => abs_nonneg _, ?_, ?_, ?_⟩
  · simp
  · refine Eventually.of_forall fun n X => Eventually.of_forall fun x => ?_
    simp only [clippedPilot,deriv_line, w, zero_add, le_refl]
  · intro n
    unfold Function.uncurry
    dsimp only [w]
    fun_prop
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ => le_rfl
  · intro ε he
    have hlim : Tendsto (fun n : ℕ => (12:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht := hlim.div_const (ε^2)
    rw [zero_div] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    have := (GreedyAffine.density hb hb').prob
    apply le_trans _ (clippedSlope_tail hb hb' hn he)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro X hX
    change ε ≤ |clippedSlope X - b|
    change ε ≤ ∫ _ in (0:ℝ)..1, min 1 |clippedSlope X - b| at hX
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hX
    exact hX.trans (min_le_right _ _)

#print axioms clippedSlope_mse
#print axioms clippedPilot_mise
#print axioms clippedPilot_risk
#print axioms clippedSlope_scaled_tail
#print axioms clippedPilot_slopeClose

end GreedyAffine
