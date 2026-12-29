module
public import GridCounts.StableCellOsc
public import GridCounts.StableSlopeInterval
import Mathlib.Tactic

/-! # Similar heights in two distant cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If two sampled heights are close then either one of the two cells has
a large oscillation or the increment between their starts is small.
That increment has standard deviation 256 times the within-cell scale.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellPair (u a D : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ z ∈ latticeSites 0 u ∩ Icc a (a+D),
    ∃ v ∈ latticeSites 0 u ∩ Icc (a+65536*D) (a+65537*D), |W v - W z| ≤ √D

theorem cellPair_measurable {u : ℝ} (hu : 0 < u) (a D : ℝ) :
    MeasurableSet {W | cellPair u a D W} := by
  unfold cellPair
  rw [ofPred_exists]
  simp_rw [← exists_prop,ofPred_exists]
  refine MeasurableSet.biUnion (sampleSites_finite 0 a (a+D) hu).countable fun z _ => ?_
  refine MeasurableSet.biUnion
    (sampleSites_finite 0 (a+65536*D) (a+65537*D) hu).countable fun v _ => ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem cellPair_trace {u a D l b : ℝ} (hD : 0 < D) (hl : l ≤ a) (h : a+65537*D ≤ b)
    (p : Path × Path) : cellPair u a D (slopeTrace l b p) ↔ cellPair u a D (linePath p) := by
  refine exists_congr fun z => and_congr_right fun hz =>
    exists_congr fun v => and_congr_right fun hv => ?_
  have hzb : z ≤ b := by linarith only [hz.2.2,hD,h]
  have hlv : l ≤ v := by linarith only [hl,hD,hv.2.1]
  simp only [slopeTrace,max_eq_right (hl.trans hz.2.1),min_eq_right hzb,
    max_eq_right hlv,min_eq_right (hv.2.2.trans h),sub_sub_sub_cancel_right]

private theorem pair_increment {D : ℝ} (hD : 0 < D) (a : ℝ) :
    lineLaw.real {p | |linePath p (a+65536*D) - linePath p a| ≤ 17*√D} ≤ 34/256 := by
  have hd : 0 < 65536*D := by positivity
  have hl := slopeTrace_law (lt_add_of_pos_right a hd)
  rw [add_sub_cancel_left] at hl
  have h := stable_slope_interval hd (by positivity : 0 ≤ 17*√D/(65536*D)) hl 0
  simp only [sub_zero,abs_div,abs_of_pos hd,div_le_div_iff_of_pos_right hd] at h
  refine h.trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 65536),show √(65536:ℝ) = 256 by norm_num]
  field_simp
  rw [sq_sqrt hD.le]
  ring

private theorem pair_osc {u D : ℝ} (hu : 0 < u) (hD : 0 < D) (a : ℝ) :
    lineLaw.real {p | cellOsc u a D 8 (linePath p)} ≤ 1/8 := by
  refine (cellOsc_bound hu hD a 8).trans ?_
  rw [show (1:ℝ)-8 = -(7/2+7/2) by norm_num,exp_neg,exp_add,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [add_one_le_exp (7/2)]

theorem cellPair_bound {u D : ℝ} (hu : 0 < u) (hD : 0 < D) (a : ℝ) :
    lineLaw.real {p | cellPair u a D (linePath p)} ≤ 1/2 := by
  let b := a+65536*D
  let E x := {p | cellOsc u x D 8 (linePath p)}
  let F := {p | |linePath p b - linePath p a| ≤ 17*√D}
  refine (measureReal_mono (s₂ := E a ∪ E b ∪ F) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (pair_osc hu hD a) (pair_osc hu hD b))) (pair_increment hD a)).trans ?_))
  · rintro p ⟨z,hz,v,hv,h⟩
    by_cases he : p ∈ E a ∪ E b
    · exact Or.inl he
    have hz' : |linePath p z - linePath p a| < 8*√D :=
      lt_of_not_ge fun h' => he (Or.inl ⟨z,hz,h'⟩)
    have hv' : |linePath p v - linePath p b| < 8*√D := by
      refine lt_of_not_ge fun h' => he (Or.inr ⟨v,?_,h'⟩)
      rwa [show b+D = a+65537*D by unfold b; ring]
    right
    change |linePath p b - linePath p a| ≤ 17*√D
    rw [abs_sub_comm] at hv'
    linarith only [hv',hz',h,abs_sub_le (linePath p b) (linePath p v) (linePath p a),
      abs_sub_le (linePath p v) (linePath p z) (linePath p a)]
  · norm_num

end OracleCount.GridCone
