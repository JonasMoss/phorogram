module

public import RegularSecond.Counter.NoiseSplit
public import RegularSecond.Counter.NoiseGap
public import RegularSecond.Counter.NoiseRate

/-! # A one-count deviation bound for the empirical criterion -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

variable {f v : ℝ → ℝ} {C F : ℝ} {m n J : ℕ}


theorem discrepancy_tail (hf : UnitH1 f v) (hF : ∀ x, f x ≤ F) (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |v x - v y| ≤ C * |x-y|^(1/3:ℝ))
    (hJ : 0 < J) (hm : 0 < m) (hn : 0 < n) {t b R V s : ℝ} (ht : 0 < t)
    (hb : b = 7 * J ^ 2 / m) (hR : R = F * (48 * J ^ 3 / m ^ 2))
    (hs : s = b + √(slopeEnergy v / m))
    (hV : V = F * (12 * J ^ 2 * slopeEnergy v / m ^ 4) +
      F * (98 * C^2 * (J:ℝ)⁻¹ ^ (2/3:ℝ) / m ^ 2)) :
    sampleLaw f n {X | 6 * t + 16 * b / n < |discrepancy f J m X|} ≤
      ENNReal.ofReal (cost n b R V s t) := by
  have hP : IsProbabilityMeasure (obs f) := hf.isProbability
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ := dq_bdd hf hF hJ hm
  rw [← hb, ← hR] at hQ
  have hcm : Measurable fun X : Fin n → ℝ => pairSum (core (obs f) (dq J m)) X := by
    unfold pairSum
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const
    · have h3 : Measurable fun Y : Fin n → ℝ => (Y i, Y j) := by fun_prop
      exact hQ.core_meas.comp h3
  have t1 := tail_four (μ := sampleLaw f n) (t := t)
    (U := fun X => pairSum (core (obs f) (dq J m)) X / n ^ 2)
    (B := 16 * n ^ 2 * (4 * n ^ 2 * (16 * R) ^ 2 + 3 * n * (64 * b ^ 2 * (16 * R))) / (n ^ 2) ^ 4)
    (hcm.div_const _).aemeasurable (by
      have := hf.isProbability_sample n
      refine bdd_int (b := (n * (n * (4 * b)) / n ^ 2) ^ 4) ((hcm.div_const _).pow_const 4) fun X => ?_
      rw [abs_pow, abs_div, abs_of_pos (by positivity : (0:ℝ) < n ^ 2)]
      exact pow_le_pow_left₀ (by positivity) (by gcongr; exact pairSum_abs hQ.core_abs X) 4) ht (by
      simp only [div_pow]
      rw [integral_div]
      gcongr
      exact hQ.core_four n)
  have hA : 0 < slopeEnergy v := hf.nonuniform
  have hF0 := (hf.nonneg 0).trans (hF 0)
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have t2 := mean_tail (P := obs f) hQ.row_meas
    (fun x => (hQ.row_abs x).trans (show b ≤ s by rw [hs]; exact le_add_of_nonneg_right (sqrt_nonneg _)))
    ((row_sq hf hF hJ hm).trans (show _ ≤ V by rw [hV]; exact le_add_of_nonneg_right (by positivity)))
    hn ht
  have t3 := mean_tail (P := obs f) (gapFn_meas hf)
    (show ∀ x, |gapFn f J m x| ≤ s by rw [hs,hb]; exact gap_bound hf hF hJ hm)
    ((gap_square hf hF hC h hJ hm).trans
      (show _ ≤ V by rw [hV]; exact le_add_of_nonneg_left (by positivity))) hn ht
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  unfold cost
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add
    t1 ((measure_union_le _ _).trans (add_le_add t2 t3))))
  filter_upwards [hf.ae_mem n] with X hX
  intro hlt
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
  rw [hb] at hlt
  exact not_lt.mpr (discrepancy_bound hf hF hJ hm hn hX hc.1 hc.2.1 hc.2.2) hlt

end OracleCount.RegularSecond.Counter
