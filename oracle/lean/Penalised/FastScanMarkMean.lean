module
public import Penalised.FastScanMarkTail
import Mathlib.Tactic

/-! Averaging conditional probabilities over the marks of a Wiener
segment. Clipping the normalised probability permits dominated
convergence. The two endpoint heights control the discarded part. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMarkMean
open MeasureTheory Set Real Filter Topology ScanBlocks ScanRebuild ScanMarkTail

theorem average {f : ℕ → Mark → ℝ} {x : ℕ → ℝ} {k : ℝ}
    (hx : Tendsto x atTop atTop) (hk : 0 < k)
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n p, f n p ∈ Icc 0 1)
    (hp : ∀ p : Mark, p.2.2 ∈ Ioo 0 1 →
      Tendsto (fun n => f n p / rare (x n)) atTop (𝓝 k))
    (hu : ∀ᶠ n in atTop, ∀ p : Mark, p.2.2 ∈ Ioo 0 1 →
      size p ≤ √(8*x n) → f n p / rare (x n) < k+1) :
    Tendsto (fun n => (∫ p, f n p ∂marks 1 0) / rare (x n)) atTop (𝓝 k) := by
  let := marks_probability zero_lt_one 0
  let G := fun n p => min (f n p / rare (x n)) (k+1)
  have hr (n) : 0 < rare (x n) := exp_pos _
  have hG (n) : Measurable (G n) :=
    ((hm n).div_const _).min measurable_const
  have hn (n p) : 0 ≤ G n p :=
    le_min (div_nonneg (hb n p).1 (hr n).le) (by linarith)
  have hd (n) : ∀ᵐ p ∂marks 1 0, ‖G n p‖ ≤ k+1 := by
    filter_upwards with p
    rw [Real.norm_of_nonneg (hn n p)]
    exact min_le_right ..
  have hi (n) : Integrable (G n) (marks 1 0) :=
    Integrable.mono' (integrable_const _) (hG n).aestronglyMeasurable (hd n)
  have hf (n) : Integrable (fun p => f n p / rare (x n)) (marks 1 0) := by
    apply Integrable.div_const
    refine Integrable.mono' (integrable_const (1:ℝ)) (hm n).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (hb n p).1]
    exact (hb n p).2
  have hl : Tendsto (fun n => ∫ p, G n p ∂marks 1 0) atTop (𝓝 k) := by
    have ht : Tendsto (fun n => ∫ p, G n p ∂marks 1 0) atTop
        (𝓝 (∫ _ : Mark, k ∂marks 1 0)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => k+1)
        (fun n => (hG n).aestronglyMeasurable) (integrable_const _) hd ?_
      filter_upwards [support 1 0] with p h
      have l := (hp p h.1).min (tendsto_const_nhds (x := k+1))
      rw [min_eq_left (by linarith : k ≤ k+1)] at l
      exact l
    simpa using ht
  have hu' : Tendsto (fun n => (∫ p, G n p ∂marks 1 0) + 4*rare (x n))
      atTop (𝓝 k) := by simpa using hl.add ((rare_limit hx).const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu' ?_ ?_
  · filter_upwards with n
    rw [← integral_div]
    exact integral_mono (hi n) (hf n) (fun _ => min_le_left ..)
  filter_upwards [hu,hx.eventually (eventually_ge_atTop 0)] with n huₙ hxₙ
  let E := {p : Mark | √(8*x n) < size p}
  have he : MeasurableSet E := measurableSet_lt measurable_const size_meas
  have he' : (marks 1 0).real E / rare (x n) ≤ 4*rare (x n) := by
    refine (div_le_div_of_nonneg_right (size_bound _ (sqrt_nonneg (8*x n))) (hr n).le).trans ?_
    rw [sq_sqrt (mul_nonneg (by norm_num) hxₙ), rare, mul_div_assoc, ← exp_sub]
    exact le_of_eq (by congr 2; ring)
  have hI : Integrable (fun p => E.indicator (1 : Mark → ℝ) p / rare (x n)) (marks 1 0) :=
    ((integrable_const (1:ℝ)).indicator he).div_const _
  rw [← integral_div]
  refine le_trans ?_ (add_le_add_right he' _)
  rw [← integral_indicator_one he, ← integral_div, ← integral_add (hi n) hI]
  refine integral_mono_ae (hf n) ((hi n).add hI) ?_
  filter_upwards [support 1 0] with p h
  by_cases hE : p ∈ E
  · rw [indicator_of_mem hE]
    exact (div_le_div_of_nonneg_right (hb n p).2 (hr n).le).trans (le_add_of_nonneg_left (hn n p))
  rw [indicator_of_notMem hE,zero_div,add_zero]
  exact le_min le_rfl (huₙ p h.1 (le_of_not_gt hE)).le

end OracleCount.Penalised.Extreme.Fast.ScanMarkMean
