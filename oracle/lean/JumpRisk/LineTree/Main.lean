module

public import JumpRisk.LineTree.Estimate
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # One estimate for all densities of bounded variation on the line

The risk is the sum of the risks on the unit intervals (k,k+1]. Each of them is o(n^{-2/3}), and
n^{2/3} times the risk is at most a constant times `cap f U k`, uniformly in n. The caps have a
finite sum, so dominated convergence gives the claim. No condition on the tails is needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot LineRisk
variable {f U : ℝ → ℝ} {C : ℝ} {q : Fitter} (hq : q.Good)

/-- The risk on one unit interval, for three samples of size m. -/
def cellRisk (f : ℝ → ℝ) (k : ℤ) (m : ℕ) : ℝ :=
  ∫ p, sqDist (piece hq (size m) m p) (shift f k) ∂threeLaw (moved (tailLaw f) k) m

theorem cellRisk_nonneg (f : ℝ → ℝ) (k : ℤ) (m : ℕ) : 0 ≤ cellRisk hq f k m :=
  integral_nonneg fun _ => sqDist_nonneg _ _

theorem shift_ae (f : ℝ → ℝ) (k : ℤ) : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → shift f k x = f (x + k) :=
  ae_of_all _ fun _ hx => indicator_of_mem hx _

namespace Rises
variable (h : Rises f U C)
include h

theorem cellRisk_tree (k : ℤ) {m : ℕ} (hm : 0 < m) (hC : 1 + 2 * C ≤ m) :
    TreeRisk (cap f U k) (shift f k) m (cellRisk hq f k m) := fun _ hT _ hg =>
  piece_risk hq (h.shift_box k) (h.cap_pos k) (((h.cap_le k).trans hC).trans (le_two_pow_size m)) hm
    (le_two_pow_size m) hT hg

/-- The increments of f on (k,k+1], moved to (0,1]. -/
theorem ctrl (k : ℤ) : Ctrl (fun x => f (x + k)) fun x => U (x + k) :=
  fun _ _ _ hxy _ => h.var _ _ (by linarith)

/-- **A bound for all unit intervals.** -/
theorem cell_bound : ∀ᶠ m : ℕ in atTop, ∀ k, (m:ℝ) ^ (2/3:ℝ) * cellRisk hq f k m ≤
    800 * (11 + 8 * (1 + 2 * C)) * cap f U k := by
  have hr : Tendsto (fun m : ℕ => (m:ℝ) ^ (1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + 2 * C),
    hr.eventually_ge_atTop (5 + 4 * (1 + 2 * C)), size_small.eventually (ge_mem_nhds one_pos)]
    with m h1 h2 h3 h4 k
  refine rate_bound (h.cap_pos k) (h.cap_le k) (h.cellRisk_tree hq k h1 h2) h1 h3 h4 (h.ctrl k) ?_
    (shift_ae f k)
  rw [zero_add, add_comm 1]
  exact h.step_le k

theorem cell_zero (hf : BoundedVariationOn f univ) (k : ℤ) :
    Tendsto (fun m : ℕ => (m:ℝ) ^ (2/3:ℝ) * cellRisk hq f k m) atTop (𝓝 0) := by
  refine rate_zero (h.cap_pos k) (cellRisk_nonneg hq f k) ?_ ?_ (shift_ae f k)
  · filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + 2 * C)] with m h1 h2
    exact h.cellRisk_tree hq k h1 h2
  · exact ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_monotoneOn f (fun x => x + (k:ℝ))
      (fun _ _ _ _ hxy => by simpa using hxy) (mapsTo_univ _ _))

/-- The sum over the unit intervals. -/
theorem sum_zero (hf : BoundedVariationOn f univ) :
    Tendsto (fun m : ℕ => ∑' k, (m:ℝ) ^ (2/3:ℝ) * cellRisk hq f k m) atTop (𝓝 0) := by
  have h1 := tendsto_tsum_of_dominated_convergence
    (h.cap_summable.mul_left (800 * (11 + 8 * (1 + 2 * C)))) (h.cell_zero hq hf) (by
      filter_upwards [h.cell_bound hq] with m hm k
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (cellRisk_nonneg hq f k m))]
      exact hm k)
  rwa [tsum_zero] at h1

theorem cellLoss_risk (n : ℕ) (k : ℤ) :
    Integrable (cellLoss hq f n k) (sampleLaw n (tailLaw f)) ∧
      ∫ X, cellLoss hq f n k X ∂sampleLaw n (tailLaw f) = cellRisk hq f k (n/3) := by
  have := h.prob
  have := moved_prob (tailLaw f) k
  have hi : Integrable (fun p => sqDist (piece hq (size (n/3)) (n/3) p) (shift f k))
      (threeLaw (moved (tailLaw f) k) (n/3)) :=
    loss_integrable (measurable_piece hq _ _) (piece_cand hq) (h.shift_box k).cand
  have hp := parts_law (P := tailLaw f) n k
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  rw [← hp.map_eq] at hi
  rw [cellRisk, ← hp.map_eq, integral_map hp.aemeasurable hi.aestronglyMeasurable]
  rfl

/-- The risk is the sum of the risks on the unit intervals. -/
theorem risk_sum {n : ℕ} (hs : Summable fun k => cellRisk hq f k (n/3)) :
    Integrable (fun X => ∫ x, (lineEst hq n X x - f x) ^ 2) (sampleLaw n (tailLaw f)) ∧
      ∫ X, (∫ x, (lineEst hq n X x - f x) ^ 2) ∂sampleLaw n (tailLaw f) =
        ∑' k, cellRisk hq f k (n/3) := by
  have hc := fun k => h.cellLoss_risk hq n k
  have h0 : ∀ k X, 0 ≤ cellLoss hq f n k X := fun k X => sqDist_nonneg _ _
  simp only [← fun X => (loss_sum hq h X).tsum_eq]
  constructor
  · have e : (fun X => ∑' k, cellLoss hq f n k X) =
        fun X => (∑' k, ENNReal.ofReal (cellLoss hq f n k X)).toReal := by
      ext X
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => h0 k X) (loss_sum hq h X).summable,
        ENNReal.toReal_ofReal (tsum_nonneg fun k => h0 k X)]
    have hm := fun k => (hc k).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [e]
    refine integrable_toReal_of_lintegral_ne_top (by fun_prop) ?_
    rw [lintegral_tsum hm]
    simp only [← fun k => ofReal_integral_eq_lintegral_ofReal (hc k).1 (ae_of_all _ (h0 k)),
      (hc _).2]
    exact hs.tsum_ofReal_ne_top
  · have h1 := hasSum_integral_of_summable_integral_norm (fun k => (hc k).1) (by
      simpa only [Real.norm_of_nonneg (h0 _ _), (hc _).2] using hs)
    simpa only [(hc _).2] using h1.tsum_eq.symm

end Rises

/-- **The estimate is good for every density of bounded variation on the line.** -/
theorem line_pilot (hf : LineBV f) : LinePilotRisk f (lineEst hq) := by
  obtain ⟨U, C, h⟩ := hf.rises
  have h3 : Tendsto (fun n : ℕ => n / 3) atTop atTop := Nat.tendsto_div_const_atTop three_ne_zero
  have hs : ∀ᶠ n : ℕ in atTop, Summable fun k => cellRisk hq f k (n/3) := by
    filter_upwards [h3.eventually (h.cell_bound hq), h3.eventually (eventually_gt_atTop 0)] with n h1 h2
    have h4 : (0:ℝ) < ((n/3 : ℕ) : ℝ) ^ (2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast h2) _
    exact (summable_mul_left_iff h4.ne').mp (.of_nonneg_of_le
      (fun k => mul_nonneg h4.le (cellRisk_nonneg hq f k _)) h1 (h.cap_summable.mul_left _))
  refine ⟨fun n => (linePilot hq n).memLp, hs.mono fun n hn => (h.risk_sum hq hn).1, ?_⟩
  have h4 := ((h.sum_zero hq hf.bv).comp h3).const_mul 4
  rw [mul_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)) ?_
  filter_upwards [hs, h3.eventually (eventually_gt_atTop 0)] with n h1 h2
  rw [(h.risk_sum hq h1).2, Function.comp_apply, tsum_mul_left, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun k => cellRisk_nonneg hq f k _)
  have e : (4:ℝ) = 8 ^ (2/3:ℝ) := by
    rw [show (8:ℝ) = 2 ^ (3:ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
  rw [e, ← Real.mul_rpow (by norm_num) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  exact_mod_cast (by omega : n ≤ 8 * (n/3))

/-- **One estimate for all densities of bounded variation on the line.** -/
theorem lineOnePilot : LineOnePilot :=
  ⟨lineEst oneTree_good, linePilot oneTree_good, fun _ hf => line_pilot oneTree_good hf⟩

end OracleCount.JumpRisk
