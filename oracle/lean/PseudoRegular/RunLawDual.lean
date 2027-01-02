module

public import PseudoRegular.RunLawGain
import Mathlib.Tactic

/-! # Supporting prices at large run budgets -/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Budget Tolerance

variable {f T : ℝ → ℝ} {a c : ℝ}

/-- A uniform bound on the price times the budget suffices for convergence to zero,
even if the weighted roughness integral is infinite. -/
theorem Maximizes.vanishes (hm : Maximizes f T) (h : H1Density f) :
    Tendsto T atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with l hl using hb.trans (hm l hl).1
  · intro b hb
    filter_upwards [eventually_gt_atTop 0,
      eventually_gt_atTop ((limitingC f - runG f 0) / b)] with l hl h1
    obtain ⟨ht, h2⟩ := hm l hl
    refine lt_of_mul_lt_mul_left ?_ hl.le
    linarith [(div_lt_iff₀ hb).mp h1, runG_le h ht.le, h2 0 le_rfl]
  · filter_upwards [eventually_gt_atTop 0] with l hl using (hm l hl).1

/-- A supporting line at the chosen price has slope equal to the budget. -/
theorem Maximizes.scaled_of_gain (hm : Maximizes f T) (h : H1Density f)
    (hg : Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (runG f s - runG f 0)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun l => l * (T l)^(1/6:ℝ)) atTop (𝓝 (5/6*a)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(hm.vanishes h).eventually (PriceLimit.above_law hg (half_pos hε)),
    eventually_gt_atTop 0] with l h1 hl
  rw [Real.dist_eq, mul_comm l]
  exact (h1 l fun s hs => by linarith [(hm l hl).2 s hs]).trans_lt (half_lt_self hε)

theorem Maximizes.large_budget_scale (hm : Maximizes f T) (hu : RunLaw c)
    (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun l => l * (T l)^(1/6:ℝ)) atTop (𝓝 (5/6*c*(budgetQ f).toReal)) := by
  rw [mul_assoc]
  apply hm.scaled_of_gain h
  rw [runG_free]
  exact hu.gain h hQ

/-- Every choice of supporting prices has the same sixth-power equivalent. -/
theorem Maximizes.large_budget_price (hm : Maximizes f T) (hu : RunLaw c)
    (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun l => l^6 * T l) atTop (𝓝 ((5/6*c*(budgetQ f).toReal)^6)) := by
  refine ((hm.large_budget_scale hu h hQ).pow 6).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [mul_pow, ← Real.rpow_mul_natCast (hm l hl).1.le]
  norm_num

end OracleCount.PseudoRegular
