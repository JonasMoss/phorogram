module
public import GridCounts.StableRamp
import Mathlib.Tactic

/-! # Response of a route to a ramp

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Linear and quadratic terms add over the bins. Each overlap is at most its bin width, so the quadratic term is at most the length of the ramp.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S T : Set ℝ} {r a b h : ℝ} {x : ℕ → ℝ} {j : ℕ} {W : ℝ → ℝ}

theorem ramp_left (ha : 0 ≤ a) (hab : a ≤ b) : ramp a b 0 = 0 := by
  rw [ramp,max_eq_left ha,min_eq_right hab,sub_self]

theorem ramp_right (hab : a ≤ b) (hb : b ≤ r) : ramp a b r = b-a := by
  rw [ramp,max_eq_right (hab.trans hb),min_eq_left hb]

theorem ramp_step_le {p q : ℝ} (hab : a ≤ b) : ramp a b q - ramp a b p ≤ b-a := by
  unfold ramp
  grind

theorem Route.ramp_sum (hx : Route S 0 r x j) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ∑ i ∈ range j, (ramp a b (x (i+1))-ramp a b (x i)) = b-a := by
  rw [sum_range_sub (fun i => ramp a b (x i)),hx.left,hx.right,ramp_left ha hab,
    ramp_right hab hb,sub_zero]

theorem Route.rampQuad_bounds (hx : Route S 0 r x j) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    0 ≤ rampQuad a b x j ∧ rampQuad a b x j ≤ b-a := by
  constructor
  · exact sum_nonneg fun i hi => div_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (hx.inc i (mem_range.mp hi)).le)
  refine le_trans ?_ (hx.ramp_sum ha hab hb).le
  refine sum_le_sum fun i hi => ?_
  have hp := hx.inc i (mem_range.mp hi)
  obtain ⟨hl,hu⟩ := ramp_step (a:=a) (b:=b) hp.le
  rw [div_le_iff₀ (sub_pos.mpr hp),sq]
  exact mul_le_mul_of_nonneg_left hu hl

theorem Route.rampLin_bound (hx : Route S 0 r x j) (ht : BestPath T (fee W id 0) x j)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    |rampLin W a b x j - (b-a)*edgeSlope W 0 r| ≤ (b-a)*r := by
  rw [rampLin,← hx.ramp_sum ha hab hb,sum_mul,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hl := (ramp_step (a:=a) (b:=b) (hx.inc i (mem_range.mp hi)).le).1
  rw [← mul_sub,abs_mul,abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (by simpa using hx.slope_secant_le_length ht (mem_range.mp hi)) hl

theorem Route.rampTilt_cost (hx : Route S 0 r x j) (W : ℝ → ℝ) (a b h : ℝ) :
    pathCost (fee (rampTilt W a b h) id 0) x 0 j =
      pathCost (fee W id 0) x 0 j + 2*h*rampLin W a b x j + h^2*rampQuad a b x j := by
  simp only [pathCost,Nat.Ico_zero_eq_range,rampLin,rampQuad,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hp := sub_pos.mpr (hx.inc i (mem_range.mp hi))
  simp only [fee,energy,rampTilt,edgeSlope]
  field_simp
  ring

end OracleCount.GridCone
