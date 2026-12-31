module
public import GridCounts.StableRampPath
import Mathlib.Tactic

/-! # Quadratic responses on a regular grid

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Across disjoint ramps of length d the overlaps with a bin sum to
at most its width. Bound one factor of each squared overlap by the
smaller of d and the width.
-/

open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

variable {S : Set ℝ} {r p q d : ℝ} {x : ℕ → ℝ} {j : ℕ}

theorem ramp_grid (hd : 0 < d) (n : ℕ) (z : ℝ) :
    ∑ i ∈ range n, ramp (i*d) (((i:ℝ)+1)*d) z = ramp 0 (n*d) z := by
  induction n with
  | zero => simp [ramp]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_add,Nat.cast_one]
    have ha : 0 ≤ n*d := by positivity
    have hb : n*d ≤ ((n:ℝ)+1)*d := by linarith only [hd]
    unfold ramp
    grind

theorem ramp_grid_quad (hd : 0 < d) (hpq : p < q) (n : ℕ) :
    ∑ i ∈ range n, (ramp (i*d) (((i:ℝ)+1)*d) q - ramp (i*d) (((i:ℝ)+1)*d) p)^2/(q-p) ≤
      min d (q-p) := by
  have hw := sub_pos.mpr hpq
  rw [← sum_div,div_le_iff₀ hw]
  let g (i : ℕ) := ramp (i*d) (((i:ℝ)+1)*d) q - ramp (i*d) (((i:ℝ)+1)*d) p
  have hs : ∑ i ∈ range n, g i ≤ q-p := by
    unfold g
    rw [sum_sub_distrib,ramp_grid hd,ramp_grid hd]
    exact (ramp_step hpq.le).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (le_min hd.le hw.le))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : i*d ≤ ((i:ℝ)+1)*d := by linarith only [hd]
  obtain ⟨hl,hu⟩ := ramp_step (a:=i*d) (b:=((i:ℝ)+1)*d) hpq.le
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_min ((ramp_step_le hi).trans_eq (by ring)) hu) hl

theorem Route.rampQuad_sum (hx : Route S 0 r x j) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∑ i ∈ range n, rampQuad (i*d) (((i:ℝ)+1)*d) x j) ≤
      ∑ k ∈ range j, min d (x (k+1)-x k) := by
  unfold rampQuad
  rw [sum_comm]
  exact sum_le_sum fun k hk => ramp_grid_quad hd (hx.inc k (mem_range.mp hk)) n

end OracleCount.GridCone
