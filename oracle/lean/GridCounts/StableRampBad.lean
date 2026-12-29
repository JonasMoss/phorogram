module
public import GridCounts.StableRampLoss
public import GridCounts.StableRampSum
import Mathlib.Tactic

/-! # Charging intervals with a large change of height difference

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
In each interval test all near paths at once. Sum the signed losses and pay the quadratic terms with the truncated widths of one optimum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def rampBad (S : Set ℝ) (r γ H d : ℝ) (n : ℕ) (W : ℝ → ℝ) :=
  (range n).filter fun i : ℕ =>
    ∃ x j y m, turnNear S 0 r γ W x j ∧ turnNear S 0 r γ W y m ∧
      H < |rampLin W (i*d) (((i:ℝ)+1)*d) x j - rampLin W (i*d) (((i:ℝ)+1)*d) y m|

variable {S : Set ℝ} {r d γ h H : ℝ} {n : ℕ}

theorem ramp_grid_in {i : ℕ} (hd : 0 < d) (hn : (n:ℝ)*d ≤ r) (hi : i ∈ range n) :
    0 ≤ i*d ∧ (i:ℝ)*d ≤ ((i:ℝ)+1)*d ∧ ((i:ℝ)+1)*d ≤ r := by
  have hn' : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le,
    (mul_le_mul_of_nonneg_right hn' hd.le).trans hn⟩

theorem Route.rampBad_le {W : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : Route S 0 r x j) (ht : BestPath S (fee W id 0) x j)
    (hf : (S ∩ Icc 0 r).Finite) (hd : 0 < d) (hn : (n:ℝ)*d ≤ r)
    (hh : 0 ≤ h) (he : 3*γ + 2*h^2*d ≤ 2*h*H) :
    γ*((rampBad S r γ H d n W).card:ℝ) ≤
      (∑ i ∈ range n, rampLoss S r (i*d) (((i:ℝ)+1)*d) h W) +
        2*h^2*∑ k ∈ range j, min d (x (k+1)-x k) := by
  have hz : 0 ≤ 2*h^2 := by positivity
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hx.rampQuad_sum hd n) hz))
  rw [mul_sum,← sum_add_distrib,show γ*((rampBad S r γ H d n W).card:ℝ) =
    ∑ _i ∈ rampBad S r γ H d n W, γ by simp [mul_comm],rampBad,sum_filter]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ha,hab,hb⟩ := ramp_grid_in hd hn hi
  split_ifs with hbad
  · obtain ⟨y,m,z,l,hy,hz',hgap⟩ := hbad
    have hu := (mul_le_mul_of_nonneg_left hgap.le (show 0 ≤ 2*h by positivity)).trans
      (hy.rampLin_compare hz' hf ha hab hb hh)
    rw [show ((i:ℝ)+1)*d-i*d = d by ring] at hu
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hz (hx.rampQuad_bounds ha hab hb).1))
    linarith only [he,hu]
  · exact hx.rampLoss_floor ht hf _ _ _

end OracleCount.GridCone
