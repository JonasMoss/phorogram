module

public import PseudoRegular.PhaseMetric
import Mathlib.Tactic

open Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
variable {m j : ℕ}

/-- A telescoping bound for the total error on all refinement levels. -/
theorem phase_chain_sum (r : ScanRun m j) (δ : ℝ) (s : ℕ → ScanRun m j)
    {u : ℝ} (hu : 1 ≤ u) (hd : ∀ k : ℕ, r.distance (s k) δ ≤ 1/(16:ℝ)^k)
    (g : ℕ → ℝ)
    (hi : ∀ k : ℕ, (s (k+1)).noise δ g - (s k).noise δ g ≤ 8/(4:ℝ)^k*(u+100*(k+1:ℝ))) :
    r.noise δ g ≤ (s 0).noise δ g + 2000*u := by
  have ht : Tendsto (fun k : ℕ => 1/(16:ℝ)^k) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (16:ℝ)⁻¹) (by norm_num)
  have h := r.noise_limit δ s
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun k => by unfold ScanRun.distance; positivity) hd) g
  let B := fun k : ℕ => 2000 * (u + k) / (4:ℝ)^k
  have hh (k : ℕ) : 8/(4:ℝ)^k*(u+100*(k+1:ℝ)) ≤ B k - B (k+1) := by
    unfold B
    rw [pow_succ,Nat.cast_succ]
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he (k : ℕ) : (s k).noise δ g + B k ≤ (s 0).noise δ g + 2000*u := by
    induction k with
    | zero => simp [B]
    | succ k ih => linarith [hi k,hh k]
  refine le_of_tendsto h (Eventually.of_forall fun k => ?_)
  have hp : 0 ≤ B k := by
    have : 0 < u := by linarith
    unfold B
    positivity
  exact (le_add_of_nonneg_right hp).trans (he k)

end OracleCount.PseudoRegular
