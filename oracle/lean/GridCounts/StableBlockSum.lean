module
public import GridCounts.StableBlockTransfer
public import GridCounts.StableShell
import Mathlib.Tactic

/-! # Summing the single-site comparison

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The selection term costs at most one copy of the optimal knot count.
Choose the mesh small enough that even the accumulated Gaussian tail
has the same inverse-shift-count gain.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


namespace BlockSpec

variable {P : BlockSpec} {k i j r : ℕ} {z h d : ℝ} {W V : ℝ → ℝ} {x : ℕ → ℝ}

theorem mass_step {A t C : ℝ} (ht : 1 ≤ t) (hut : P.u*t^5 = 1)
    (hH : 0 < P.H) (hn : 0 < P.n) (hA : 0 < A) (hsz : P.n*(3*P.H) ≤ A/t^4)
    (ha : 40*A^2 ≤ t) (htail : 64*(20*A)^4/t^2 ≤ 1/(P.n:ℝ)) (hk : 0 < k)
    (hmean : (∫ p, (lineBins k P.u 0 p : ℝ) ∂lineLaw) + 1 ≤ C*((k:ℝ)*P.u)*t) (r : ℕ) :
    P.mass k (r+1) P.H ≤ exp 1 / P.n * (C*((k:ℝ)*P.u)*t + P.mass k r P.wide) +
      ((k:ℝ)*P.u)*t/P.n := by
  have hu := P.hu
  have ht' := zero_lt_one.trans_le ht
  let F := fun z => {p | splitUsed (latticeSites 0 P.u) 0 (P.u*k) z (linePath p)}
  have hf (z) : MeasurableSet (F z) := measurableSet_splitUsed (W := linePath)
    (sampleSites_finite 0 0 (P.u*k) hu) (fun _ _ => by unfold linePath; fun_prop) z
  have hc := stable_charge hk hu hf fun _ _ h _ _ h₀ he hb => h (hb.route h₀ he) hb
  have he := shift_prob hH hn (by positivity) (by positivity) hsz
    (stable_cutoff hA hu ht hut ha) k r
  refine (sum_le_sum (s := stableGrid k hu) fun z _ => he z).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hc.trans hmean) le_rfl)
    (by positivity)) ?_
  refine ((mul_le_mul_of_nonneg_right (stableGrid_card k hu) (by positivity)).trans
    (stable_scale_tail hA hu ht hut hk)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail
    (by positivity : 0 ≤ (k:ℝ)*P.u)) ht'.le).trans_eq (by ring)

end BlockSpec
end OracleCount.GridCone
