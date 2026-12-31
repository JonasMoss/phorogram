module
public import GridCounts.StableVisitSkeletonCost
public import GridCounts.StableMarkUnion
public import GridCounts.StableSideRare
import Mathlib.Tactic

/-! # Counting all sparse lists of anchor times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Encode the retained times by their positive integer widths. Sum the
Gaussian probability bound over all width codes, including those that
do not end at the prescribed horizon. No optimizer is fixed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {j k : ℕ} {t u K : ℝ}

def visitSkeletonTest (t K : ℝ) (j : ℕ) (x : ℕ → ℝ) (W : ℝ → ℝ) : Prop :=
  markBudget t x j ≤ K*t ∧ ∀ i < j-1,
    |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ visitTurnCap t x i

def visitSkeletons (t u K : ℝ) (k j : ℕ) (W : ℝ → ℝ) :=
  (univ : Finset (Fin j → Fin k)).filter fun f => visitSkeletonTest t K j (decodeWidth u f) W

theorem measurableSet_visitSkeletonTest (t K : ℝ) (j : ℕ) (x : ℕ → ℝ) :
    MeasurableSet {p | visitSkeletonTest t K j x (linePath p)} := by
  by_cases hb : markBudget t x j ≤ K*t
  case neg => simp [visitSkeletonTest,hb]
  simp only [visitSkeletonTest,hb,true_and]
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by unfold edgeTurn edgeSlope linePath; fun_prop) measurable_const

theorem visit_skeleton_sum (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hK : 0 < K) (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ K*t) (k : ℕ) :
    (∑ f : Fin j → Fin k, lineLaw.real {p | visitSkeletonTest t K j (decodeWidth u f) (linePath p)})
      ≤ t^3 * exp (20*K*t) := by
  have hp (m : Fin k) : 0 ≤ boostCell t 1 m := (markBoost_pos ht one_pos (by positivity)).le
  have h (f : Fin j → Fin k) (_ : f ∈ univ) :
      lineLaw.real {p | visitSkeletonTest t K j (decodeWidth u f) (linePath p)} ≤
        t^3 * exp (15*K*t) * ∏ i, boostCell t 1 (f i) := by
    have hi (i : ℕ) (hij : i < j) : decodeWidth u f i < decodeWidth u f (i+1) := by
      apply sub_pos.mp
      rw [decodeWidth_step f ⟨i,hij⟩]
      positivity
    by_cases hb : markBudget t (decodeWidth u f) j ≤ K*t
    · rw [← decodeWidth_prod ht hut]
      simpa only [visitSkeletonTest,hb,true_and] using visit_skeleton_cost ht hK hj hi hb
    simp only [visitSkeletonTest,hb,false_and,Set.ofPred_false,measureReal_empty]
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ => hp _)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,← Fintype.sum_pow]
  have hsum : ∑ m : Fin k, boostCell t 1 m ≤ 16 := by
    have hv := markBoost_sum ht one_pos k
    rw [← Fin.sum_univ_eq_sum_range] at hv
    exact hv
  have hm := mark_pow (hsum.trans (show (16:ℝ) ≤ 32 by norm_num))
    (sum_nonneg fun i _ => hp i) j
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

theorem visit_skeleton_tail (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hK : 0 < K) (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ K*t) (k : ℕ) :
    lineLaw.real {p | exp (21*K*t) ≤ ((visitSkeletons t u K k j (linePath p)).card:ℝ)}
      ≤ t^3 * exp (-(K*t)) := by
  let E (f : Fin j → Fin k) := {p | visitSkeletonTest t K j (decodeWidth u f) (linePath p)}
  let F (f : Fin j → Fin k) := (E f).indicator fun _ => (1:ℝ)
  let N (p : Path × Path) := ∑ f, F f p
  have hE (f) : MeasurableSet (E f) := measurableSet_visitSkeletonTest _ _ _ _
  have hi (f) (_ : f ∈ univ) : Integrable (F f) lineLaw := (integrable_const _).indicator (hE f)
  have hN (p) : N p = ((visitSkeletons t u K k j (linePath p)).card:ℝ) := by
    simp only [N,F,E,Set.indicator,sum_boole,visitSkeletons,Set.mem_ofPred_eq]
  have hp : ∀ᵐ p ∂lineLaw, 0 ≤ N p :=
    ae_of_all _ fun p => (Nat.cast_nonneg _).trans_eq (hN p).symm
  simp_rw [← hN]
  apply le_of_mul_le_mul_left _ (exp_pos (21*K*t))
  refine (mul_meas_ge_le_integral_of_nonneg hp (integrable_finsetSum _ hi) _).trans ?_
  rw [integral_finsetSum _ hi]
  refine (sum_congr rfl (fun f _ => integral_indicator_one (μ:=lineLaw) (hE f))).trans_le ?_
  refine (visit_skeleton_sum ht hu hut hK hj hj' k).trans_eq ?_
  rw [mul_left_comm,← exp_add]
  ring_nf

end OracleCount.GridCone
