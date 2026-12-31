module
public import GridCounts.StableTollObstacles
import Mathlib.Tactic

/-! # Savings carried by the large block barriers

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The first block and all enlarged intervals cost five copies of the
local budget. Truncation costs at most H per positive barrier.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j m a b c d : ℕ} {ι : Type} {I : Finset ι} {f g : ι → ℕ}
variable {K i : ℕ} {e : ℝ}

def tollBarrierTail (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v H : ℝ) :=
  ∑ i ∈ range (j/K), max 0 (tollBarrier S l W x j K i v - H)

theorem tollShort.barrier_tail {H : ℝ}
    (h : tollShort S W x j (3*K) v e) (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hK : 0 < K) (he : 0 ≤ e) (hH : 0 ≤ H) :
    let gap := tollGain S l x (fee W id v) j - tollBarrierTail S l W x j K v H
    0 ≤ gap ∧ gap ≤ 5*(e*|v|) + (tollObstacles S l W x j K v).card*H := by
  intro gap
  let G := tollGain S l x (fee W id v)
  let B := tollBlock j K
  let T (i : ℕ) := tollBarrier S l W x j K i v
  let U (i : ℕ) := tollLocal S W x (i*K) (B (i+2)) v
  have hj : B (j/K) = j := by
    apply min_eq_right
    exact (Nat.lt_mul_div_succ j hK).le.trans_eq (Nat.mul_comm _ _)
  have hsum : (∑ i ∈ range (j/K), (G (B (i+1))-G (B i))) = G j - G (B 0) := by
    rw [sum_range_sub (fun i => G (B i)),hj]
  have h₀ : 0 ≤ G (B 0) := by
    have hh := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites])
      (show B 0 ≤ j from min_le_right ..) (fee W id v)).2
    rw [tollPrefix_empty] at hh
    exact sub_nonneg.mpr hh
  constructor
  · apply sub_nonneg.mpr
    refine le_trans ?_ (hsum.le.trans (sub_le_self _ h₀))
    refine sum_le_sum fun i hi => max_le (sub_nonneg.mpr
      (hx.toll_gain_mono hs (by unfold B tollBlock; gcongr; omega) (min_le_right ..) _)) ?_
    have hb : i*K ≤ B (i+2) := by
      refine le_min (by gcongr; omega) ?_
      exact (Nat.mul_le_mul_right K i.le_succ).trans (tollBlock.start hi hK)
    have hh : 0 ≤ U i := sub_nonneg.mpr (hx.slide_segment_part hs hb
      (min_le_right ..) (fun n _ hn => hx.mem _ (hn.trans (min_le_right ..))) _)
    exact (sub_le_self _ hH).trans (sub_le_self _ hh)
  have ht (i : ℕ) (_ : i ∈ range (j/K)) : G (B (i+1)) - G (B i) ≤
      U i + max 0 (T i-H) + (if 0 < T i then H else 0) := by
    rw [show G (B (i+1)) - G (B i) = T i + U i from (sub_add_cancel _ _).symm]
    split
    · linarith only [le_max_right 0 (T i-H)]
    · rename_i hn
      linarith only [le_max_left 0 (T i-H),le_of_not_gt hn]
  have hh := sum_le_sum ht
  rw [hsum,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hh
  change G j - ∑ i ∈ range (j/K), max 0 (T i-H) ≤
    5*(e*|v|) + ((range (j/K)).filter (fun i => 0 < T i)).card*H
  have h₁ : G (B 0) ≤ e*|v| := tollShort.first h hx hK he
  have h₂ : ∑ i ∈ range (j/K), U i ≤ 4*(e*|v|) := tollShort.three h hK
  linarith only [hh,h₁,h₂]

end OracleCount.GridCone
