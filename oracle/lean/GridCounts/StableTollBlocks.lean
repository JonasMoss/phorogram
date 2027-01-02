module
public import GridCounts.StableTollBarrier
import Mathlib.Tactic

/-! # Summing local savings on three consecutive blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Separate the enlarged intervals by residue modulo four. Treat the
initial block separately, since it has no earlier knots.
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

theorem tollBlock.start (hi : i ∈ range (j/K)) (hK : 0 < K) :
    (i+1)*K ≤ j :=
  (Nat.le_div_iff_mul_le hK).mp (mem_range.mp hi)

theorem tollBlock.family {A : Finset ℕ} (hK : 0 < K) (hA : A ⊆ range (j/K))
    (hm : ∀ i ∈ A, ∀ k ∈ A, i % 4 = k % 4) :
    tollFamily A (fun i => i*K) (fun i => tollBlock j K (i+2)) j := by
  constructor
  · intro i hi
    have hh := tollBlock.start (hA hi) hK
    unfold tollBlock
    simp only [Nat.succ_mul] at hh ⊢
    omega
  intro i hi k hk hn
  have he := hm i hi k hk
  have hsep (i k : ℕ) (h : i+3 < k) : tollBlock j K (i+2) < k*K :=
    (min_le_left ..).trans_lt (Nat.mul_lt_mul_of_pos_right h hK)
  rcases lt_or_gt_of_ne hn with h|h
  · exact .inl (hsep i k (by omega))
  exact .inr (hsep k i (by omega))

theorem tollShort.three (h : tollShort S W x j (3*K) v e) (hK : 0 < K) :
    (∑ i ∈ range (j/K), tollLocal S W x (i*K) (tollBlock j K (i+2)) v) ≤
      4*(e*|v|) := by
  let A := range (j/K)
  let F := fun i => tollLocal S W x (i*K) (tollBlock j K (i+2)) v
  have h₁ (r) (_ : r ∈ range 4) : (∑ i ∈ A with i%4 = r, F i) ≤ e*|v| := by
    refine h _ (fun i => i*K) (fun i => tollBlock j K (i+2))
      (tollBlock.family hK (filter_subset _ _) (fun i hi k hk =>
        (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)) ?_
    intro i _
    exact (min_le_left ..).trans (by rw [Nat.add_assoc, Nat.add_mul])
  have he : (∑ r ∈ range 4, ∑ i ∈ A with i%4 = r, F i) = ∑ i ∈ A, F i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [Nat.mod_lt i (by decide : 0 < 4)]
  have hs := sum_le_sum h₁
  rw [he,sum_const,card_range,nsmul_eq_mul] at hs
  norm_num at hs
  exact hs

theorem tollShort.first (h : tollShort S W x j (3*K) v e)
    (hx : Route S l r x j) (hK : 0 < K) (he : 0 ≤ e) :
    tollGain S l x (fee W id v) (tollBlock j K 0) ≤ e*|v| := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp only [tollBlock,Nat.min_zero,tollGain,hx.left]
    have h₀ := hx.edgeExcess_sum (fee W id v)
    have hl : l = r := hx.left.symm.trans hx.right
    rw [← hl] at h₀
    rw [range_zero,sum_empty] at h₀
    exact h₀.ge.trans (mul_nonneg he (abs_nonneg _))
  have hi : tollFamily {0} (fun _ : ℕ => 0) (fun _ => tollBlock j K 0) j := by
    simp [tollFamily,tollBlock,hK,hj]
  have hh := h _ _ _ hi (by intro i _; simp [tollBlock]; omega)
  rw [sum_singleton,tollLocal,hx.left] at hh
  exact hh

end OracleCount.GridCone
