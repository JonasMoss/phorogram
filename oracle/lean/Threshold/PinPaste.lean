module

public import Threshold.PinVal
import Mathlib.Tactic

/-! # Pasting partitions of the blocks

Partitions of the blocks together form a partition of [0,1], and cost and price add up. So the sum
of the pinned values is at least the least priced cost. This holds for every sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount AlmostSure

variable {f : ℝ → ℝ} {t : ℝ} {n : ℕ} {z : ℕ → ℝ}

/-- Partitions of the first k blocks together. -/
theorem paste_parts (hz : Monotone z) {P : ℕ → Bins} {k : ℕ}
    (hP : ∀ J < k, PartOn (z J) (z (J+1)) (P J)) (φ : ℝ × ℝ → ℝ) :
    ∃ B, PartOn (z 0) (z k) B ∧ ∑ e ∈ B, φ e = ∑ J ∈ Finset.range k, ∑ e ∈ P J, φ e := by
  classical
  induction k with
  | zero => exact ⟨∅, .empty _, by simp⟩
  | succ k ih =>
    obtain ⟨B, h1, h2⟩ := ih fun J hJ => hP J (by omega)
    have h3 := hP k (by omega)
    refine ⟨B ∪ P k, h1.union h3 (hz k.zero_le) (hz k.le_succ), ?_⟩
    rw [Finset.sum_union (h1.disjoint h3), h2, Finset.sum_range_succ]

/-- **Step 5.** A lower bound for the priced loss of all partitions of [0,1] is a lower bound for
the sum of the pinned values, for every sample. -/
theorem pin_paste (h : H1Density f) (t : ℝ) (hn : 0 < n) (X : Fin n → ℝ) {m : ℝ}
    (hm : ∀ B : Bins, FreePartition B → m ≤ n * histLoss f X B + t * B.card) :
    m ≤ ∑ J ∈ Finset.range (blockNum n), pinBlock f t n J (draw n X) := by
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  have hlt (J : ℕ) : ends n J < ends n (J+1) := by
    unfold ends; push_cast; gcongr; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hex (J : ℕ) : ∃ P, PartOn (ends n J) (ends n (J+1)) P ∧
      ∑ e ∈ P, (binCost (ext f) n (draw n X) e + t) < pinBlock f t n J (draw n X) +
        ε / blockNum n := by
    have : Nonempty {P : Bins // PartOn (ends n J) (ends n (J+1)) P} := ⟨⟨_, .single (hlt J)⟩⟩
    obtain ⟨P, h1⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (pinBlock f t n J (draw n X))
      (div_pos hε hK))
    exact ⟨P.1, P.2, h1⟩
  choose P h1 h2 using hex
  obtain ⟨B, h3, h4⟩ := paste_parts (ends_mono n) (k := blockNum n) (fun J _ => h1 J)
    fun e => binCost (ext f) n (draw n X) e + t
  have e0 : ends n 0 = 0 := by simp [ends]
  have e1 : ends n (blockNum n) = 1 := div_self hK.ne'
  rw [e0, e1] at h3
  have hB := PartOn.free.mp h3
  rw [Finset.sum_add_distrib, cost_eq h.dens.cont hn X hB, histLoss_ext, Finset.sum_const,
    nsmul_eq_mul, mul_comm _ t] at h4
  refine (hm B hB).trans (h4.trans_le ((Finset.sum_le_sum fun J _ => (h2 J).le).trans_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hK.ne']

end OracleCount.Threshold
