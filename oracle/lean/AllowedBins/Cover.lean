module
public import AllowedBins.Cells
public import Penalised.Comparison
import Mathlib.Tactic

/-! A partition W whose cells are no longer than the bins of C that they meet. Then the cells
that meet a bin c have total length at most 3|c|, and each cell meets at most two bins. -/
open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open scoped Classical

/-- The cells of W that meet the bin c. -/
def meeting (W : Bins) (c : ℝ × ℝ) : Bins := W.filter fun e => e.1 < c.2 ∧ c.1 < e.2

/-- The cells of W are no longer than the bins of C that they meet. -/
def Finer (W C : Bins) : Prop := ∀ c ∈ C, ∀ e ∈ meeting W c, e.2-e.1 ≤ c.2-c.1

variable {W C : Bins} {c : ℝ × ℝ} {S : ℝ × ℝ → ℝ}

theorem meeting_length (hW : FreePartition W) (hC : FreePartition C) (h : Finer W C) (hc : c ∈ C) :
    ∑ e ∈ meeting W c, (e.2-e.1) ≤ 3*(c.2-c.1) := by
  have h1 (e) (he : e ∈ meeting W c) : e ∈ W := (Finset.mem_filter.1 he).1
  have h2 : ∑ e ∈ meeting W c, (e.2-e.1) =
      volume.real (⋃ e ∈ meeting W c, Ico e.1 e.2) := by
    rw [measureReal_biUnion_finset (fun a ha b hb hab => hW.disjoint (h1 a ha) (h1 b hb) hab)
      (fun _ _ => measurableSet_Ico)]
    exact Finset.sum_congr rfl fun e he => by
      rw [Real.volume_real_Ico_of_le (hW.proper e (h1 e he)).2.1.le]
  have h3 : (⋃ e ∈ meeting W c, Ico e.1 e.2) ⊆ Ico (c.1-(c.2-c.1)) (c.2+(c.2-c.1)) := by
    refine iUnion₂_subset fun e he => ?_
    have h4 := h c hc e he
    obtain ⟨h5, h6⟩ := (Finset.mem_filter.1 he).2
    exact Ico_subset_Ico (by linarith) (by linarith)
  rw [h2]
  refine (measureReal_mono h3 (by simp)).trans ?_
  rw [Real.volume_real_Ico]
  refine max_le (by linarith) ?_
  obtain ⟨e, he⟩ | h7 := (meeting W c).eq_empty_or_nonempty.symm
  · have := h c hc e he
    have := (hW.proper e (h1 e he)).2.1
    linarith
  · linarith [(hC.proper c hc).2.1]

theorem meets_two (hC : FreePartition C) (h : Finer W C)
    {e : ℝ × ℝ} (he : e ∈ W) : (C.filter fun c => e.1 < c.2 ∧ c.1 < e.2).card ≤ 2 := by
  have h1 : (C.filter fun c => e.1 < c.2 ∧ c.1 < e.2) ⊆
      (C.filter fun c => c.1 ≤ e.1 ∧ e.1 < c.2) ∪
        (C.filter fun c => (e.1 < c.2 ∧ c.1 < e.2) ∧ e.1 < c.1) := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hc
    rcases le_or_gt c.1 e.1 with h4 | h4
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h4, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, ⟨h2, h3⟩, h4⟩)
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_ : _ ≤ 1+1))
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hb
    rcases hC.sep a a1 b b1 with h | h | h
    · exact h
    · linarith
    · linarith
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hb
    have la := h a a1 e (Finset.mem_filter.2 ⟨he, a2⟩)
    have lb := h b b1 e (Finset.mem_filter.2 ⟨he, b2⟩)
    rcases hC.sep a a1 b b1 with h | h | h
    · exact h
    · linarith [b2.2]
    · linarith [a2.2]

/-- The noise of the bins of C is controlled by the noise of the cells of W. -/
theorem cover_sum (hW : FreePartition W) (hC : FreePartition C) (h : Finer W C) :
    ∑ c ∈ C, (∑ e ∈ meeting W c, 2*S e)^2/(c.2-c.1) ≤ 24*∑ e ∈ W, S e^2/(e.2-e.1) := by
  have hw (e) (he : e ∈ W) : 0 < e.2-e.1 := sub_pos.2 (hW.proper e he).2.1
  have h1 (c) (hc : c ∈ C) : (∑ e ∈ meeting W c, 2*S e)^2/(c.2-c.1) ≤
      12*∑ e ∈ meeting W c, S e^2/(e.2-e.1) := by
    have hl := sub_pos.2 (hC.proper c hc).2.1
    have h2 := meeting_length hW hC h hc
    have h3 : (∑ e ∈ meeting W c, S e)^2 ≤
        (∑ e ∈ meeting W c, S e^2/(e.2-e.1)) * ∑ e ∈ meeting W c, (e.2-e.1) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun e he => div_nonneg (sq_nonneg _) (hw e (Finset.mem_filter.1 he).1).le)
        (fun e he => (hw e (Finset.mem_filter.1 he).1).le) fun e he => ?_
      rw [div_mul_cancel₀ _ (hw e (Finset.mem_filter.1 he).1).ne']
    have h4 : 0 ≤ ∑ e ∈ meeting W c, S e^2/(e.2-e.1) :=
      Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _) (hw e (Finset.mem_filter.1 he).1).le
    rw [div_le_iff₀ hl, ← Finset.mul_sum, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : ∑ c ∈ C, ∑ e ∈ meeting W c, S e^2/(e.2-e.1) ≤ 2*∑ e ∈ W, S e^2/(e.2-e.1) := by
    simp only [meeting, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast meets_two hC h he)
      (div_nonneg (sq_nonneg _) (hw e he).le)
  linarith

end OracleCount.AllowedBins
