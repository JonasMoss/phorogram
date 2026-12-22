module

public import Count.TwoCost
public import Count.BufferPatch

/-! A downward step cannot occur in an exact optimum. The merged bin
uses only previously admissible knots, including on a fixed grid. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {l x r : ℝ}

theorem NearFit.adjacent_heights (h : NearFit X allowed B 0)
    (he : (l,x) ∈ B) (hf : (x,r) ∈ B) :
    sampleHeight X l x ≤ sampleHeight X x r := by
  obtain ⟨hl,hlx,_⟩ := h.valid.proper _ he
  obtain ⟨_,hxr,hr⟩ := h.valid.proper _ hf
  change l < x at hlx
  change x < r at hxr
  have kl : IsKnot B l := by
    intro e h₁ h₂
    have hs := h.valid.sep _ h₁ _ he
    simp only at hs
    rcases hs with h'|h'|h'
    · subst e; exact (lt_irrefl _ h₂).elim
    · exact h'
    · linarith
  have kr : IsKnot B r := by
    intro e h₁ h₂
    have hs := h.valid.sep _ h₁ _ hf
    simp only at hs
    rcases hs with h'|h'|h'
    · subst e; exact le_rfl
    · exact h'.trans hxr.le
    · linarith
  have hm := h.replace_loss hl (hlx.trans hxr) hr kl kr
    (Patch.singleton (hlx.trans hxr) (h.valid.knots _ he).1 (h.valid.knots _ hf).2)
  have hin : ({(l,x),(x,r)} : Bins) ⊆ insideBins B l r := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨he,le_rfl,hxr.le⟩
    · exact Finset.mem_filter.mpr ⟨hf,hlx.le,le_rfl⟩
  have hsum : totalLoss X {(l,x),(x,r)} ≤ totalLoss X (insideBins B l r) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hin ?_
    intro f hf' _
    have hv := (h.valid.proper f (Finset.mem_filter.mp hf').1).2.1
    have := sub_pos.mpr hv
    rw [sampleLoss,binLoss_eq hv]
    positivity
  have hle := hsum.trans hm
  simp [totalLoss,hlx.ne] at hle
  exact le_of_not_gt fun hd => (merge_of_downward hlx hxr hd).not_ge hle

theorem NearFit.next_occupied (h : NearFit X allowed B 0)
    (he : (l,x) ∈ B) (hf : (x,r) ∈ B) (hp : 0 < sampleMass X l x) :
    0 < sampleMass X x r := by
  have hlx : l < x := (h.valid.proper _ he).2.1
  have hxr : x < r := (h.valid.proper _ hf).2.1
  have hh := (div_pos hp (sub_pos.mpr hlx)).trans_le (h.adjacent_heights he hf)
  rw [sampleHeight,lt_div_iff₀ (sub_pos.mpr hxr),zero_mul] at hh
  exact hh

end OracleCount
