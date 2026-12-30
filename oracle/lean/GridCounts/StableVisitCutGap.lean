module
public import GridCounts.StableVisitCut
public import GridCounts.StableOpenCross
import Mathlib.Tactic

/-! # Crossings that fail the cut test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A meeting that fails the cut test must interleave with short overlap.
The bound depends only on the two edge widths and the price ratio.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitMeet (V : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  a = c ∨ b = d ∨ openCross V a b c d

variable {V : ℝ → ℝ} {a b c d p v D s : ℝ}

theorem visitMeet.overlap (h : visitMeet V a b c d) (ha : a < b) (hc : c < d) :
    a < d ∧ c < b := by
  rcases h with h|h|⟨h₁,h₂,h₃,_⟩|⟨h₁,h₂,h₃,_⟩|
    ⟨h₁,h₂,h₃,_⟩|⟨h₁,h₂,h₃,_⟩ <;> constructor <;> linarith

private theorem interleave_of_overlap (hv : 0 < v) (hx : c-a ≤ D) (hy : d-b ≤ D)
    (hp : 16*D*max p 0 ≤ s*v) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ht : 0 ≤ (V b - splitChord V b a c)*(V c - splitChord V c b d))
    (hs : s ≤ c-b) : visitInterleave V p v a b c d := by
  refine ⟨hab,hbc,hcd,?_,ht⟩
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hbc),mul_comm v]
  refine le_trans ?_ (hp.trans (mul_le_mul_of_nonneg_right hs hv.le))
  exact mul_le_mul_of_nonneg_right (by linarith only [hx,hy,hbc]) (le_max_right _ _)

private theorem nested_of_order (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ht : (V b - splitChord V b a d)*(V c - splitChord V c a d) ≤ 0) :
    ∃ r > 0, nestedCross V r a b c d := by
  refine ⟨min (b-a) (min (c-b) (d-c)),?_,min_le_left _ _,?_,?_,ht⟩
  · exact lt_min (sub_pos.mpr hab) (lt_min (sub_pos.mpr hbc) (sub_pos.mpr hcd))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem visitMeet.gap (h : visitMeet V a b c d) (hv : 0 < v) (hx : b-a ≤ D)
    (hy : d-c ≤ D) (hp : 16*D*max p 0 ≤ s*v) (hn : ¬ visitCut V p v a b c d) :
    (a < c ∧ c < b ∧ b < d ∧ b-c ≤ s ∧
      0 ≤ (V c - splitChord V c a b)*(V b - splitChord V b c d)) ∨
    (c < a ∧ a < d ∧ d < b ∧ d-a ≤ s ∧
      0 ≤ (V a - splitChord V a c d)*(V d - splitChord V d a b)) := by
  unfold visitCut at hn
  push Not at hn
  rcases h with h|h|⟨h₁,h₂,h₃,ht⟩|⟨h₁,h₂,h₃,ht⟩|⟨h₁,h₂,h₃,ht⟩|⟨h₁,h₂,h₃,ht⟩
  · exact (hn.1 h).elim
  · exact (hn.2.1 h).elim
  · refine Or.inl ⟨h₁,h₂,h₃,?_,ht⟩
    exact le_of_not_ge fun hs => hn.2.2.1 (interleave_of_overlap hv hx hy hp h₁ h₂ h₃ ht hs)
  · refine Or.inr ⟨h₁,h₂,h₃,?_,ht⟩
    exact le_of_not_ge fun hs => hn.2.2.2.1 (interleave_of_overlap hv hy hx hp h₁ h₂ h₃ ht hs)
  · obtain ⟨r,hr,he⟩ := nested_of_order h₁ h₂ h₃ ht
    exact (hn.2.2.2.2.1 r hr he).elim
  obtain ⟨r,hr,he⟩ := nested_of_order h₁ h₂ h₃ ht
  exact (hn.2.2.2.2.2 r hr he).elim

end OracleCount.GridCone
