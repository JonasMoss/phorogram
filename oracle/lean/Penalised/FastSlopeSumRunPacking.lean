module
public import Penalised.FastSlopeSumRunEvent
import Mathlib.Tactic

/-! Packing short starts on a closed interval, including bins at a tile
edge. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunPacking
open Set MeasureTheory ShapeReplace SlopeSumRunScale SlopeSumBounds SlopeSumSelector
open scoped Classical

variable {n : ℕ} {f : ℝ → ℝ} {Y : Fin n → ℝ} {B D : Bins} {e d : ℝ × ℝ}
  {x y a b h L p δ R T : ℝ}

/-- The whole successor of the first short bin fits before the second one. -/
theorem between (hB : Piece x y B) (hs : Separated f Y B h L p δ R T)
    (ht : h/L^6 < δ*h) (he : e ∈ shorts B (h/L^6)) (hd : d ∈ shorts B (h/L^6))
    (hed : e.2 ≤ d.1) : δ*h ≤ d.1-e.2 := by
  obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
  obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
  obtain ⟨_,hlt,hy⟩ := hB.proper _ hd
  obtain ⟨u,hu⟩ := SlopeSumRuns.after hB (show (e.1,e.2) ∈ B from he)
    (hed.trans_lt (hlt.trans_le hy))
  have hwide : δ*h ≤ u-e.2 :=
    le_of_not_gt (hs.2.1 _ _ _ he hu (he'.trans_lt ht))
  have hle : u ≤ d.1 := by
    rcases hB.sep _ hu _ hd with h|h|h
    · have hn : (u-e.2) = d.2-d.1 := congrArg (fun z : ℝ × ℝ => z.2-z.1) h
      exact ((hd'.trans_lt ht).not_ge (hn ▸ hwide)).elim
    · exact h
    exact ((hed.trans_lt hlt).not_ge h).elim
  exact hwide.trans (sub_le_sub hle le_rfl)

theorem spacing (hB : Piece x y B) (hs : Separated f Y B h L p δ R T)
    (ht : h/L^6 < δ*h) (he : e ∈ shorts B (h/L^6)) (hd : d ∈ shorts B (h/L^6))
    (hne : e ≠ d) : δ*h ≤ |e.1-d.1| := by
  have he' := (Finset.mem_filter.mp he).1
  have hd' := (Finset.mem_filter.mp hd).1
  rcases (hB.sep _ he' _ hd').resolve_left hne with h|h
  · rw [abs_sub_comm]
    exact (between hB hs ht he hd h).trans
      ((sub_le_sub le_rfl (hB.proper _ he').2.1.le).trans (le_abs_self _))
  exact (between hB hs ht hd he h).trans
    ((sub_le_sub le_rfl (hB.proper _ hd').2.1.le).trans (le_abs_self _))

/-- Pack half-open intervals of length δh to the right of the starts.
The extra δh at the upper endpoint pays for the final start. -/
theorem subset (hB : Piece x y B) (hs : Separated f Y B h L p δ R T)
    (hh : 0 < h) (hδ : 0 < δ) (ht : h/L^6 < δ*h) (hab : a ≤ b)
    (hD : D ⊆ shorts B (h/L^6)) (hi : ∀ e ∈ D, e.1 ∈ Icc a b) :
    (D.card:ℝ) ≤ 1+(b-a)/(δ*h) := by
  have hp := mul_pos hδ hh
  let I := fun e : ℝ × ℝ => Ioc e.1 (e.1+δ*h)
  have hd : (D : Set (ℝ × ℝ)).PairwiseDisjoint I := by
    intro e he d hd hne
    apply Set.disjoint_left.mpr
    intro t ht₁ ht₂
    exact (spacing hB hs ht (hD he) (hD hd) hne).not_gt (abs_lt.mpr
      ⟨by linarith only [ht₂.1,ht₁.2],by linarith only [ht₁.1,ht₂.2]⟩)
  have hu : volume.real (⋃ e ∈ D, I e) ≤ volume.real (Ioc a (b+δ*h)) :=
    measureReal_mono (iUnion₂_subset fun e he => Ioc_subset_Ioc (hi e he).1
      (add_le_add (hi e he).2 le_rfl))
  have hlen (e : ℝ × ℝ) : volume.real (I e) = δ*h := by
    rw [show I e = Ioc e.1 (e.1+δ*h) from rfl,
      Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hp.le),add_sub_cancel_left]
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc),
    Real.volume_real_Ioc_of_le (hab.trans (le_add_of_nonneg_right hp.le))] at hu
  simp only [hlen,Finset.sum_const,nsmul_eq_mul] at hu
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [hu]

theorem closed (hB : Piece x y B) (hs : Separated f Y B h L p δ R T)
    (hh : 0 < h) (hδ : 0 < δ) (ht : h/L^6 < δ*h) (hab : a ≤ b) :
    (((shorts B (h/L^6)).filter fun e => e.1 ∈ Icc a b).card:ℝ) ≤ 1+(b-a)/(δ*h) :=
  subset hB hs hh hδ ht hab (Finset.filter_subset _ _) (fun _ he => (Finset.mem_filter.mp he).2)

theorem tile (hB : Piece x (x+tileWidth h L) B) (hs : Separated f Y B h L p δ R T)
    (hh : 0 < h) (hδ : 0 < δ) (ht : h/L^6 < δ*h) :
    number h L B ≤ 1+L^4/δ := by
  have hab : x ≤ x+tileWidth h L := le_add_of_nonneg_right (by unfold tileWidth; positivity)
  refine (subset hB hs hh hδ ht hab (Finset.Subset.refl _) ?_).trans_eq ?_
  · intro e he
    obtain ⟨hx,he',hy⟩ := hB.proper e (Finset.mem_filter.mp he).1
    exact ⟨hx,he'.le.trans hy⟩
  rw [add_sub_cancel_left,tileWidth]
  field_simp

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunPacking
