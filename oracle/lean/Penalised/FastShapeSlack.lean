module
public import Penalised.FastShapeReplace
import Mathlib.Tactic

/-! A near maximizer pays the tolerance once for any disjoint family
of local improvements. For ordered interfaces, alternate patches may
be replaced together, so two copies of the tolerance suffice. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeSlack
open Set ShapeReplace

/-- Keep the common endpoints local to each pair of patches. -/
def Move (w : ℝ) (B D E : Bins) : Prop :=
  D ⊆ B ∧ ∃ l r, Piece l r D ∧ Feasible w l r E

variable {ι : Type*} {s : Finset ι} {D E : ι → Bins} {B : Bins}
  {w α price δ η : ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- Perform all moves at once. Tracking the untouched original bins
makes disjointness of the removed families sufficient. -/
theorem simultaneous (hB : Valid w B) (hm : ∀ i ∈ s, Move w B (D i) (E i))
    (hd : (s : Set ι).PairwiseDisjoint D) :
    ∃ C : Bins, Valid w C ∧
      (∀ e ∈ B, (∀ i ∈ s, e ∉ D i) → e ∈ C) ∧
      ∀ g : ℝ × ℝ → ℝ, (∑ e ∈ C, g e) - (∑ e ∈ B, g e) =
        ∑ i ∈ s, ((∑ e ∈ E i, g e) - ∑ e ∈ D i, g e) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B,hB,fun _ he _ => he,by simp⟩
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Move w B (D j) (E j) := fun j hj =>
      hm j (Finset.mem_insert_of_mem hj)
    have hds : (s : Set ι).PairwiseDisjoint D := fun j hj k hk hne =>
      hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hne
    obtain ⟨C,hC,hkeep,hsum⟩ := ih hs hds
    have hi' : i ∈ insert i s := Finset.mem_insert_self ..
    obtain ⟨hsub,l,r,hD,hE⟩ := hm i hi'
    have hsub' : D i ⊆ C := by
      intro e he
      refine hkeep _ (hsub he) (fun j hj => ?_)
      have hne : i ≠ j := by rintro rfl; contradiction
      exact Finset.disjoint_left.mp (hd hi' (Finset.mem_insert_of_mem hj) hne) he
    refine ⟨_,replace_valid hC hsub' hD hE,?_,?_⟩
    · intro e he hu
      exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hkeep e he (fun j hj => hu j (Finset.mem_insert_of_mem hj)),
          hu i hi'⟩)
    intro g
    rw [Finset.sum_insert hi,← hsum g,← sum_change hC hsub' hD hE.1 g]
    ring

theorem sum_gain {g : ℝ × ℝ → ℝ}
    (hfit : NearMax w δ (fun C => ∑ e ∈ C, g e) B)
    (hm : ∀ i ∈ s, Move w B (D i) (E i)) (hd : (s : Set ι).PairwiseDisjoint D) :
    (∑ i ∈ s, ((∑ e ∈ E i, g e) - ∑ e ∈ D i, g e)) ≤ δ := by
  obtain ⟨C,hC,_,hsum⟩ := simultaneous hfit.valid hm hd
  rw [← hsum g]
  linarith only [hfit.bound C hC]

theorem criterion_gain (hfit : NearMax w δ (criterion α price X) B)
    (hm : ∀ i ∈ s, Move w B (D i) (E i)) (hd : (s : Set ι).PairwiseDisjoint D) :
    (∑ i ∈ s, (criterion α price X (E i) - criterion α price X (D i))) ≤ δ := by
  obtain ⟨C,hC,_,hsum⟩ := simultaneous hfit.valid hm hd
  have he := hsum (fun e => criterion α price X {e})
  simp only [← criterion_sum] at he
  rw [← he]
  linarith only [hfit.bound C hC]

private theorem card_le_sum {g : ι → ℝ} (h : ∀ i ∈ s, η < g i) :
    (s.card : ℝ)*η ≤ ∑ i ∈ s, g i := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := s) (f := fun _ => η) (g := g) (fun i hi => (h i hi).le)

theorem card_gain (hfit : NearMax w δ (criterion α price X) B)
    (hm : ∀ i ∈ s, Move w B (D i) (E i)) (hd : (s : Set ι).PairwiseDisjoint D)
    (hg : ∀ i ∈ s, η < criterion α price X (E i) - criterion α price X (D i)) :
    (s.card : ℝ)*η ≤ δ :=
  (card_le_sum hg).trans (criterion_gain hfit hm hd)


/-- Group a family into two classes in which no two moves share a bin. -/
theorem two_classes (hfit : NearMax w δ (criterion α price X) B)
    (hm : ∀ i ∈ s, Move w B (D i) (E i)) (p : ι → Prop)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (p i ↔ p j) → Disjoint (D i) (D j)) :
    (∑ i ∈ s, (criterion α price X (E i) - criterion α price X (D i))) ≤ 2*δ := by
  classical
  have h₁ : ((s.filter p : Finset ι) : Set ι).PairwiseDisjoint D := by
    intro i hi j hj hne
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    exact hd i hi j hj hne (iff_of_true hi' hj')
  have h₂ : ((s.filter (fun i => ¬p i) : Finset ι) : Set ι).PairwiseDisjoint D := by
    intro i hi j hj hne
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    exact hd i hi j hj hne (iff_of_false hi' hj')
  rw [← Finset.sum_filter_add_sum_filter_not s p, two_mul]
  exact add_le_add
    (criterion_gain hfit (fun i hi => hm i (Finset.mem_filter.mp hi).1) h₁)
    (criterion_gain hfit (fun i hi => hm i (Finset.mem_filter.mp hi).1) h₂)

/-- A rank may refer to the full skeleton even when the sum ranges
over a sparse set of interfaces with profitable replacements. -/
theorem ordered_gain (hfit : NearMax w δ (criterion α price X) B)
    (hm : ∀ i ∈ s, Move w B (D i) (E i)) {rank : ι → ℕ}
    (hinj : InjOn rank (s : Set ι))
    (hd : ∀ i ∈ s, ∀ j ∈ s, rank i + 2 ≤ rank j → Disjoint (D i) (D j)) :
    (∑ i ∈ s, (criterion α price X (E i) - criterion α price X (D i))) ≤ 2*δ := by
  refine two_classes hfit hm (fun i => rank i % 2 = 0) ?_
  intro i hi j hj hne he
  have hij : rank i ≠ rank j := fun h => hne (hinj hi hj h)
  rcases (show rank i + 2 ≤ rank j ∨ rank j + 2 ≤ rank i by omega) with h|h
  · exact hd i hi j hj h
  · exact (hd j hj i hi h).symm

theorem ordered_card (hfit : NearMax w δ (criterion α price X) B)
    (hm : ∀ i ∈ s, Move w B (D i) (E i)) {rank : ι → ℕ}
    (hinj : InjOn rank (s : Set ι))
    (hd : ∀ i ∈ s, ∀ j ∈ s, rank i + 2 ≤ rank j → Disjoint (D i) (D j))
    (hg : ∀ i ∈ s, η < criterion α price X (E i) - criterion α price X (D i)) :
    (s.card : ℝ)*η ≤ 2*δ :=
  (card_le_sum hg).trans (ordered_gain hfit hm hinj hd)

/-- Consecutive interfaces may use a common long bin. Interfaces two
ranks apart only need to have nonoverlapping physical patches, and
neither replacement nor its gain has to be chosen measurably. -/
theorem count_improvements (hfit : NearMax w δ (criterion α price X) B)
    {rank : ι → ℕ} (hinj : InjOn rank (s : Set ι)) {l r : ι → ℝ}
    (hsub : ∀ i ∈ s, D i ⊆ B)
    (hp : ∀ i ∈ s, Piece (l i) (r i) (D i))
    (hor : ∀ i ∈ s, ∀ j ∈ s, rank i + 2 ≤ rank j → r i ≤ l j)
    (hg : ∀ i ∈ s, ∃ E, Feasible w (l i) (r i) E ∧
      criterion α price X (D i) + η < criterion α price X E) :
    (s.card : ℝ)*η ≤ 2*δ := by
  classical
  choose! E hE hgain using hg
  refine ordered_card (E := E) hfit
    (fun i hi => ⟨hsub i hi,l i,r i,hp i hi,hE i hi⟩) hinj ?_ ?_
  · intro i hi j hj h
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨_,hlt,hr⟩ := (hp i hi).proper e he
    exact hlt.not_ge (hr.trans ((hor i hi j hj h).trans ((hp j hj).proper e hf).1))
  · intro i hi
    linarith only [hgain i hi]

end OracleCount.Penalised.Extreme.Fast.ShapeSlack
