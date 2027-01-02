module
public import GridCounts.StableVisitResetPins
import Mathlib.Tactic

/-! # Disjoint intervals witnessing every local improvement

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the earliest available right endpoint at each step. A cut
there meets all remaining intervals starting before or at that point.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

theorem visit_interval_cuts {ι : Type} (I : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ I, a i ≤ b i) :
    ∃ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, i ≠ j → b i < a j ∨ b j < a i) ∧
      ∀ i ∈ I, ∃ j ∈ J, a i ≤ b j ∧ b j ≤ b i := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,by simp⟩
    obtain ⟨p,hp,hmin⟩ := I.exists_min_image b hne
    let T := I.filter fun i => b p < a i
    have hsub : T ⊆ I := filter_subset _ _
    have hT : T ⊂ I := ⟨hsub,fun h' => (h p hp).not_gt (mem_filter.mp (h' hp)).2⟩
    obtain ⟨J,hJ,hsep,hc⟩ := ih T hT fun i hi => h i (hsub hi)
    refine ⟨insert p J,insert_subset hp (hJ.trans hsub),?_,?_⟩
    · intro i hi j hj hn
      rcases mem_insert.mp hi with hi'|hi' <;> rcases mem_insert.mp hj with hj'|hj'
      · exact (hn (hi'.trans hj'.symm)).elim
      · rw [hi']; exact .inl (mem_filter.mp (hJ hj')).2
      · rw [hj']; exact .inr (mem_filter.mp (hJ hi')).2
      exact hsep i hi' j hj' hn
    intro i hi
    rcases le_or_gt (a i) (b p) with hh|hh
    · exact ⟨p,mem_insert_self _ _,hh,hmin i hi⟩
    obtain ⟨j,hj,hh⟩ := hc i (mem_filter.mpr ⟨hi,hh⟩)
    exact ⟨j,mem_insert_of_mem hj,hh⟩

/-- No zero-price improvement on any section missing all the cuts. -/
def visitReset (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (C : Finset ℝ) : Prop :=
  ∀ a b : ℕ, a < b → b ≤ j → (∀ z ∈ C, z < x a ∨ x b < z) →
    BestPath S (fee W id 0) (fun i => x (a+i)) (b-a)

theorem Route.visit_reset_select (hx : Route S l r x j) (W : ℝ → ℝ) :
    ∃ I : Finset (ℕ × ℕ),
      (∀ i ∈ I, i.1 < i.2 ∧ i.2 ≤ j ∧
        ¬ BestPath S (fee W id 0) (fun t => x (i.1+t)) (i.2-i.1)) ∧
      (∀ i ∈ I, ∀ k ∈ I, i ≠ k → x i.2 < x k.1 ∨ x k.2 < x i.1) ∧
      visitReset S W x j (I.image fun i => x i.2) := by
  let P (i : ℕ × ℕ) := i.1 < i.2 ∧ i.2 ≤ j ∧
    ¬ BestPath S (fee W id 0) (fun t => x (i.1+t)) (i.2-i.1)
  let I := ((range (j+1)) ×ˢ (range (j+1))).filter P
  have h (i) (hi : i ∈ I) : P i := (mem_filter.mp hi).2
  obtain ⟨J,hJ,hs,hc⟩ := visit_interval_cuts I (fun i => x i.1) (fun i => x i.2)
    (fun i hi => (hx.mono ((h i hi).1.le.trans (h i hi).2.1) (h i hi).2.1 (h i hi).1).le)
  refine ⟨J,fun i hi => h i (hJ hi),hs,?_⟩
  intro a b hab hb hn
  by_contra hbad
  have hi : (a,b) ∈ I := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (by simp; omega),mem_range.mpr (by simp; omega)⟩,
      hab,hb,hbad⟩
  obtain ⟨i,hi,hl,hr⟩ := hc (a,b) hi
  exact (hn _ (mem_image_of_mem _ hi)).elim hl.not_gt hr.not_gt

end OracleCount.GridCone
