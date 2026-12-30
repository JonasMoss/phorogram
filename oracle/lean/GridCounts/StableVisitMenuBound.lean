module
public import GridCounts.StableVisitImageSum
public import GridCounts.StableVisitContents
import Mathlib.Tactic

/-! # Summing exchange estimates over a list of choices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A label used at a source must still be on the list at each of its
images. The cost of selecting the label is at most the bound on
the length of the list, for any common factor in the image estimates.
-/

open MeasureTheory Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_menu_bound {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} {A D M : ℝ}
    {μ : Measure (Fin k → ℝ)} [IsFiniteMeasure μ]
    (T : α → VisitScheme k) (U : α → ι → Set (Fin k))
    (L : (Fin k → ℝ) → Finset α)
    (hL : ∀ a v w, (∀ i ∉ (T a).sites, visitHeights v i = visitHeights w i) → L v = L w)
    {E : α → Set (Fin k → ℝ)} (hA : 0 ≤ A) (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a, a ∈ L v ∧ ((L v).card:ℝ) ≤ M)
    (h : ∀ a, μ.real (E a) ≤ A*μ.real (⋃ f : ι → Bool,
      ((T a).restrict (visitMask (U a) f)).swap D '' E a)) :
    μ.real (⋃ a, E a) ≤ A*M*μ.real (⋃ a, ⋃ f : ι → Bool,
      ((T a).restrict (visitMask (U a) f)).swap D '' E a) := by
  let F := fun a => ⋃ f : ι → Bool, ((T a).restrict (visitMask (U a) f)).swap D '' E a
  have hF (a : α) : MeasurableSet (F a) :=
    MeasurableSet.iUnion fun _ => VisitScheme.measurableSet_image _ _ (hE a)
  have he (v : Fin k → ℝ) (a : α) (ha : v ∈ F a) :
      a ∈ L v ∧ ((L v).card:ℝ) ≤ M := by
    obtain ⟨f,w,hw,rfl⟩ := Set.mem_iUnion.mp ha
    rw [hL a _ w]
    · exact hm a w hw
    intro i hi
    simp [VisitScheme.restrict_heights,visitExchange,hi]
  by_cases hne : ∃ a, (E a).Nonempty
  · obtain ⟨a,v,hv⟩ := hne
    have hM := (Nat.cast_nonneg _).trans (hm a v hv).2
    refine visit_menu_sum μ hA h hF ?_
    intro w
    by_cases hw : ∃ a, w ∈ F a
    · obtain ⟨a,ha⟩ := hw
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (he w a ha).2
      exact fun b hb => (he w b (mem_filter.mp hb).2).1
    push Not at hw
    change ((univ.filter fun a => w ∈ F a).card:ℝ) ≤ M
    simpa [hw] using hM
  have h0 (a) : E a = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun ha => hne ⟨a,ha⟩)
  simp [h0]

end OracleCount.GridCone
