module
public import GridCounts.StableVisitBias
import Mathlib.Tactic

/-! # Choosing the strip comparison from an exterior list

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The paths may select a different member of the list on each sample.
All comparisons leave the data used to form the list unchanged. Only
the length of that list at the source is charged.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι α : Type*} [Fintype ι] [Fintype α] {k : ℕ} {D u K J H κ M : ℝ}

theorem visit_exchange_menu (T : α → VisitScheme k) (U : α → ι → Set (Fin k))
    (hd : ∀ a, Pairwise (fun l r => Disjoint (U a l) (U a r)))
    (g : α → ι → (Fin k → ℝ) → (Fin k → Option ℝ) → ℝ)
    (L : (Fin k → ℝ) → Finset α)
    (hL : ∀ a v w, (∀ i ∉ (T a).sites, visitHeights v i = visitHeights w i) → L v = L w)
    {E : α → Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hE : ∀ a, MeasurableSet (E a))
    (hm : ∀ a, ∀ v ∈ E a, a ∈ L v ∧ ((L v).card:ℝ) ≤ M)
    (h : ∀ a, ∀ v ∈ E a, (T a).fits u D K J H κ v)
    (hp : ∀ a, ∀ v ∈ E a, ∀ l, 0 < (T a).scoreGap D (U a l) (g a l) v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    let F := fun a => ⋃ f : ι → Bool, ((T a).restrict (visitMask (U a) f)).swap D '' E a
    2^(Fintype.card ι)*μ.real (⋃ a, E a) ≤ exp (4*J*κ*(H+κ)) * M * μ.real (⋃ a, F a) := by
  intro μ F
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
    have hc (w : Fin k → ℝ) : ((univ.filter fun a => w ∈ F a).card:ℝ) ≤ M := by
      by_cases hw : ∃ a, w ∈ F a
      · obtain ⟨a,ha⟩ := hw
        refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (he w a ha).2
        exact fun b hb => (he w b (mem_filter.mp hb).2).1
      push Not at hw
      simpa [hw] using hM
    have hs := sum_le_sum (s:=univ) fun a _ =>
      visit_exchange_bias (T a) (hd a) (g a) hu hκ hH (hE a) (h a) (hp a)
    rw [← mul_sum,← mul_sum] at hs
    rw [mul_assoc (exp _)]
    exact (mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le E) (by positivity)).trans
      (hs.trans (mul_le_mul_of_nonneg_left (visit_sum_multiplicity μ hF hc) (exp_pos _).le))
  have h0 (a) : E a = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun ha => hne ⟨a,ha⟩)
  simp [F,h0]

end OracleCount.GridCone
