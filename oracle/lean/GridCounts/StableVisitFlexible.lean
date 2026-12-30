module
public import GridCounts.StableVisitColorAverage
public import GridCounts.StableVisitColored
import Mathlib.Tactic

/-! # Label-dependent exchange sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the permitted anchor density after fixing the rate for the
marks. The untouched sites may now depend on both anchor codes.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_flexible {c C : ℝ} (hc₀ : 0 < c) (hC : 0 < C) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ {α : Type*} [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}
    (T : VisitChoice k j m α → VisitScheme k)
    {A : VisitChoice k j m α → (Fin k → ℝ) → Finset (Fin k) → Prop}
    (_ : 0 < u) (_ : 0 < κ) (_ : 0 < H)
    (_ : 0 < t) (_ : ((j+m:ℕ):ℝ) ≤ δ*t)
    (_ : ε ≤ ρ) (_ : (Fintype.card α:ℝ) ≤ exp (ρ*t))
    (_ : 4*J*κ*(H+κ) ≤ ρ*t)
    (_ : ∀ a P, MeasurableSet {v | A a v P})
    (_ : ∀ a w P, A a w P → (P.card:ℝ) ≤ C*t)
    (_ : ∀ a, ∀ v P, A a v P →
      let X := visitAnchorList u t (ε/21) ∅ j v
      let Y := visitAnchorList u t (ε/21) ∅ m v
      (∀ i ∈ visitGuard u a, i ∉ (T a).sites) ∧
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (_ : ∀ a, ∀ v P, A a v P → (T a).fits u D K J H κ v),
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    ∃ E : Set (Fin k → ℝ), MeasurableSet E ∧ μ.real E ≤ exp (-(ρ*t)) ∧
      ∀ z ∉ E, ∀ a P, A a z P →
        ∃ w R, A a w R ∧ (T a).partners D (c*t) z w P R := by
  obtain ⟨r,hr,hr'⟩ := stable_visit_partners hc₀ hC
  let ρ := r/2
  obtain ⟨δ,hδ,hd'⟩ := visit_color_remove (half_pos hr) hC
  refine ⟨ρ,half_pos hr,δ,hδ,?_⟩
  intro α _ k j m u t D K J H κ ε T A hu hκ hH ht hj he hn hd hA hc hm h μ
  have hr₀ : ρ ≤ r := half_le_self hr.le
  have hrt := mul_le_mul_of_nonneg_right hr₀ ht.le
  have aux (U : Set (Fin k)) :
      ∃ F : Set (Fin k → ℝ), MeasurableSet F ∧ μ.real F ≤ exp (-(2*ρ*t)) ∧
      ∀ a, ((T a).restrict U).unpaired D (c*t) (visitColored u T A U a) ⊆ F := by
    have hx := hr' (K:=K) (D:=D) U (fun a => (T a).restrict U) (fun _ => Set.inter_subset_right)
      (A:=visitColored u T A U) hu hκ hH ht (he.trans hr₀)
      (hn.trans (exp_le_exp.mpr hrt)) (hd.trans hrt)
      (visitColored_measurable T hA u U) (fun a v P ha => hc a v P ha.1)
    have ha := hx (by
      intro a v P ha
      obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hm _ _ _ ha.1
      exact ⟨visitAnchorList_protect hu h₁ (fun i hi => ha.2.1 i (mem_union_left _ hi)),
        visitAnchorList_protect hu h₂ (fun i hi => ha.2.1 i (mem_union_right _ hi)),
        (Nat.cast_le.mpr (card_le_card (visitAnchorList_sub U _ _ _ _ _))).trans h₃,
        (Nat.cast_le.mpr (card_le_card (visitAnchorList_sub U _ _ _ _ _))).trans h₄⟩)
      (fun a v P ha => (h _ _ _ ha.1).restrict U)
    obtain ⟨F,hF,hp,hq⟩ := ha
    rw [show 2*ρ = r by unfold ρ; ring]
    refine ⟨F,hF,hp,?_⟩
    rintro a z ⟨P,hP,hno⟩
    by_contra hf
    obtain ⟨w,R,hw,g,rfl,hg⟩ := hq z hf a P hP
    exact hg.not_ge (hno _ _ hw)
  choose F hf hq hsub using aux
  let E := fun a => (T a).unpaired D (c*t) (A a)
  refine ⟨⋃ a, E a,MeasurableSet.iUnion (fun a =>
    (T a).unpaired_measurable _ _ (hA a)),?_,?_⟩
  · refine hd' μ ht (MeasurableSet.iUnion (fun a =>
      (T a).unpaired_measurable _ _ (hA a))) hf hq ?_
    intro z hz
    obtain ⟨a,P,hp,hno⟩ := Set.mem_iUnion.mp hz
    refine ⟨visitGuard u a,visitActive (T a) P,?_,?_,?_,?_⟩
    · exact (Nat.cast_le.mpr (visitGuard_card hu _)).trans hj
    · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hc a z P hp)
    · exact disjoint_left.mpr fun i hi hi' => (hm _ _ _ hp).1 i hi (mem_filter.mp hi').2
    exact fun U hl hu => hsub U a (visitColored_unpaired ⟨hp,hl,hu⟩ hno)
  intro z hz a P hp
  exact VisitScheme.has_partner (S:=T a) (D:=D) (b:=c*t) (fun he =>
    hz (Set.mem_iUnion.mpr ⟨a,he⟩)) hp

end OracleCount.GridCone
