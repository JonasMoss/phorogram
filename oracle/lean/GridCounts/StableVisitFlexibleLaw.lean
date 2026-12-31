module
public import GridCounts.StableVisitLiftLaw
import Mathlib.Tactic

/-! # Partners for events on the original paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use measurable subsets of the increment images, losing only a null set
simultaneously for all labels and marks. Every partner in such a subset
lifts to an actual pair of paths satisfying the same source event.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_flexible_law {c C : ℝ} (hc₀ : 0 < c) (hC : 0 < C) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ {α : Type*} [Fintype α] {k j m : ℕ} {u t D K J H κ ε : ℝ}
    (T : VisitChoice k j m α → VisitScheme k)
    {A : VisitChoice k j m α → (Path × Path) → Finset (Fin k) → Prop}
    (_ : 0 < u) (_ : 0 < κ) (_ : 0 < H)
    (_ : 0 < t) (_ : ((j+m:ℕ):ℝ) ≤ δ*t)
    (_ : ε ≤ ρ) (_ : (Fintype.card α:ℝ) ≤ exp (ρ*t))
    (_ : 4*J*κ*(H+κ) ≤ ρ*t)
    (_ : ∀ a P, MeasurableSet {p | A a p P})
    (_ : ∀ a w P, A a w P → (P.card:ℝ) ≤ C*t)
    (_ : ∀ a, ∀ p P, A a p P →
      let X := visitAnchorList u t (ε/21) ∅ j (lineSteps k 0 u p)
      let Y := visitAnchorList u t (ε/21) ∅ m (lineSteps k 0 u p)
      (∀ i ∈ visitGuard u a, i ∉ (T a).sites) ∧
      a.1 ∈ X ∧ a.2.1 ∈ Y ∧ (X.card:ℝ) ≤ exp (ε*t) ∧ (Y.card:ℝ) ≤ exp (ε*t))
    (_ : ∀ a, ∀ p P, A a p P → (T a).fits u D K J H κ (lineSteps k 0 u p)),
    ∃ E : Set (Path × Path), MeasurableSet E ∧ lineLaw.real E ≤ exp (-(ρ*t)) ∧
      ∀ p ∉ E, ∀ a P, A a p P →
        ∃ w R, A a w R ∧ (T a).partners D (c*t) (lineSteps k 0 u p) (lineSteps k 0 u w) P R := by
  obtain ⟨ρ,hρ,δ,hδ,h⟩ := stable_visit_flexible hc₀ hC
  refine ⟨ρ,hρ,δ,hδ,?_⟩
  intro α _ k j m u t D K J H κ ε T A hu hκ hH ht hj he hn hd hA hc hm hf
  choose F hF hs ha using fun a P => visit_lift_law_ae (k:=k) hu _ (hA a P)
  have hal : ∀ᵐ p ∂lineLaw, ∀ a P, A a p P → lineSteps k 0 u p ∈ F a P :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (ha a)
  obtain ⟨N,hN,hNm,hN₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hal)
  have hl := lineSteps_law k 0 hu
  have hg := h (D:=D) (K:=K) T (A:=fun a z P => z ∈ F a P)
    hu hκ hH ht hj he hn hd hF
  obtain ⟨E,hE,hp,hq⟩ := hg (by
    intro a z P hz
    obtain ⟨p,hp,rfl⟩ := hs a P hz
    exact hc _ _ _ hp) (by
    intro a z P hz
    obtain ⟨p,hp,rfl⟩ := hs a P hz
    exact hm _ _ _ hp) (by
    intro a z P hz
    obtain ⟨p,hp,rfl⟩ := hs a P hz
    exact hf _ _ _ hp)
  refine ⟨(lineSteps k 0 u ⁻¹' E) ∪ N,(hE.preimage hl.measurable).union hNm,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hl.measureReal_preimage hE.nullMeasurableSet,(measureReal_eq_zero_iff).mpr hN₀,add_zero]
    exact hp
  intro p hp a P hP
  have hcovers : ∀ a P, A a p P → lineSteps k 0 u p ∈ F a P :=
    by_contra fun hh => hp (.inr (hN hh))
  obtain ⟨z,R,hz,hpartner⟩ := hq _ (fun h => hp (.inl h)) a P (hcovers a P hP)
  obtain ⟨w,hw,rfl⟩ := hs a R hz
  exact ⟨w,R,hw,hpartner⟩

end OracleCount.GridCone
