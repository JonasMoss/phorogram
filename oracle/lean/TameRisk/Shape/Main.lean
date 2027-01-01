module

public import TameRisk.Interface
public import TameBins.TameFinite

/-! # Definable functions have pieces: `tamePieces`

Off a finite set a definable function has a derivative, and the derivative does not change sign. So the function is
monotone between the points of this set. This is used for f, f² and the derivative of f². -/

open MeasureTheory Set Filter FirstOrder TameBins
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk
open SquareRisk

namespace Shape
universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {f : ℝ → ℝ}

/-- A definable function is continuous off a finite set, so it is measurable. -/
theorem measurable_dfun (hL : OMinimal L) (hf : DFun L f) : Measurable f := by
  refine measurable_of_measurable_on_compl_finite _ (hf.finite_not_differentiableAt hL) ?_
  refine (continuousOn_iff_continuous_domRestrict.1 fun x hx => ?_).measurable
  exact (not_not.1 hx).continuousAt.continuousWithinAt

/-- **A definable function has finitely many monotone pieces**, and it has a derivative inside of them. -/
theorem mono_pieces (hL : OMinimal L) (hf : DFun L f) : ∃ Z : Finset ℝ, ∀ a b,
    Disjoint (Ioo a b) (Z : Set ℝ) → DifferentiableOn ℝ f (Ioo a b) ∧ Mono f (Ioo a b) := by
  have hN := hf.finite_not_differentiableAt hL
  have h1 := hf.deriv hL
  have h2 : Def L fun x => 0 ≤ deriv f x := by definable
  obtain ⟨Z, hZ⟩ := h2.finset hL
  refine ⟨Z ∪ hN.toFinset, fun a b h => ?_⟩
  rw [Set.disjoint_right] at h
  have hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x := fun x hx => by
    by_contra h'
    exact h (by simp [h']) hx
  have hc : ContinuousOn f (Ioo a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hi : ∀ x ∈ interior (Ioo a b), DifferentiableWithinAt ℝ f (interior (Ioo a b)) x := fun x hx =>
    (hd x (interior_subset hx)).differentiableWithinAt
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, ?_⟩
  rcases hZ a b fun z hz => h (by simp [hz]) with h3 | h3
  · exact Or.inl (monotoneOn_of_deriv_nonneg (convex_Ioo a b) hc hi fun x hx => h3 x (interior_subset hx))
  · exact Or.inr (antitoneOn_of_deriv_nonpos (convex_Ioo a b) hc hi fun x hx =>
      (not_le.1 (h3 x (interior_subset hx))).le)

end Shape

/-- **Part 1.** A definable function is measurable. It has finitely many pieces, on which f, f² and the derivative
of f² are monotone. -/
theorem tamePieces.{u, v} : TamePieces.{u, v} := by
  intro L _ hL f hf
  have h0 := hf.dfun
  have h1 : DFun L (sq f) := h0.sq hL
  obtain ⟨E, hE⟩ := Shape.mono_pieces hL h0
  obtain ⟨F, hF⟩ := Shape.mono_pieces hL h1
  obtain ⟨G, hG⟩ := Shape.mono_pieces hL (h1.deriv hL)
  refine ⟨Shape.measurable_dfun hL h0, ⟨E ∪ F ∪ G, fun a b _ _ _ h => ?_⟩, ⟨E, fun a b _ _ _ h => (hE a b h).2⟩⟩
  simp only [Finset.coe_union, disjoint_union_right] at h
  exact ⟨(hE a b h.1.1).1, (hF a b h.1.2).2, (hG a b h.2).2⟩

end OracleCount.TameRisk
