module

public import TameBins.TameFinite

/-!
# Definable densities have finitely many pieces

`tame_shape` and `tame_logShape`. Off a finite set `f`, `f'` and `f''` are differentiable, and each
of `f = 0`, `f' = 0`, `f'' ≥ 0` holds everywhere or nowhere on an interval that avoids the set.
-/

open Set FirstOrder Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {f t : ℝ → ℝ} {l : Filter ℝ}

theorem IsEnd.dfun (hL : OMinimal L) (h : IsEnd l t) : DFun L t := by
  rcases h with ⟨-, rfl⟩ | ⟨z, -, rfl⟩ <;> definable

protected theorem DFun.order (hL : OMinimal L) (hf : DFun L f) (ht : DFun L t) :
    DFun L (order f t) := by
  have hd := hf.deriv hL
  unfold TameBins.order
  definable

/-- **Off a finite set a definable function is zero, a positive constant, or curved.** -/
protected theorem DFun.pieces (hL : OMinimal L) (hf : DFun L f) (h0 : ∀ x, 0 ≤ f x) :
    ∃ Z : Finset ℝ, ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
      (∀ x ∈ Ioo a b, f x = 0) ∨ (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, f x = c) ∨ Curved f a b := by
  have h1 := hf.deriv hL
  have h2 := h1.deriv hL
  obtain ⟨Z₁, z1⟩ := Def.finset (P := fun x => f x = 0) hL (by definable)
  obtain ⟨Z₂, z2⟩ := Def.finset (P := fun x => deriv f x = 0) hL (by definable)
  obtain ⟨Z₃, z3⟩ := Def.finset (P := fun x => 0 ≤ deriv (deriv f) x) hL (by definable)
  classical
  refine ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ (hf.finite_not_differentiableAt hL).toFinset ∪
    (h1.finite_not_differentiableAt hL).toFinset ∪ (h2.finite_not_differentiableAt hL).toFinset,
    fun a b hab hZ => ?_⟩
  simp only [Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq] at hZ
  have d0 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x := fun x hx => by
    by_contra h; exact hZ x (by tauto) hx
  have d1 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv f) x := fun x hx => by
    by_contra h; exact hZ x (by tauto) hx
  have d2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv (deriv f)) x := fun x hx => by
    by_contra h; exact hZ x (by tauto) hx
  have e0 : DifferentiableOn ℝ f (Ioo a b) := fun x hx => (d0 x hx).differentiableWithinAt
  have e1 : DifferentiableOn ℝ (deriv f) (Ioo a b) := fun x hx => (d1 x hx).differentiableWithinAt
  have hsm : ContDiffOn ℝ 2 f (Ioo a b) := by
    have h3 : ContDiffOn ℝ 1 (deriv f) (Ioo a b) := by
      have h4 : ContDiffOn ℝ (0 + 1) (deriv f) (Ioo a b) :=
        (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).2 ⟨e1, by simp,
          contDiffOn_zero.2 fun x hx => (d2 x hx).continuousAt.continuousWithinAt⟩
      simpa using h4
    exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).2 ⟨e0, by simp, h3⟩
  rcases z2 a b fun z hz => hZ z (by tauto) with h3 | h3
  · obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
    have h4 : ∀ x ∈ Ioo a b, f x = f m := fun x hx =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo e0 h3 hx hm
    rcases (h0 m).eq_or_lt with h5 | h5
    · exact Or.inl fun x hx => (h4 x hx).trans h5.symm
    · exact Or.inr (Or.inl ⟨f m, h5, h4⟩)
  · refine Or.inr (Or.inr ⟨fun x hx => ?_, hsm, h3, ?_⟩)
    · rcases z1 a b fun z hz => hZ z (by tauto) with h4 | h4
      · refine absurd ?_ (h3 x hx)
        have h5 : f =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h4 y hy
        rw [h5.deriv_eq, deriv_const]
      · exact (h0 x).lt_of_ne' (h4 x hx)
    · rcases z3 a b fun z hz => hZ z (by tauto) with h4 | h4
      · refine Or.inl (convexOn_of_deriv2_nonneg (convex_Ioo a b) e0.continuousOn ?_ ?_ ?_) <;>
          rw [interior_Ioo] <;> assumption
      · refine Or.inr (concaveOn_of_deriv2_nonpos (convex_Ioo a b) e0.continuousOn ?_ ?_ ?_) <;>
          rw [interior_Ioo]
        exacts [e0, e1, fun x hx => (not_le.1 (h4 x hx)).le]

/-- **Definable densities have finitely many pieces, and their order has a limit at every end.** -/
theorem tame_shape : TameShape.{u, v} := fun _ _ hL _ hf hd =>
  ⟨hd, hf.dfun.pieces hL hd.nonneg, fun _ _ h =>
    (hf.dfun.order hL (h.dfun hL)).exists_lim hL h.side⟩

/-- **The same one logarithm further out**, if the exponential function is definable. -/
theorem tame_logShape : TameLogShape.{u, v} := fun L _ hL he f hf _ l t h => by
  have h1 : DFun L Real.log := .log hL he.dfun
  have h2 := h.dfun hL
  have h3 := hf.dfun.order hL h2
  exact DFun.exists_lim (f := fun x => (order f t x - 1) * |Real.log (t x)|) hL (by definable)
    h.side

end TameBins
