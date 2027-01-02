module
public import GridCounts.StableVisitComponentDirection
public import GridCounts.StableVisitFlexible
import Mathlib.Tactic

/-! # Signed count comparisons with label-dependent sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The partner comes before the witnesses. Neither the price, the
width nor the count cap enters the permitted anchor density or
the cost of removing missed times.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_components {c C : ℝ} (hc₀ : 0 < c) (hC : 0 < C) :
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
        ∃ w R, A a w R ∧ (T a).partners D (c*t) z w P R ∧
        ∀ {ι : Type} [Fintype ι] {U : ι → Set (Fin k)} {B M v G σ N : ℝ}
          (X : VisitWitness (T a) U u D B M v G z P)
          (Y : VisitWitness (T a) U u D B M v G w R),
          0 ≤ M → |σ| ≤ 1 → N ≤ σ*(X.left.total - X.right.total) →
          N ≤ σ*(Y.left.total - Y.right.total) →
          X.largeRemainder Y (c*t) σ (N - (G + c*t)) ∨ Y.largeRemainder X (c*t) σ (N - (G + c*t)) := by
  obtain ⟨ρ,hρ,δ,hδ,hr⟩ := stable_visit_flexible hc₀ hC
  refine ⟨ρ,hρ,δ,hδ,?_⟩
  intro α _ k j m u t D K J H κ ε T A hu hκ hH ht hj he hn hd hA hc hm h μ
  obtain ⟨E,hE,hp,hq⟩ := hr T hu hκ hH ht hj he hn hd hA hc hm h
  refine ⟨E,hE,hp,?_⟩
  intro z hz a P ha
  obtain ⟨w,R,hw,hw'⟩ := hq z hz a P ha
  refine ⟨w,R,hw,hw',?_⟩
  intro ι _ U B M v G σ N X Y hM hσ hx hy
  exact X.component_direction Y hw' (h a z P ha) (h a w R hw) hM hσ hx hy

end OracleCount.GridCone
