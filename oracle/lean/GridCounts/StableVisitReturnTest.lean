module
public import GridCounts.StableVisitReturnSplice
public import GridCounts.StableVisitReturnRim
import Mathlib.Tactic

/-! # Few low rival sites after the exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the reference sample for both the narrow rim and the low
sites of the single spliced rival. This removes the time margin
from the resulting count bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {A : VisitLayout k} {u D K J H κ v T b β a r W d G t M η σ C : ℝ}
    {p w : Path × Path} {P R : Finset (Fin k)}
    {X : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u p) P}
    {Y : VisitWitness (A.scheme u) (A.group u) u D D K v T (lineSteps k 0 u w) R}
    {s B F : ℝ} {Z₀ Z : Finset ℝ}


/-- Both tests concern only the reference sample. -/
def visitReturnTest {k : ℕ} {u : ℝ} (hu : 0 < u) (B s d e : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
    ((rimAll hu s B (linePath p) x j).card:ℝ) ≤ e ∧
    ∀ ⦃z : ℕ → ℝ⦄ ⦃n : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) z n →
      ∀ U : Finset ℝ, (∀ t ∈ U, (∃ i ≤ n, z i = t) ∧
        ∃ a < j, closeReturn (linePath p) B s (x a) t (x (a+1))) → (U.card:ℝ) ≤ e

theorem stable_visit_return_test {R B ε q : ℝ} (hR : 1 ≤ R) (hB : 0 < B)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ s > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          visitReturnTest (k:=k) hu (B/t^4) (s/t^2) (δ*L*u) (ε*L*t) p := by
  obtain ⟨s,hs,h₁⟩ := stable_visit_return_rim hR hB hε (half_pos hq)
  obtain ⟨δ,hδ,h₂⟩ := stable_visit_return_sites hR hB hε (half_pos hq)
  refine ⟨s,hs,δ,hδ,?_⟩
  filter_upwards [h₁,h₂] with u h₁ h₂ hu k hk hl hr L t
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := h₁ hu k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx ho
  exact ⟨he p (fun h => hp (.inl h)) hx ho,fun _ _ hz _ =>
    hf p (fun h => hp (.inr h)) hx ho hz (show 0 < s/t^2 by positivity)⟩

theorem VisitWitness.returns_le {e : ℝ}
    (hX : X.completeAt β) (hY : Y.completeAt β)
    (ha : X.agree Y Z₀) (hz : Z₀ ⊆ Z) (hs : 0 < s) (hu : 0 < u)
    (hb : (Fintype.card ↥A.blocks:ℝ) ≤ b) (hc : (Z.card:ℝ) ≤ b)
    (hP : (P.card:ℝ) ≤ C) (hR : (R.card:ℝ) ≤ C)
    (hF : 0 ≤ F) (he : Y.right.endBound X.left Z F G)
    (hcost : 2*b*(4*B^2/s) + |β| *(2*C) ≤ d)
    (ht : visitReturnTest (k:=k) hu B s d e p) :
    (∑ i, ((visitReturns (linePath p) B 0 X.left Y.right Z i).card:ℝ)) ≤
      e + (e + (G + F*(4*b))) := by
  have ho := X.refBest
  rw [hX.sample] at ho
  obtain ⟨hr,h⟩ := ht hX.routeLeft ho
  obtain ⟨z,n,hn,U,hU,hl⟩ := return_splice hX hY ha hz hs hu hb hc hP hR hF he hcost
  exact (visit_returns_rim hX.routeLeft hY.routeRight (fun i => (X.markLeft.2 i).2.1)
    (fun i => (Y.markRight.2 i).2.1) Y.markRight.1 hu Z (linePath p) B s).trans
      (add_le_add hr (hl.trans (add_le_add (h hn U hU) le_rfl)))

end OracleCount.GridCone
