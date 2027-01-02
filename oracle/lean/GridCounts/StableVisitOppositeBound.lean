module
public import GridCounts.StableVisitOppositeTest
import Mathlib.Tactic

/-! # Few bins with many candidates in the opposite strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count sites around the translated chord even if the opposite
record does not use them. The cutoff does not depend on the width
of the original exchange.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u t A B K D M ε ρ : ℝ} {k l r j n : ℕ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {P : Finset ℕ} {a : VisitFlag k l r} {T : Set ℝ}


variable [NeZero k] {p : Path × Path} {K₀ β d q : ℝ}

def visitOppositeFaults (hu : 0 < u) (D b H : ℝ) (n : ℕ) (a : VisitFlag k l r)
    (x : ℕ → ℝ) (j : ℕ) (W : ℝ → ℝ) :=
  (range (j-1)).filter fun i =>
    x (i+2) - x (i+1) ≤ b ∧
    (∀ m ∈ visitGuard u a, visitTime u m ≤ x (i+1) ∨ x (i+2) ≤ visitTime u m) ∧
    n ≤ (visitExteriorPoints hu (x (i+1)) (x (i+2)) H (visitOpposite u D x a i) W).card

def visitOppositeBound (hu : 0 < u) (t A B ρ K₀ K D ε : ℝ) (n k : ℕ) [NeZero k]
    (l r : ℕ) (p : Path × Path) : Prop :=
  ∀ a : VisitFlag k l r,
    a.1 ∈ visitAnchorList u t K ∅ l (lineSteps k 0 u p) →
    a.2.1 ∈ visitAnchorList u t K ∅ r (lineSteps k 0 u p) →
    ((visitAnchorList u t K ∅ l (lineSteps k 0 u p)).card:ℝ) ≤ exp (ρ*t) →
    ((visitAnchorList u t K ∅ r (lineSteps k 0 u p)).card:ℝ) ≤ exp (ρ*t) →
    (Fintype.card (Finset (Fin l)):ℝ) ≤ exp (ρ*t) →
    ∀ ⦃β : ℝ⦄, |β| ≤ 1 → ∀ ⦃x j⦄, Route (latticeSites 0 u) 0 (u*k) x j →
      BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
      markBudget t x j ≤ K₀*t →
      ((visitOppositeFaults hu D (B/t^2) (A/t^4) n a x j (visitOrigin p)).card:ℝ) < ε*t

theorem visit_opposite_bound (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1)
    (h : p ∉ visitExteriorEvent k u t K₀ ε (visitOppositeTest hu t A B ρ K D n k l r)) :
    visitOppositeBound hu t A B ρ K₀ K D ε n k l r p := by
  intro a hx hy hl hr hf β hβ x j hroute ho hb
  let P := visitOppositeFaults hu D (B/t^2) (A/t^4) n a x j (visitOrigin p)
  let T := visitExteriorDomain x P
  have hp : P ⊆ range (j-1) := filter_subset _ _
  have h₀ : 0 ∈ T := by
    rw [← hroute.left]
    exact visitExteriorDomain.knot hroute.mono hroute.left hp (Nat.zero_le _)
  have hg (m) (hm : m ∈ visitGuard u a) : visitTime u m ∈ T :=
    ⟨by unfold visitTime; positivity,fun i hi => (mem_filter.mp hi).2.2.1 m hm⟩
  have hh := visitExteriorFlags_sample hu h₀ hg hx hy hl hr hf
  have he : visitOrigin p ∈ visitExteriorEligible t u K (exp (3*ρ*t)) T a := by
    have hshift : visitExteriorFlags t u K k l r T (visitOrigin p) =
        visitExteriorFlags t u K k l r T (linePath p) :=
      visitExteriorFlags_shift (c:= -linePath p 0) (fun _ _ => sub_eq_add_neg _ _)
    exact ⟨hg,by rw [hshift]; exact hh⟩
  by_contra! hcard
  refine h ⟨j,x,hroute,P,hp,hb,hcard,?_,?_⟩
  · exact ⟨fun i hi => (mem_filter.mp hi).2.1,a,he,fun i hi => (mem_filter.mp hi).2.2.2⟩
  exact fun i hi => markBound_turn ho ht hu hut hβ (fun _ h => (notMem_empty _ h).elim)
    i (mem_range.mpr hi)

theorem stable_visit_opposite (hK : 0 < K₀) (hε : 0 < ε) (hρ : 0 ≤ ρ) (hA : 0 < A)
    (hB : 0 < B) (hd : 0 < d) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, ∀ [NeZero k],
      let t := (1/u)^((1:ℝ)/5)
      ∀ K D : ℝ, ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → (l:ℝ) ≤ d*t → (r:ℝ) ≤ d*t →
          visitOppositeBound hu t A B ρ K₀ K D ε n k l r p := by
  obtain ⟨n,hn,h⟩ := stable_visit_opposite_event hK hε hρ hA hB
  refine ⟨n,hn,?_⟩
  filter_upwards [h,stable_visit_length_union (by norm_num : 0 < (1:ℝ)/2) hd hq]
    with u h hlen hu k hk t K D
  have ht : 0 < t := by unfold t; positivity
  refine hlen (visitOppositeBound hu t A B ρ K₀ K D ε n k) ?_
  intro l r _ _ _ _
  exact ⟨_,h hu k K D l r,fun _ h => visit_opposite_bound hu ht (jump_units hu rfl).1 h⟩

end OracleCount.GridCone
