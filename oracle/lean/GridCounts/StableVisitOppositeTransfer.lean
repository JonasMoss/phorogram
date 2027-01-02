module
public import GridCounts.StableVisitOppositeMarks
import Mathlib.Tactic

/-! # Transferring unused candidates from the partner

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At a left-strip contact the mask either translates the height or
leaves it unchanged. In the latter case the candidate was visible
on the original sample and so must have been marked on a light bin.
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
variable [NeZero k] {b H J κ δ : ℝ} {p w : Path × Path} {m : Fin k} {i : ℕ}


variable {U V' : Finset (Fin k)}

omit [NeZero k] in
theorem VisitScheme.partners.left_cases {S : VisitScheme k} {v v' : Fin k → ℝ}
    (h : S.partners D δ v v' U V') (hp : S.fits u D K J H κ v) :
    ∃ Z : Finset (Fin k), (Z.card:ℝ) < δ ∧ ∀ m ∈ S.sites, m ∉ Z →
      |visitHeights v' m - S.left (visitHeights v) m| ≤ 2*D^2 →
      visitHeights v' m = visitHeights v m +
        (S.left (visitHeights v) m - S.right (visitHeights v) m) ∨
      (visitHeights v' m = visitHeights v m ∧ m ∉ U ∪ V') := by
  obtain ⟨f,rfl,hc⟩ := h
  refine ⟨visitMiss U V' f,hc,?_⟩
  intro m hm hn hl
  by_cases hf : f m = true
  · left
    have he := congrArg Prod.fst (hp.record_swap (visitSingleton_disjoint k) f m m)
    rw [ite_eq_left hf] at he
    have hmem : m ∈ S.sites ∩ visitSingleton m := ⟨hm,rfl⟩
    simp only [record,hmem,ite_true,Prod.fst_swap,
      (S.fixed_centers (visitMask visitSingleton f) D v).1] at he
    exact sub_eq_iff_eq_add'.mp (visitPayload_recover he hl).1 |>.trans (by ring)
  exact .inr ⟨by rw [S.flipAt_height,ite_eq_right hf],
    fun h => hn (mem_filter.mpr ⟨h,Bool.eq_false_iff.mpr hf⟩)⟩

theorem visit_opposite_transfer (hu : 0 < u) {s : ℝ}
    (h : ((visitFlagLayout u D a).scheme u).partners D δ
      (lineSteps k 0 u p) (lineSteps k 0 u w) U V')
    (hp : ((visitFlagLayout u D a).scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hmarks : visitOppositeMarks hu D s n a x j (visitOrigin p) ⊆ U) :
    let L := visitFlagLayout u D a
    ∃ Z : Finset (Fin k), (Z.card:ℝ) < δ ∧ ∀ i ∈ range (j-1),
      x (i+2)-x (i+1) ≤ b →
      (∀ m ∈ visitGuard u a, visitTime u m ≤ x (i+1) ∨ x (i+2) ≤ visitTime u m) →
      i ∉ visitOppositeFaults hu D b s n a x j (visitOrigin p) →
      ∀ m ∈ L.sites u, m ∉ Z →
        let z := visitTime u m
        z ∈ latticeSites 0 u ∩ Icc (x (i+1)+u) (x (i+2)-u) →
        |visitOrigin w z - (L.scheme u).left (visitHeights (lineSteps k 0 u p)) m| ≤ 2*D^2 →
        |visitOrigin w z - visitOpposite u D x a i (visitOrigin p) z| ≤ s →
        visitOrigin w z = visitOrigin p z + L.displacement u (visitOrigin p) z := by
  intro L
  obtain ⟨Z,hz,hs⟩ := h.left_cases hp
  refine ⟨Z,hz,?_⟩
  intro i hi hw hg hf m hm hm' z ht hl hh
  have h₁ : visitHeights (lineSteps k 0 u w) m = visitOrigin w z := visitHeights_steps _ _ _ _
  have h₂ : visitHeights (lineSteps k 0 u p) m = visitOrigin p z := visitHeights_steps _ _ _ _
  have he := hs m hm hm'
  rw [h₁,h₂] at he
  rcases he hl with he|⟨he,hn⟩
  · rw [show L.displacement u (visitOrigin p) z = _ from VisitLayout.displacement_site hm p]
    exact he
  rw [he] at hh
  exact (hn (mem_union_left _ (hmarks (visitOppositeMarks.mem hu hi hw hg hf ht hh)))).elim

end OracleCount.GridCone
