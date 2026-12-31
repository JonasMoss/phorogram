module
public import GridCounts.StableVisitExtraCuts
public import GridCounts.StableVisitOppositeTransfer
import Mathlib.Tactic

/-! # Transferring every eligible candidate on a surviving edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After cutting at the missed marks, no interior time of a surviving edge
can be missed. Cutting also at the starts of crowded bins allows the
same transfer formula on every remaining short edge.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r n : ℕ} [NeZero k] {a : VisitFlag k l r}
    {u D K v T β s δ J H κ : ℝ} {p w : Path × Path} {P R : Finset (Fin k)}
    {X : VisitWitness ((visitFlagLayout u D a).scheme u) ((visitFlagLayout u D a).group u)
      u D D K v T (lineSteps k 0 u p) P}

theorem VisitWitness.extra_transfer (hu : 0 < u) (hX : X.completeAt β)
    (hc : (visitFlagLayout u D a).clear u)
    (hmarks : visitOppositeMarks hu D s n a X.right.x X.right.j (visitOrigin p) ⊆ P)
    (h : ((visitFlagLayout u D a).scheme u).partners D δ
      (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hp : ((visitFlagLayout u D a).scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (b : ℝ) :
    let L := visitFlagLayout u D a
    ∃ Z₀ : Finset ℝ, ∃ M : Finset (Fin k),
      Z₀.card ≤ (visitOppositeFaults hu D b s n a X.right.x X.right.j (visitOrigin p)).card ∧
      (M.card:ℝ) < δ ∧ ∀ Z ⊇ Z₀ ∪ M.image (visitTime u), ∀ i j,
        j ∈ X.right.piece Z i → j+1 ∈ X.right.piece Z i →
        X.right.x (j+1) - X.right.x j ≤ b → ∀ m : Fin k,
        X.right.x j < visitTime u m → visitTime u m < X.right.x (j+1) →
        m ∈ L.group u i.1 ∧
        (let z := visitTime u m
         |visitOrigin w z - (L.scheme u).left (visitHeights (lineSteps k 0 u p)) m| ≤ 2*D^2 →
         |visitOrigin w z - (splitChord (visitOrigin p) z (X.right.x j) (X.right.x (j+1)) +
           L.displacement u (visitOrigin p) z)| ≤ s →
         visitOrigin w z = visitOrigin p z + L.displacement u (visitOrigin p) z) := by
  intro L
  obtain ⟨Z₀,hZ₀,he⟩ := VisitWitness.extra_cuts hu hX hc b s n
  obtain ⟨M,hM,ht⟩ := visit_opposite_transfer (b:=b) hu h hp hmarks
  refine ⟨Z₀,M,hZ₀,hM,?_⟩
  intro Z hZ i j hj hj' hb m hl hr
  obtain ⟨hj₀,hj₁,hg,hf,hsite⟩ := he Z (subset_union_left.trans hZ) i j hj hj'
  have hm := hsite m hl hr
  refine ⟨hm,?_⟩
  have hmiss : m ∉ M := by
    have h₁ := (mem_filter.mp hj).2.2
    have h₂ := (mem_filter.mp hj').2
    have h₃ := (visitRegion.between hl.le hr.le h₂.1 (h₁.trans h₂.2.symm)).1
    exact fun h => h₃ (hZ (mem_union_right _ (mem_image_of_mem _ h)))
  have hz : visitTime u m ∈ latticeSites 0 u :=
    ⟨(m.val+1:ℕ),by simp [visitTime]⟩
  have hroute := hX.routeRight
  have hj'le : j+1 ≤ X.right.j := by
    have := mem_range.mp hj₁
    omega
  have h₁ := lattice_sep 0 hu _ (hroute.mem j (by omega)) _ hz hl
  have h₂ := lattice_sep 0 hu _ hz _ (hroute.mem _ hj'le) hr
  have h₃ := ht _ hj₁
  unfold visitOpposite at h₃
  rw [Nat.sub_add_cancel hj₀,show j-1+2 = j+1 by omega] at h₃
  exact h₃ hb hg hf m hm.1 hmiss ⟨hz,by linarith,by linarith⟩

end OracleCount.GridCone
