module
public import GridCounts.StableVisitOppositeTransfer
public import GridCounts.StableVisitRegion
import Mathlib.Tactic

/-! # Cutting out crowded bins of the rival

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Cut at the start of each bin with too many translated contacts.
Every remaining inner edge stays inside one common overlap, and
its open interior is free of protected sites.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r : ℕ} [NeZero k] {a : VisitFlag k l r}
    {u D K v T β : ℝ} {p : Path × Path} {P : Finset (Fin k)}
    {X : VisitWitness ((visitFlagLayout u D a).scheme u) ((visitFlagLayout u D a).group u)
      u D D K v T (lineSteps k 0 u p) P}

theorem VisitWitness.extra_cuts (hu : 0 < u) (hX : X.completeAt β)
    (hc : (visitFlagLayout u D a).clear u) (b H : ℝ) (n : ℕ) :
    ∃ Z₀ : Finset ℝ, Z₀.card ≤
        (visitOppositeFaults hu D b H n a X.right.x X.right.j (visitOrigin p)).card ∧
      ∀ Z ⊇ Z₀, ∀ i, ∀ j, j ∈ X.right.piece Z i → j+1 ∈ X.right.piece Z i →
        0 < j ∧ j-1 ∈ range (X.right.j-1) ∧
        (∀ m ∈ visitGuard u a, visitTime u m ≤ X.right.x j ∨ X.right.x (j+1) ≤ visitTime u m) ∧
        j-1 ∉ visitOppositeFaults hu D b H n a X.right.x X.right.j (visitOrigin p) ∧
        ∀ m : Fin k, X.right.x j < visitTime u m → visitTime u m < X.right.x (j+1) →
          m ∈ (visitFlagLayout u D a).group u i.1 := by
  let A := visitFlagLayout u D a
  let F := visitOppositeFaults hu D b H n a X.right.x X.right.j (visitOrigin p)
  refine ⟨F.image (fun j => X.right.x (j+1)),card_image_le,?_⟩
  intro Z hZ i j hj hj'
  have hinner (d : ℕ) (hd : d ∈ X.right.piece Z i) :
      d ∈ visitInner A u X.right.x X.right.j i.1 := by
    rw [hX.innerRight]
    exact (mem_filter.mp hd).1
  obtain ⟨_,hl,hl₁,hl₂⟩ := mem_filter.mp (hinner j hj)
  obtain ⟨hr',hr,hr₁,hr₂⟩ := mem_filter.mp (hinner (j+1) hj')
  have hpos : 0 < j := by
    by_contra! hz
    have h := hl₁.1
    rw [Nat.eq_zero_of_le_zero hz,hX.routeRight.left] at h
    exact (show 0 < visitTime u (A.a i.1) by unfold visitTime; positivity).not_ge h.le
  have hm {z w : ℝ} (h : z ≤ w) : visitBlock A.b A.N A.r z ≤ visitBlock A.b A.N A.r w :=
    Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.floor_mono (div_le_div_of_nonneg_right h hX.pos.le)) _)
  have hgroup (m : Fin k) (h₁ : X.right.x j < visitTime u m)
      (h₂ : visitTime u m < X.right.x (j+1)) : m ∈ A.group u i.1 :=
    hc.group (le_antisymm ((hm h₂.le).trans_eq hr) (hl.symm.trans_le (hm h₁.le)))
      ⟨⟨hl₁.1.trans h₁,h₂.trans hr₁.2⟩,⟨hl₂.1.trans h₁,h₂.trans hr₂.2⟩⟩
  refine ⟨hpos,mem_range.mpr ?_,?_,?_,hgroup⟩
  · have := mem_range.mp hr'
    omega
  · intro m h
    have he : A.guard = visitGuard u a := by
      unfold A visitFlagLayout
      split <;> rfl
    rw [← he] at h
    by_cases h₁ : visitTime u m ≤ X.right.x j
    · exact .inl h₁
    exact .inr (le_of_not_gt fun h₂ => (hgroup m (lt_of_not_ge h₁) h₂).1.2.1 h)
  intro hf
  exact (mem_filter.mp hj).2.1 (hZ (mem_image.mpr ⟨j-1,hf,by rw [Nat.sub_add_cancel hpos]⟩))

end OracleCount.GridCone
