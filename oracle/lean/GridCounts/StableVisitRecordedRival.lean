module
public import GridCounts.StableVisitExtraTransfer
public import GridCounts.StableVisitExtraWitness
import Mathlib.Tactic

/-! # The actual displacement at every retained rival knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A knot in the right record appears in the left record after the
exchange. This fixes the affine correction even on a singleton.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r n₀ : ℕ} [NeZero k] {a : VisitFlag k l r}
    {u D K v T β s δ J H κ b τ B : ℝ} {p w : Path × Path} {P R : Finset (Fin k)}
    {X : VisitWitness ((visitFlagLayout u D a).scheme u) ((visitFlagLayout u D a).group u)
      u D D K v T (lineSteps k 0 u p) P}
    {Y : VisitWitness ((visitFlagLayout u D a).scheme u) ((visitFlagLayout u D a).group u)
      u D D K v T (lineSteps k 0 u w) R}

/-- A common affine correction on each piece, including potential
competitors on the first sample within a prescribed chord error. -/
def VisitSections.copies {ι : Type} (Y : VisitSections ι) (u : ℝ) (W V : ℝ → ℝ)
    (Z : Finset ℝ) (b s : ℝ) : Prop :=
  ∀ i, ∃ e f : ℝ,
    (∀ j ∈ Y.piece Z i, W (Y.x j) = V (Y.x j) + (e+f*Y.x j)) ∧
    ∀ j ∈ Y.piece Z i, j+1 ∈ Y.piece Z i → Y.x (j+1)-Y.x j ≤ b →
      ∀ z ∈ latticeSites 0 u, Y.x j < z → z < Y.x (j+1) →
        |W z - splitChord W z (Y.x j) (Y.x (j+1))| ≤ s →
          W z = V z + (e+f*z)

theorem VisitWitness.recorded_rival
    (h : ((visitFlagLayout u D a).scheme u).partners D δ
      (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hp : ((visitFlagLayout u D a).scheme u).fits u D K J H κ (lineSteps k 0 u p)) :
    let L := visitFlagLayout u D a
    ∃ Z₁ : Finset ℝ, (Z₁.card:ℝ) < δ ∧ ∀ Z ⊇ Z₁, ∀ i, ∀ j ∈ Y.right.piece Z i,
      ∃ m ∈ L.group u i.1, Y.right.x j = visitTime u m ∧
      visitOrigin p (Y.right.x j) = visitOrigin w (Y.right.x j) +
        L.displacement u (visitOrigin w) (Y.right.x j) ∧
      |visitOrigin p (Y.right.x j) - (L.scheme u).left (visitHeights (lineSteps k 0 u p)) m| ≤
        2*D^2 := by
  intro L
  obtain ⟨hfix,Z₁,hZ₁,hr⟩ := h.data hp
  have hl := ((L.scheme u).fixed _ _ hfix).1
  refine ⟨Z₁.image (visitTime u),(Nat.cast_le.mpr card_image_le).trans_lt hZ₁,?_⟩
  intro Z hz i j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
  obtain ⟨m,hm,hi,he,hw⟩ := (Y.markRight.2 i.1).2.2.2.2 j h₁ h₂
  have hnot : m ∉ Z₁ := fun hn =>
    (mem_filter.mp hj).2.1 (hz (mem_image.mpr ⟨m,hn,he.symm⟩))
  have heq := congrArg Prod.snd (hr m (mem_union_right _ hm) hnot Set.univ)
  have hi' : m ∈ ((visitFlagLayout u D a).scheme u).sites ∩ Set.univ := ⟨hi.1,trivial⟩
  simp only [VisitScheme.record,hi',ite_true,Prod.snd_swap] at heq
  change Y.right.x j = visitTime u m at he
  obtain ⟨hf,hg⟩ := visitPayload_recover heq hw
  refine ⟨m,hi,he,?_⟩
  rw [he,VisitLayout.displacement_site hi.1 w,← hl]
  have hwp : visitOrigin p (visitTime u m) = visitHeights (lineSteps k 0 u p) m :=
    (visitHeights_steps _ _ _ _).symm
  have hww : visitOrigin w (visitTime u m) = visitHeights (lineSteps k 0 u w) m :=
    (visitHeights_steps _ _ _ _).symm
  rw [hwp,hww]
  exact ⟨by linarith only [hf],hg⟩

end OracleCount.GridCone
