module
public import GridCounts.StableVisitRecordedRival
public import GridCounts.StableVisitCopyChord
import Mathlib.Tactic

/-! # Affine agreement at unused sites on the reference sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the actual displacement of the rival knots to translate each
interpolant. The error bound also controls every crossing between
the two paths on the reference sample.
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

theorem VisitWitness.extra_copies (hu : 0 < u) (hX : X.completeAt β) (hY : Y.completeAt β)
    (hex : Y.extra hu a s b τ n₀)
    (h : ((visitFlagLayout u D a).scheme u).partners D δ
      (lineSteps k 0 u p) (lineSteps k 0 u w) P R)
    (hp : ((visitFlagLayout u D a).scheme u).fits u D K J H κ (lineSteps k 0 u p))
    (hw : ((visitFlagLayout u D a).scheme u).fits u D K J H κ (lineSteps k 0 u w)) :
    ∃ Z₁ : Finset ℝ, (Z₁.card:ℝ) ≤ τ+2*δ ∧ ∀ Z ⊇ Z₁,
      Y.right.copies u (linePath p) (linePath w) Z b (min s (D^2)) ∧
      ∀ i, ∀ j ∈ Y.right.piece Z i,
        |linePath p (Y.right.x j) -
          rampHeight (linePath p) X.left.x X.left.j (Y.right.x j)| ≤ 4*D^2 := by
  let L := visitFlagLayout u D a
  obtain ⟨Z₂,h₂,hk⟩ := VisitWitness.recorded_rival (Y:=Y) h hp
  obtain ⟨Z₀,M,h₀,hM,ht⟩ := VisitWitness.extra_transfer hu hY hex.1 hex.2.1 h.symm hw b
  refine ⟨Z₂ ∪ (Z₀ ∪ M.image (visitTime u)),?_,?_⟩
  · have h₁ := (Nat.cast_le (α:=ℝ)).mpr (le_trans (card_union_le Z₂ _)
      (Nat.add_le_add_left ((card_union_le Z₀ _).trans
        (Nat.add_le_add_left (card_image_le (f:=visitTime u) (s:=M)) _)) _))
    push_cast at h₁
    linarith only [h₁,h₂,hM,((Nat.cast_le.mpr h₀).trans_lt hex.2.2)]
  intro Z hz
  specialize hk Z (subset_union_left.trans hz)
  specialize ht Z (subset_union_right.trans hz)
  constructor
  case right =>
    intro i j hj
    obtain ⟨m,hm,he,_,hh⟩ := hk i j hj
    rw [he] at hh ⊢
    have hc := hX.centerLeft m hm.1
    rw [abs_le,visitOrigin] at hh
    rw [abs_le] at hc ⊢
    change - (2*D^2) ≤ _ - L.center u L.a L.c (visitHeights (lineSteps k 0 u p)) m ∧
      _ - L.center u L.a L.c (visitHeights (lineSteps k 0 u p)) m ≤ 2*D^2 at hh
    constructor <;> linarith only [hh,hc]
  intro i
  obtain ⟨_,e,f,hf⟩ := L.affine u (visitHeights (lineSteps k 0 u w)) i.1
  have hd (m) (hm : m ∈ L.group u i.1) :
      L.displacement u (visitOrigin w) (visitTime u m) = e + f*visitTime u m :=
    (VisitLayout.displacement_site hm.1 w).trans (hf m hm)
  have he (j) (hj : j ∈ Y.right.piece Z i) :
      linePath p (Y.right.x j) =
        linePath w (Y.right.x j) + (e + linePath p 0 - linePath w 0 + f*Y.right.x j) := by
    obtain ⟨m,hm,he,ha,_⟩ := hk i j hj
    rw [he,hd m hm] at ha
    rw [he]
    unfold visitOrigin at ha
    linarith only [ha]
  refine ⟨e + linePath p 0 - linePath w 0,f,he,?_⟩
  intro j hj hj' hb z hz hl hr hs
  have hy := hY.routeRight
  have hjl : j+1 ≤ Y.right.j :=
    (mem_Icc.mp (mem_filter.mp hj').1).2.trans (Y.markRight.2 i.1).2.1
  have h₁ := (hy.site (Nat.le_of_succ_le hjl)).2.1.trans_lt hl
  have h₂ := hr.trans_le (hy.site hjl).2.2
  obtain ⟨m,rfl⟩ := jump_site_index hu (a:=z) ⟨hz,h₁.le,h₂.le⟩
  cases m using Fin.cases with
  | zero => simp at h₁
  | succ m =>
    change Y.right.x j < visitTime u m at hl
    change visitTime u m < Y.right.x (j+1) at hr
    change |linePath p (visitTime u m) - splitChord (linePath p) (visitTime u m)
      (Y.right.x j) (Y.right.x (j+1))| ≤ min s (D^2) at hs
    obtain ⟨hm,ht⟩ := ht i j hj hj' hb m hl hr
    have hs' := visit_copy_origin (hl.trans hr) (he j hj) (he _ hj') (hd m hm)
    rw [← hs'] at hs
    obtain ⟨hs,hs₀⟩ := le_min_iff.mp hs
    rw [VisitLayout.displacement_site hm.1 w] at hs₀
    have hc := hY.centerRightSharp m hm.1
    rw [hy.rampHeight_chord _ hjl hl.le hr.le] at hc
    have ha := ht (visit_copy_center hs₀ hc) hs
    rw [hd m hm] at ha
    change linePath p (visitTime u m) = linePath w (visitTime u m) +
      (e + linePath p 0 - linePath w 0 + f*visitTime u m)
    unfold visitOrigin at ha
    linarith only [ha]

end OracleCount.GridCone
