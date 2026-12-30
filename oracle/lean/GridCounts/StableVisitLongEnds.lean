module
public import GridCounts.StableVisitEndBound
public import GridCounts.StableVisitEndChoice
public import GridCounts.StableVisitEndRatio
import Mathlib.Tactic

/-! # Long ends with comparable counts and no meeting

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A large signed difference and comparable counts force both ends to
have many bins. The absolute threshold absorbs the endpoint charges.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {A σ M η G T : ℝ}
    {W : ℝ → ℝ}

/-- The ends have many vertices on each path. Both counts are
comparable, and a fixed fraction of their sum survives subtraction. -/
def visitLongEnd (W : ℝ → ℝ) (X Y : VisitSections ι) (σ M A η : ℝ) (U V : Finset ℕ) : Prop :=
  visitFreeEnd W X.x Y.x X.j Y.j U V ∧
  M+1 < (U.card:ℝ) ∧ M+1 < (V.card:ℝ) ∧
  (U.card:ℝ) ≤ 4*A*V.card ∧ (V.card:ℝ) ≤ 4*A*U.card ∧
  M < σ*visitVertexGap U V ∧ η/2*((U.card:ℝ)+V.card) < σ*visitVertexGap U V

def visitLongEnds (W : ℝ → ℝ) (X Y : VisitSections ι) (Z : Finset ℝ)
    (σ M A η T : ℝ) : Prop :=
  ∃ (I : Finset (ι × VisitRegion Z)) (U V : ι × VisitRegion Z → Finset ℕ),
    (∀ s ∈ I, U s ⊆ X.piece Z s ∧ V s ⊆ Y.piece Z s ∧
      visitLongEnd W X Y σ M A η (U s) (V s)) ∧
    T ≤ ∑ s ∈ I, σ*visitVertexGap (U s) (V s)

private theorem visit_end_upper {U V : Finset ℕ} (hσ : |σ| ≤ 1) :
    σ*visitVertexGap U V ≤ (U.card:ℝ)+V.card := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,visitVertexGap]
  exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α:=ℝ) U.card],by linarith [Nat.cast_nonneg (α:=ℝ) V.card]⟩)

private theorem visit_end_min {x y g : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M)
    (hh : 0 ≤ x) (h : 32*A*(M+1) < 2*g) (hu : g ≤ x+y) (he : y ≤ 4*A*x) : M+1 < x := by
  by_contra! hn
  linarith only [h,hu,he,hn,mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ A),
    mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ M+1),hh]

/-- Subdivision can leave one side empty. Containment still bounds
its cost and the ratio test then removes it. -/
theorem VisitSections.long_of_contains
    (U V : ι × VisitRegion Z → Finset ℕ) (I : Finset (ι × VisitRegion Z))
    (hA : 1 ≤ A) (hM : 0 ≤ M) (hσ : |σ| ≤ 1)
    (hx : X.endBound Y Z A G) (hy : Y.endBound X Z A G)
    (h : ∀ s ∈ I, U s ⊆ X.piece Z s ∧ V s ⊆ Y.piece Z s ∧
      (visitContains X.x Y.x Y.j (U s) (V s) ∧ visitContains Y.x X.x X.j (V s) (U s) ∧
        ((U s).Nonempty → (V s).Nonempty → visitFreeEnd W X.x Y.x X.j Y.j (U s) (V s))) ∧
      32*A*(M+1) < 2*(σ*visitVertexGap (U s) (V s)) ∧
      η/2*(((U s).card:ℝ)+(V s).card) < σ*visitVertexGap (U s) (V s))
    (he : T + 8*G ≤ ∑ s ∈ I, σ*visitVertexGap (U s) (V s)) :
    visitLongEnds W X Y Z σ M A η T := by
  let f (s) := σ*visitVertexGap (U s) (V s)
  let x (s) := ((U s).card:ℝ)
  let y (s) := ((V s).card:ℝ)
  have hl (s) (hs : s ∈ I) : 16*A ≤ f s := by
    unfold f
    linarith only [(h s hs).2.2.2.1,mul_nonneg (zero_le_one.trans hA) hM]
  have hu (s) (_ : s ∈ I) : f s ≤ x s + y s := visit_end_upper hσ
  have hr := visit_end_ratio hA hl hu (fun s _ => Nat.cast_nonneg _) (fun s _ => Nat.cast_nonneg _)
    (fun J hj => hx U V J (fun s hs => (h s (hj hs)).1)
      (fun s hs => (h s (hj hs)).2.2.1.1))
    (fun J hj => hy V U J (fun s hs => (h s (hj hs)).2.1)
      (fun s hs => (h s (hj hs)).2.2.1.2.1))
  rw [add_comm T] at he
  refine ⟨_,U,V,?_,le_of_add_le_add_left (he.trans hr)⟩
  intro s hs
  obtain ⟨hi,hx',hy'⟩ := mem_filter.mp hs
  obtain ⟨hs,ht,hf,hg,hh⟩ := h s hi
  have hu' := visit_end_min hA hM (Nat.cast_nonneg _) hg (hu s hi) hy'
  have hv' := visit_end_min hA hM (Nat.cast_nonneg _) hg ((hu s hi).trans_eq (add_comm _ _)) hx'
  have h₀ : 0 ≤ M+1 := by positivity
  refine ⟨hs,ht,hf.2.2 (card_pos.mp (Nat.cast_pos.mp (h₀.trans_lt hu')))
    (card_pos.mp (Nat.cast_pos.mp (h₀.trans_lt hv'))),hu',hv',hx',hy',?_,hh⟩
  linarith only [hg,mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ M+1),hM]

theorem VisitSections.long_ends
    (U V : ι × VisitRegion Z → Finset ℕ) (I : Finset (ι × VisitRegion Z))
    (hA : 1 ≤ A) (hM : 0 ≤ M) (hσ : |σ| ≤ 1)
    (hx : X.endBound Y Z A G) (hy : Y.endBound X Z A G)
    (h : ∀ s ∈ I, U s ⊆ X.piece Z s ∧ V s ⊆ Y.piece Z s ∧
      visitFreeEnd W X.x Y.x X.j Y.j (U s) (V s) ∧
      32*A*(M+1) < 2*(σ*visitVertexGap (U s) (V s)) ∧
      η/2*(((U s).card:ℝ)+(V s).card) < σ*visitVertexGap (U s) (V s))
    (he : T + 8*G ≤ ∑ s ∈ I, σ*visitVertexGap (U s) (V s)) :
    visitLongEnds W X Y Z σ M A η T := by
  refine long_of_contains U V I hA hM hσ hx hy ?_ he
  intro s hs
  obtain ⟨hu,hv,hf,hg,hw⟩ := h s hs
  exact ⟨hu,hv,⟨hf.1,hf.2.1,fun _ _ => hf⟩,hg,hw⟩

end OracleCount.GridCone
