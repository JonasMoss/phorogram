module
public import GridCounts.StableVisitFlipMoment
import Mathlib.Tactic

/-! # Weighted distance to a family of exchange masks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare distances to the same nearest mask. Changing one coordinate
can affect only the term carrying that coordinate's weight.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type*}

def visitCompl (f : ι → Bool) := fun i => !(f i)

theorem visitCompl_injective : Function.Injective (visitCompl (ι:=ι)) := by
  intro f g h
  funext i
  simpa [visitCompl] using congrArg (fun k => !(k i)) h

theorem visit_cube_distance [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : Finset (ι → Bool)) (ha : A.Nonempty) :
    ∃ D : (ι → Bool) → ℝ,
      (∀ (i : ι) (f g : ι → Bool), (∀ j, j ≠ i → f j = g j) → |D f - D g| ≤ w i) ∧
      (∀ f ∈ A, D f = 0) ∧ ∀ f, ∃ g ∈ A, D f = ∑ i, if f i = g i then 0 else w i := by
  let d := fun f g : ι → Bool => ∑ i, if f i = g i then 0 else w i
  choose m hm hmin using fun f => A.exists_min_image (d f) ha
  have h (i : ι) (f g : ι → Bool) (he : ∀ j, j ≠ i → f j = g j) :
      d f (m f) - d g (m g) ≤ w i := by
    refine (sub_le_sub (hmin f (m g) (hm g)) (le_refl (d g (m g)))).trans ?_
    unfold d
    rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ i)]
    · split_ifs <;> linarith only [hw i]
    · intro j _ hj
      rw [he j hj,sub_self]
  refine ⟨fun f => d f (m f),?_,?_,fun f => ⟨m f,hm f,rfl⟩⟩
  · intro i f g he
    exact abs_sub_le_iff.mpr ⟨h i f g he,h i g f fun j hj => (he j hj).symm⟩
  intro f hf
  refine le_antisymm ((hmin f f hf).trans (by simp [d])) ?_
  exact sum_nonneg fun i _ => ite_nonneg le_rfl (hw i)

end OracleCount.GridCone
