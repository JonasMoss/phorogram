module
public import GridCounts.StableVisitLayoutWitness
import Mathlib.Tactic

/-! # Packing starts close to a finite set of times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each closed neighborhood of radius b meets at most two half-open
cells of length 2b. The clipping loss is paid once for their union.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem Route.visit_near_pack {S : Set ℝ} {x : ℕ → ℝ} {L b d : ℝ} {j : ℕ}
    (hx : Route S 0 L x j) (hb : 0 < b) (hd : 0 < d) (t : ℝ)
    {I : Finset ℕ} {U : Finset ℝ} (hi : I ⊆ range j)
    (hc : ∀ i ∈ I, ∃ z ∈ U, |x i-z| ≤ b) :
    (I.card:ℝ) ≤ (j:ℝ) - bridgeClip t d x j + (1+2*b*t^2/d)*(2*(U.card:ℝ)) := by
  let a (z : ℝ) := ⌊(z+b)/(2*b)⌋₊
  let C := U.image a ∪ U.image (fun z => a z - 1)
  have hC : (C.card:ℝ) ≤ 2*(U.card:ℝ) := by
    have h : C.card ≤ U.card + U.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rw [two_mul]
    exact_mod_cast h
  have hp : 0 < 2*b := by positivity
  have hcell (i) (h : i ∈ I) : ⌊x i/(2*b)⌋₊ ∈ C := by
    obtain ⟨z,hz,hnear⟩ := hc i h
    obtain ⟨hl,hr⟩ := abs_le.mp hnear
    have h₁ : ⌊x i/(2*b)⌋₊ ≤ a z :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [hr]) hp.le)
    have h₂ : a z ≤ ⌊x i/(2*b)⌋₊ + 1 := by
      rw [← Nat.floor_add_one (div_nonneg (hx.site (mem_range.mp (hi h)).le).2.1 hp.le)]
      refine Nat.floor_mono ?_
      rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [hl]
    rcases h₁.eq_or_lt with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨z,hz,he.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨z,hz,by omega⟩)
  exact (hx.visit_pack_of_cells t hp hd hi hcell).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hC (by positivity)))

end OracleCount.GridCone
