module
public import GridCounts.StableVisitPack
import Mathlib.Tactic

/-! # Charging rival starts to a prescribed set of signed optimal knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The closed 3D-neighborhood of each optimal knot meets at most two
half-open cells of length 6D. Pay once for the clipping loss, then
charge each of these cells by the clipped duration it can contain.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u L D d v : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem Route.visit_charge (hx : Route (latticeSites 0 u) 0 L x j)
    (ho : BestPath (latticeSites 0 u) (fee W id v) x j)
    (hy : Route (latticeSites 0 u) 0 L y m) (hD : 0 < D) (hd : 0 < d)
    (t : ℝ) {I U : Finset ℕ} (hi : I ⊆ range m)
    (hc : ∀ i ∈ I, ∀ s ≤ j, |y i-x s| ≤ 3*D → s ∈ U) :
    (I.card:ℝ) ≤ (farVisitAt u L D v W y m).card + ((m:ℝ) - bridgeClip t d y m) +
      (1+6*D*t^2/d)*(2*(U.card:ℝ)) := by
  let F := farVisitAt u L D v W y m
  let a (s : ℕ) := ⌊(x s+3*D)/(6*D)⌋₊
  let C := U.image a ∪ U.image (fun s => a s - 1)
  have hC : (C.card:ℝ) ≤ 2*(U.card:ℝ) := by
    have h : C.card ≤ U.card + U.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rw [two_mul]
    exact_mod_cast h
  have hp : 0 < 6*D := by positivity
  have hcell (i) (h : i ∈ I \ F) : ⌊y i/(6*D)⌋₊ ∈ C := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    have he : ∃ s ≤ j, |y i-x s| ≤ 3*D := by
      by_contra! hfar
      exact hn (mem_filter.mpr ⟨hi h,x,j,hx,ho,hfar⟩)
    obtain ⟨s,hs,hnear⟩ := he
    have hs' := hc i h s hs hnear
    obtain ⟨hl,hr⟩ := abs_le.mp hnear
    have h₁ : ⌊y i/(6*D)⌋₊ ≤ a s :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hp.le)
    have h₂ : a s ≤ ⌊y i/(6*D)⌋₊ + 1 := by
      rw [← Nat.floor_add_one (div_nonneg (hy.site (mem_range.mp (hi h)).le).2.1 hp.le)]
      refine Nat.floor_mono ?_
      rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith
    rcases h₁.eq_or_lt with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨s,hs',he.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨s,hs',by omega⟩)
  have hpack := hy.visit_pack_of_cells t hp hd (sdiff_subset.trans hi) hcell
  have hsize : (I.card:ℝ) ≤ ((I \ F).card:ℝ) + F.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=I) (t:=F))
  change _ ≤ (F.card:ℝ) + _ + _
  linarith only [hpack,hsize,mul_le_mul_of_nonneg_left hC
    (show 0 ≤ 1+6*D*t^2/d by positivity)]

end OracleCount.GridCone
