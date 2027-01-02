module
public import GridCounts.StableWidthContact
import Mathlib.Tactic

/-! # Wide bins ending in one dyadic block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only the right endpoints in a given block count here. They see
the visit factor for that block and the energy of the full route.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal
open OracleCount.Penalised

def thickBins (L b : ℝ) (d k : ℕ) (x : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (longBins x j b).filter fun i => cellOf d (x (i+1)/L) = k

variable {x : ℕ → ℝ} {j m d k : ℕ} {b u L R U E : ℝ} {W : ℝ≥0 → ℝ} {w : Batch}

theorem Route.thickBins_le {S : Set ℝ} {v : ℝ → ℝ}
    (hx : Route S 0 L x j) (hL : 0 < L) (hb : width (d+m) ≤ b/L)
    (hu : BlockVisits w d k m U)
    (h : HasEnergyOn v 0 1 E) (hc : ∀ i ≤ j, VisitContact w v (x i/L)) :
    ((thickBins L b d k x j).card:ℝ) ≤ (1+E)*U*√((2:ℝ)^m) := by
  let B := thickBins L b d k x j
  let y := fun i => x (i+1)/L
  let P := B.image y
  have hi (i) (h : i ∈ B) : i < j :=
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have hy (i) (h : i ∈ B) : 0 < y i :=
    div_pos (((hx.site (hi i h).le).2.1).trans_lt (hx.inc i (hi i h))) hL
  have sep (i l) (hi' : i ∈ B) (hl' : l ∈ B) (hil : i < l)
      (he : cellOf (d+m) (y i) = cellOf (d+m) (y l)) : False := by
    have hx' := hx.mono.monotoneOn (hi i hi') (hi l hl').le hil
    have hlt : b < x (l+1) - x (i+1) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hl').1).2.trans_le (sub_le_sub_left hx' _)
    have h₁ := (cellOf_mem (N := d+m) (hy i hi')).1
    have h₂ := (cellOf_mem (N := d+m) (hy l hl')).2
    rw [← he,Dyadic.right,Dyadic.left,Nat.cast_add_one,add_mul,one_mul] at h₂
    have h₃ : width (d+m) < y l - y i := by
      dsimp only [y]
      rw [← sub_div]
      exact hb.trans_lt ((div_lt_div_iff_of_pos_right hL).mpr hlt)
    unfold Dyadic.left at h₁
    linarith
  have hinj : InjOn (cellOf (d+m) ∘ y) B := by
    intro i hi' l hl' he
    exact le_antisymm (le_of_not_gt fun h' => sep l i hl' hi' h' he.symm)
      (le_of_not_gt fun h' => sep i l hi' hl' h' he)
  have hcard : (P.image (cellOf (d+m))).card = B.card := by
    rw [show P = B.image y from rfl,Finset.image_image]
    exact Finset.card_image_of_injOn hinj
  change (B.card:ℝ) ≤ _
  rw [← hcard]
  apply hu P v E h
  · intro z hz
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hz
    have hk : cellOf d (y i) = k := (Finset.mem_filter.mp hi').2
    rw [← hk]
    exact cellOf_mem (hy i hi')
  · intro z hz
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hz
    exact hc _ (hi i hi')

theorem Route.thickBins_contact (hx : Route (latticeSites 0 u) 0 L x j)
    (hL : 0 < L) (hR : L ≤ R) (hu : 0 < u) (hW : W 0 = 0)
    (hc : pathCost (fee (widthScaled L W) id 0) x 0 j ≤ fee (widthScaled L W) id 0 0 L + 1/4)
    (Y : ℝ → ℝ) (he : ∀ t ∈ Icc (0:ℝ) 1, |Y t - bridgeAt W t| ≤ (u/L)/2)
    (hy : ∀ t, √(w.1:ℝ)*Y t = before w t - (w.1:ℝ)*t)
    (hb : width (d+m) ≤ b/L) (h₀ : BlockVisits w d k m U) :
    ((thickBins L b d k x j).card:ℝ) ≤ (1+(2*(R^3/12+1/4)+2))*U*√((2:ℝ)^m) := by
  obtain ⟨v,hv,hk,_,_⟩ := visit_polyline (x := fun i => x i/L) (fun i => Y (x i/L))
    (j := j) (fun i hi => (div_lt_div_iff_of_pos_right hL).mpr (hx.inc i hi))
  apply hx.thickBins_le hL hb h₀ ((hv 0 1).mono le_rfl le_rfl
    (hx.stable_contact_energy hL hR hu hW hc Y he))
  intro i hi
  simp only [VisitContact,hk i hi,hy,sub_self,abs_zero,zero_le_one]

end OracleCount.GridCone
