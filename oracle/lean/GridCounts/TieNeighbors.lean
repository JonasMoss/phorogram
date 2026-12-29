module
public import GridCounts.ConeLattice
import Mathlib.Tactic

/-! # Counting nearby lattice sites

For oracle/notes/ratio-one-general.md, §5, Step 3a(c,d).
The physical grid spacing is 1/G and one unit of natural length is 1/T.
The extra site in each estimate allows for arbitrary endpoint rounding.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a G T l r w R : ℝ}

theorem tie_card_interval {S : Finset ℝ} (hG : 0 < G) (hlr : l ≤ r)
    (hS : ∀ x ∈ S, x ∈ latticeSites a (1/G) ∩ Icc l r) :
    (S.card : ℝ) ≤ G*(r-l)+1 := by
  let L := (l-a)*G
  let U := (r-a)*G
  let I := Finset.Icc ⌈L⌉ ⌊U⌋
  have hsub : S ⊆ I.image (fun t : ℤ => a + 1/G*t) := by
    intro x hx
    obtain ⟨⟨t,rfl⟩,hl,hr⟩ := hS x hx
    refine Finset.mem_image.mpr ⟨t,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · apply Int.ceil_le.mpr
      unfold L
      rw [← le_div_iff₀ hG, div_eq_inv_mul]
      rw [one_div] at hl
      linarith only [hl]
    · apply Int.le_floor.mpr
      unfold U
      rw [← div_le_iff₀ hG, div_eq_inv_mul]
      rw [one_div] at hr
      linarith only [hr]
  have hlu : L ≤ U := mul_le_mul_of_nonneg_right (sub_le_sub_right hlr a) hG.le
  have hc : ⌈L⌉ ≤ ⌊U⌋ + 1 := (Int.ceil_mono hlu).trans (Int.ceil_le_floor_add_one U)
  refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans ?_
  have he : (I.card:ℝ) = (⌊U⌋:ℝ)+1-⌈L⌉ := by exact_mod_cast Int.card_Icc_of_le _ _ hc
  rw [he]
  have hspan : U-L = G*(r-l) := by unfold U L; ring
  linarith only [Int.floor_le U,Int.le_ceil L,hspan]

theorem tie_card_left (hs : (latticeSites a (1/G) ∩ Icc l r).Finite)
    (hG : 0 < G) (hT : 0 < T) (hw : 0 < w) (p : ℝ) :
    ((hs.toFinset.filter fun v => v < p ∧ p-v ≤ w/T).card : ℝ) ≤ (G/T)*w+1 := by
  refine (tie_card_interval (a := a) hG (l := p-w/T) (r := p)
    (sub_le_self _ (by positivity)) ?_).trans_eq ?_
  · intro v hv
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp hv
    exact ⟨(hs.mem_toFinset.mp h).1,by linarith only [h₂],h₁.le⟩
  · ring

theorem tie_card_right (hs : (latticeSites a (1/G) ∩ Icc l r).Finite)
    (hG : 0 < G) (hT : 0 < T) (hw : 0 < w) (p : ℝ) :
    ((hs.toFinset.filter fun v => p < v ∧ v-p ≤ w/T).card : ℝ) ≤ (G/T)*w+1 := by
  refine (tie_card_interval (a := a) hG (l := p) (r := p+w/T)
    (le_add_of_nonneg_right (by positivity)) ?_).trans_eq ?_
  · intro v hv
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp hv
    exact ⟨(hs.mem_toFinset.mp h).1,h₁.le,by linarith only [h₂]⟩
  · ring

theorem tie_card_window (hs : (latticeSites a (1/G) ∩ Icc l r).Finite)
    (hG : 0 < G) (hT : 0 < T) (hlr : l ≤ r) (hR : T*(r-l) ≤ 2*R) :
    (hs.toFinset.card : ℝ) ≤ 2*R*(G/T)+1 := by
  refine (tie_card_interval (a := a) hG hlr (fun _ hx => hs.mem_toFinset.mp hx)).trans ?_
  have h := mul_le_mul_of_nonneg_right hR (show 0 ≤ G/T by positivity)
  rw [show T*(r-l)*(G/T) = G*(r-l) by field_simp] at h
  exact add_le_add_left h 1

end OracleCount.GridCone
