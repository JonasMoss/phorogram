module
public import GridCounts.StableSideSum
import Mathlib.Tactic

/-! # Summing bridge densities near the two endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Assign each site to the nearer endpoint. Its distance to that endpoint
controls both terms of the inverse standard deviation bound. Each half
then contributes a square root of the endpoint neighborhood size.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem rim_inv {u D b c : ℝ} (hu : 0 < u) (I : Finset ℝ)
    (hsep : ∀ z ∈ I, ∀ v ∈ I, z < v → u ≤ v-z)
    (hd : ∀ z ∈ I, u ≤ min (z-b) (c-z) ∧ min (z-b) (c-z) ≤ D) :
    ∑ z ∈ I, u / √(min (z-b) (c-z)) ≤ 4*√D := by
  rw [← sum_filter_add_sum_filter_not I (fun z => z-b ≤ c-z)]
  rw [show 4*√D = 2*√D + 2*√D by ring]
  apply add_le_add
  · refine side_inv hu _ _ (fun z hz => hd z (mem_filter.mp hz).1) ?_
    intro z hz v hv hne hle
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    rw [min_eq_left hz',min_eq_left hv'] at hle ⊢
    have hlt : z < v := lt_of_le_of_ne (by linarith only [hle]) hne
    linarith only [hsep z hz v hv hlt]
  · refine side_inv hu _ _ (fun z hz => hd z (mem_filter.mp hz).1) ?_
    intro z hz v hv hne hle
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    rw [min_eq_right (le_of_not_ge hz'),min_eq_right (le_of_not_ge hv')] at hle ⊢
    have hlt : v < z := lt_of_le_of_ne (by linarith only [hle]) hne.symm
    linarith only [hsep v hv z hz hlt]

theorem rim_sum {t u s A b c : ℝ} (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hs : 0 < s) (hA : 0 < A) (hbc : b < c) (I : Finset ℝ)
    (hsep : ∀ z ∈ I, ∀ v ∈ I, z < v → u ≤ v-z)
    (hd : ∀ z ∈ I, u ≤ min (z-b) (c-z) ∧ min (z-b) (c-z) ≤ s/t^2) :
    (∑ z ∈ I, 2*(A/t^4)/√((z-b)*(c-z)/(c-b))) ≤ 16*A*√s := by
  have hi (z) (hz : z ∈ I) :
      u/√((z-b)*(c-z)/(c-b)) ≤ 2*(u/√(min (z-b) (c-z))) := by
    have hm := hu.trans_le (hd z hz).1
    obtain ⟨hl,hr⟩ := lt_min_iff.mp hm
    refine (side_harmonic hu hl hr (sub_pos.mpr hbc) (by ring)).trans ?_
    rw [two_mul]
    exact add_le_add
      (div_le_div_of_nonneg_left hu.le (sqrt_pos.mpr hm) (sqrt_le_sqrt (min_le_left _ _)))
      (div_le_div_of_nonneg_left hu.le (sqrt_pos.mpr hm) (sqrt_le_sqrt (min_le_right _ _)))
  have he : 2*(A/t^4) = 2*A*t*u := by
    field_simp
    linear_combination -hut
  simp_rw [he,mul_div_assoc (2*A*t) u]
  rw [← mul_sum]
  have hsum := sum_le_sum hi
  rw [← mul_sum] at hsum
  have hw := hsum.trans (mul_le_mul_of_nonneg_left (rim_inv hu I hsep hd)
    (by norm_num : (0:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*A*t)).trans_eq ?_
  rw [sqrt_div hs.le, sqrt_sq ht.le]
  field_simp
  ring

end OracleCount.GridCone
