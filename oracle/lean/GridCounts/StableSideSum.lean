module
public import GridCounts.StableSlopeTrace
import Mathlib.Tactic

/-! # Sum of inverse bridge standard deviations

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Split the singularity at the two ends of a bin. In each direction,
bound the mass of a site by the increment of the square root across
the preceding mesh interval. Spacing makes these intervals disjoint.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real Finset
open scoped Classical

private theorem side_step {u d : ℝ} (hu : 0 < u) (hd : u ≤ d) :
    u / √d ≤ 2*(√d - √(d-u)) := by
  have hp := hu.trans_le hd
  rw [div_le_iff₀ (sqrt_pos.mpr hp)]
  nlinarith only [sq_sqrt hp.le, sq_sqrt (sub_nonneg.mpr hd), sq_nonneg (√d - √(d-u))]

private theorem side_inv {u D : ℝ} (hu : 0 < u) (f : ℝ → ℝ) (I : Finset ℝ)
    (h : ∀ z ∈ I, u ≤ f z ∧ f z ≤ D)
    (hsep : ∀ z ∈ I, ∀ v ∈ I, z ≠ v → f z ≤ f v → u ≤ f v - f z) :
    ∑ z ∈ I, u / √(f z) ≤ 2*√D := by
  induction I using Finset.induction_on_max_value f generalizing D with
  | empty => rw [sum_empty]; positivity
  | insert v I hv hle ih =>
    have hv' := mem_insert_self v I
    obtain ⟨hv₀,hv₁⟩ := h v hv'
    have hp := ih (D := f v-u) (by
      intro z hz
      have hz' : z ∈ insert v I := mem_insert_of_mem hz
      have hs := hsep z hz' v hv' (by rintro rfl; contradiction) (hle z hz)
      exact ⟨(h z hz').1, by linarith only [hs]⟩)
      (fun z hz t ht => hsep z (mem_insert_of_mem hz) t (mem_insert_of_mem ht))
    rw [sum_insert hv]
    linarith only [side_step hu hv₀,hp,sqrt_le_sqrt hv₁]

private theorem side_harmonic {x y u D : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y)
    (hD : 0 < D) (h : D = x+y) :
    u / √(x*y/D) ≤ u / √x + u / √y := by
  have hs : √D ≤ √x + √y := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [h, sq_sqrt hx.le, sq_sqrt hy.le, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
  rw [sqrt_div' _ hD.le, sqrt_mul hx.le]
  field_simp
  linarith only [hs]

theorem side_sum {t u B a b c : ℝ} (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (ha : 0 < a) (hB : 0 < B) (hbc : b < c) (hwide : c-b ≤ B/t^2) (I : Finset ℝ)
    (hI : ∀ z ∈ I, b < z ∧ z < c) (hsep : ∀ z ∈ I, ∀ v ∈ I, z < v → u ≤ v-z)
    (hb : ∀ z ∈ I, u ≤ z-b) (hc : ∀ z ∈ I, u ≤ c-z) :
    (∑ z ∈ I, 2*(a/t^4)/√((z-b)*(c-z)/(c-b))) ≤ 8*a*√B := by
  have h₁ := side_inv (D := c-b) hu (fun z => z-b) I
    (fun z hz => ⟨hb z hz, sub_le_sub_right (hI z hz).2.le b⟩) (by
      intro z hz v hv hne hle
      have hlt : z < v := lt_of_le_of_ne (by linarith only [hle]) hne
      linarith only [hsep z hz v hv hlt])
  have h₂ := side_inv (D := c-b) hu (fun z => c-z) I
    (fun z hz => ⟨hc z hz, sub_le_sub_left (hI z hz).1.le c⟩) (by
      intro z hz v hv hne hle
      have hlt : v < z := lt_of_le_of_ne (by linarith only [hle]) hne.symm
      linarith only [hsep v hv z hz hlt])
  have h₃ : (∑ z ∈ I, u/√((z-b)*(c-z)/(c-b))) ≤ 4*√(B/t^2) := by
    refine le_trans (b := ∑ z ∈ I, (u/√(z-b) + u/√(c-z))) (sum_le_sum ?_) ?_
    · intro z hz
      exact side_harmonic hu (sub_pos.mpr (hI z hz).1) (sub_pos.mpr (hI z hz).2)
        (sub_pos.mpr hbc) (by ring)
    · rw [sum_add_distrib]
      linarith only [h₁,h₂,sqrt_le_sqrt hwide]
  have hs : 2*(a/t^4) = 2*a*t*u := by
    field_simp
    linear_combination -hut
  simp_rw [hs,mul_div_assoc (2*a*t) u]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*a*t)).trans_eq ?_
  rw [sqrt_div hB.le, sqrt_sq ht.le]
  field_simp
  ring

end OracleCount.GridCone
