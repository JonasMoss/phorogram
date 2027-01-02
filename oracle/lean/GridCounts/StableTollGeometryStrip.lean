module
public import GridCounts.StableTollGeometryGap
import Mathlib.Tactic

/-! # Vertical separation inside a signed prefix bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For a return near the end of a bin the insertion bound degenerates.
Use it to locate a nearby endpoint, then exchange that endpoint for
the proposed return. This gives a vertical exclusion strip whose width
does not depend on how close the return is to either endpoint.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem toll_insert_location {W : ℝ → ℝ} {p a q H : ℝ}
    (hp : p < a) (hq : a < q) (hH : 0 < H) (h : H/4 < tollSplit W p a q) :
    H*min (a-p) (q-a) < 8*|W a - splitChord W a p q|^2 := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hq
  have h₃ := sub_pos.mpr (hp.trans hq)
  have h₄ : min (a-p) (q-a)*(q-p) ≤ 2*((a-p)*(q-a)) := by
    rcases le_total (a-p) (q-a) with hl|hr
    · rw [min_eq_left hl]
      linarith only [mul_le_mul_of_nonneg_left hl h₁.le]
    rw [min_eq_right hr]
    linarith only [mul_le_mul_of_nonneg_left hr h₂.le]
  unfold tollSplit at h
  rw [div_mul_eq_mul_div,(lt_div_iff₀ (mul_pos h₁ h₂))] at h
  rw [sq_abs]
  apply lt_of_mul_lt_mul_left _ h₃.le
  linarith only [h,mul_le_mul_of_nonneg_left h₄ hH.le,
    mul_nonneg h₃.le (sq_nonneg (splitRadius a p q))]

private theorem toll_strip_bounds {H L U E t D : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hU : L ≤ U)
    (he : 32*E ≤ D) (he' : 32*E ≤ H/U) (hE : 0 ≤ E)
    (hnear : H*t < 8*E^2) :
    16*(E + L*t) ≤ D ∧ 16*L*(E + L*t) ≤ H := by
  have hu := hL.trans_le hU
  have heh := (le_div_iff₀ hu).mp he'
  have ht' : L*t ≤ E := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [mul_lt_mul_of_pos_left hnear hL,
      mul_le_mul_of_nonneg_right heh hE,mul_le_mul_of_nonneg_right hU (sq_nonneg E),
      mul_nonneg hL.le (sq_nonneg E)]
  constructor
  · linarith only [he,ht']
  linarith only [mul_le_mul_of_nonneg_left ht' hL.le,heh,mul_le_mul_of_nonneg_left hU hE]

private theorem toll_interpolate {W : ℝ → ℝ} {l p q r a : ℝ}
    (hp : p < a) (hq : a < q) (hl : l ≤ p) (hr : q ≤ r) :
    |W a - splitChord W a l r| ≤
      max |W p - splitChord W p l r| |W q - splitChord W q l r| +
        |W a - splitChord W a p q| := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hq
  have h₃ := sub_pos.mpr (hp.trans hq)
  have h₄ := sub_pos.mpr (hl.trans_lt ((hp.trans hq).trans_le hr))
  let f t := W t - splitChord W t l r
  have he : (q-p)*(W a - splitChord W a l r) =
      ((q-a)*f p + (a-p)*f q) + (q-p)*(W a - splitChord W a p q) := by
    unfold f splitChord
    field_simp
    ring
  apply le_of_mul_le_mul_left _ h₃
  rw [← abs_of_pos h₃,← abs_mul,he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos h₃,mul_add]
  refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
  rw [abs_mul,abs_mul,abs_of_pos h₁,abs_of_pos h₂]
  have a₁ := mul_le_mul_of_nonneg_left (le_max_left |f p| |f q|) h₂.le
  have a₂ := mul_le_mul_of_nonneg_left (le_max_right |f p| |f q|) h₁.le
  change (q-a)*|f p| + (a-p)*|f q| ≤ (q-p)*max |f p| |f q|
  linarith only [a₁,a₂]

variable {S : Set ℝ} {l r a d z b v γ H : ℝ} {P : Finset ℝ}
  {x y : ℕ → ℝ} {j m i : ℕ} {W : ℝ → ℝ}

theorem Route.tollSpan_strip (hx : Route S l r x j) (hs : (S ∩ Set.Icc l r).Finite)
    (ha : UsesSite x j a) (hd : UsesSite x j d) (haz : a ≤ z) (hbd : b ≤ d)
    (hg : (a = z ∧ d = b) ∨ ∀ p ∈ P, p ≤ a ∨ d ≤ p)
    (hy : Route S l d y m)
    (hc : pathCost (fee W id v) y 0 m ≤ segmentValue S l d (fee W id v) + γ)
    (hi : i+3 ≤ m) (hp : y (i+1) < a) (hq : a < y (i+2))
    (hH : 0 < H) (hv : -H ≤ v) (hv' : v ≤ H/2) (hγ : γ ≤ H/4)
    (ht : H < tollSpan S l P x j (fee W id v) z b) :
    let A := y (i+1)-y i
    let B := y (i+2)-y (i+1)
    let C := y (i+3)-y (i+2)
    min (min (A*B) (B*C)) (H/(A+B+C)) <
      32*|W a - splitChord W a (y (i+1)) (y (i+2))| := by
  intro A B C
  let E := |W a - splitChord W a (y (i+1)) (y (i+2))|
  have h₁ := hy.inc i (by omega)
  have h₂ := hy.inc (i+1) (by omega)
  have h₃ := hy.inc (i+2) hi
  have hnear : H*min (a-y (i+1)) (y (i+2)-a) < 8*E^2 := by
    have h := hx.tollSpan_insert hs ha hd haz hbd hg hy hc (by omega : i+1 < m) hp hq
    exact toll_insert_location hp hq hH (by linarith only [h,ht,hγ,hv'])
  have hdr : d ≤ r := by
    obtain ⟨t,ht,rfl⟩ := hd
    exact (hx.site ht).2.2
  have hsd := hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc le_rfl hdr))
  refine lt_of_not_ge fun hn => ?_
  obtain ⟨he,he'⟩ := le_min_iff.mp hn
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
  have hclose (n : ℕ) (hn : n+2 ≤ m) (hD : 32*E ≤ (y (n+1)-y n)*(y (n+2)-y (n+1)))
      (hu : y (n+2)-y n ≤ A+B+C) (hloc : H*|a-y (n+1)| < 8*E^2)
      (hw : |W a - splitChord W a (y n) (y (n+2))| ≤
        |W (y (n+1)) - splitChord W (y (n+1)) (y n) (y (n+2))| + E) : False := by
    have hL := hy.inc n (by omega)
    have hR := hy.inc (n+1) hn
    obtain ⟨hs',ht'⟩ := toll_strip_bounds hH (sub_pos.mpr (hL.trans hR)) hu
      hD he' (abs_nonneg _) hloc
    obtain ⟨hl,hr,hgap⟩ := tollSplit_gap_of_error hL hR hH
      ((hy.tollSplit_delete hsd hc hn).trans (by linarith only [hv,hγ,hH])) (abs_nonneg _) hw hs' ht'
    have hswap := hx.tollSpan_swap hs ha hd haz hbd hg hy hc hn hl hr
    linarith only [ht,hswap,hgap,hγ]
  rcases le_total (a-y (i+1)) (y (i+2)-a) with h|h
  · rw [min_eq_left h] at hnear
    refine hclose i (by omega) he₁ (by unfold A B C; linarith only [h₃])
      (by rwa [abs_of_pos (sub_pos.mpr hp)]) ?_
    have h₀ := toll_interpolate (W:=W) hp hq h₁.le le_rfl
    have hr : splitChord W (y (i+2)) (y i) (y (i+2)) = W (y (i+2)) := by
      unfold splitChord
      rw [div_self (sub_pos.mpr (h₁.trans h₂)).ne']
      ring
    rw [hr,sub_self,abs_zero,max_eq_left (abs_nonneg _)] at h₀
    exact h₀
  rw [min_eq_right h] at hnear
  refine hclose (i+1) hi he₂ (by unfold A B C; linarith only [h₁])
    (by rwa [abs_sub_comm,abs_of_pos (sub_pos.mpr hq)]) ?_
  have h₀ := toll_interpolate (W:=W) hp hq le_rfl h₃.le
  have hl : splitChord W (y (i+1)) (y (i+1)) (y (i+3)) = W (y (i+1)) := by simp [splitChord]
  rw [hl,sub_self,abs_zero,max_eq_right (abs_nonneg _)] at h₀
  exact h₀

end OracleCount.GridCone
