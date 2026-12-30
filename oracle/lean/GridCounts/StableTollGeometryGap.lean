module
public import GridCounts.StableTollGeometry
import Mathlib.Tactic

/-! # A two-edge exchange estimate uniform near the middle knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Measure the vertical error after subtracting the line through the two
outer knots. A large signed toll then excludes an entire neighbourhood
of the middle knot. Its size depends on the toll and the two widths,
not on a lower bound on the distance between the new and old knots.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def tollDistance (W : ℝ → ℝ) (l p r a : ℝ) :=
  |(W a - splitChord W a l r) - (W p - splitChord W p l r)| + (r-l)*|a-p|

private theorem split_gap_bound {D K L u w H E e : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hH : 0 < H)
    (he : 0 ≤ e) (hw : |w| ≤ |u|+e)
    (hE : e + |D-K| ≤ E) (hs : 16*E ≤ D) (ht : 16*L*E ≤ H)
    (hp : L/D * (u^2 - (D/2)^2) ≤ 2*H) :
    L/K * (w^2 - (K/2)^2) - L/D * (u^2 - (D/2)^2) ≤ 3*H/4 := by
  have he₀ : 0 ≤ E := (add_nonneg he (abs_nonneg _)).trans hE
  have h1 : e ≤ E := (le_add_of_nonneg_right (abs_nonneg _)).trans hE
  have h2 : |D-K| ≤ E := (le_add_of_nonneg_left he).trans hE
  have hk₁ : D/2 ≤ K := by linarith only [hs,(abs_le.mp h2).2,he₀]
  have hk₂ : K ≤ 2*D := by linarith only [hs,(abs_le.mp h2).1,he₀]
  have hK : 0 < K := (half_pos hD).trans_le hk₁
  let J := L/D * (u^2 - (D/2)^2)
  have hj : D*J = L*u^2 - L*D^2/4 := by unfold J; field_simp; ring
  have hup : 2*L*|u| ≤ 2*H + 5*L*D/4 := by
    have h₀ := mul_nonneg hL.le (sq_nonneg (|u|-D))
    rw [sub_sq,sq_abs] at h₀
    apply le_of_mul_le_mul_left _ hD
    linarith only [h₀,hj,mul_le_mul_of_nonneg_left (show J ≤ 2*H from hp) hD.le]
  have hsq : L*(w^2-u^2) ≤ e * (2*H + 3*L*D) := by
    have h₀ := pow_le_pow_left₀ (abs_nonneg w) hw 2
    rw [sq_abs,add_sq,sq_abs] at h₀
    have h₂ : L*(2*|u| + e) ≤ 2*H + 3*L*D := by
      have h₁ : e ≤ D := by linarith only [h1,hs,he₀]
      linarith only [hup,mul_le_mul_of_nonneg_left h₁ hL.le,mul_pos hL hD]
    linarith only [mul_le_mul_of_nonneg_left h₀ hL.le,mul_le_mul_of_nonneg_left h₂ he]
  have hterm : (D-K)*(J + L*(D+K)/4) ≤ |D-K| * (2*H + 3*L*D) := by
    have h₀ : 0 ≤ J + L*(D+K)/4 := by
      apply nonneg_of_mul_nonneg_right _ hD
      linarith only [hj,mul_nonneg hL.le (sq_nonneg u),mul_pos hD (mul_pos hL hK)]
    have h₁ : J + L*(D+K)/4 ≤ 2*H + 3*L*D := by
      linarith only [show J ≤ 2*H from hp,mul_le_mul_of_nonneg_left hk₂ hL.le,mul_pos hL hD]
    exact mul_le_mul (le_abs_self _) h₁ h₀ (abs_nonneg _)
  have hid : K*(L/K * (w^2 - (K/2)^2) - J) =
      L*(w^2-u^2) + (D-K)*(J + L*(D+K)/4) := by
    have h₀ : K*(L/K * (w^2 - (K/2)^2)) = L*w^2 - L*K^2/4 := by field_simp; ring
    linarith only [hj,h₀]
  apply le_of_mul_le_mul_left _ hK
  change K*(L/K * (w^2 - (K/2)^2) - J) ≤ _
  rw [hid]
  refine (add_le_add hsq hterm).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ 2*H + 3*L*D)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs hH.le,mul_le_mul_of_nonneg_left ht hD.le,
    mul_le_mul_of_nonneg_left hk₁ hH.le,mul_pos hH hD]

theorem tollSplit_gap_of_error {l p r a H e : ℝ} {W : ℝ → ℝ}
    (hl : l < p) (hr : p < r) (hH : 0 < H) (hp : tollSplit W l p r ≤ 2*H)
    (he : 0 ≤ e) (hw : |W a - splitChord W a l r| ≤ |W p - splitChord W p l r| + e)
    (hs : 16*(e + (r-l)*|a-p|) ≤ (p-l)*(r-p))
    (ht : 16*(r-l)*(e + (r-l)*|a-p|) ≤ H) :
    l < a ∧ a < r ∧ tollSplit W l a r - tollSplit W l p r ≤ 3*H/4 := by
  have hL := sub_pos.mpr (hl.trans hr)
  have hD := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)
  have hl' : l < a ∧ a < r := by
    have hlt : (r-l)*|a-p| < (p-l)*(r-p) := by
      linarith only [hs,hD,he]
    have h₁ : |a-p| < p-l := lt_of_mul_lt_mul_left
      (by linarith only [hlt,sq_nonneg (p-l)] : (r-l)*|a-p| < (r-l)*(p-l)) hL.le
    have h₂ : |a-p| < r-p := lt_of_mul_lt_mul_left
      (by linarith only [hlt,sq_nonneg (r-p)] : (r-l)*|a-p| < (r-l)*(r-p)) hL.le
    exact ⟨by linarith only [(abs_lt.mp h₁).1],by linarith only [(abs_lt.mp h₂).2]⟩
  refine ⟨hl'.1,hl'.2,split_gap_bound hD hL hH he hw ?_ hs ht hp⟩
  refine add_le_add le_rfl ?_
  rw [show (p-l)*(r-p) - (a-l)*(r-a) = (a+p-l-r)*(a-p) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [hl'.1,hl],by linarith only [hl'.2,hr]⟩) (abs_nonneg _)

theorem tollSplit_gap {l p r a H : ℝ} {W : ℝ → ℝ}
    (hl : l < p) (hr : p < r) (hH : 0 < H) (hp : tollSplit W l p r ≤ 2*H)
    (hs : 16*tollDistance W l p r a ≤ (p-l)*(r-p))
    (ht : 16*(r-l)*tollDistance W l p r a ≤ H) :
    l < a ∧ a < r ∧ tollSplit W l a r - tollSplit W l p r ≤ 3*H/4 := by
  refine tollSplit_gap_of_error hl hr hH hp (abs_nonneg _) ?_ hs ht
  rw [add_comm]
  simpa using abs_add_le ((W a - splitChord W a l r) - (W p - splitChord W p l r))
    (W p - splitChord W p l r)

variable {S : Set ℝ} {l r a d z b v γ H : ℝ} {P : Finset ℝ}
  {x y : ℕ → ℝ} {j m i : ℕ} {W : ℝ → ℝ}

theorem Route.tollSplit_delete (hy : Route S l d y m) (hs : (S ∩ Set.Icc l d).Finite)
    (hc : pathCost (fee W id v) y 0 m ≤ segmentValue S l d (fee W id v) + γ)
    (hi : i+2 ≤ m) : tollSplit W (y i) (y (i+1)) (y (i+2)) ≤ γ-v := by
  have h₁ := hy.edgeExcess_bound hs (fee W id v) (I:={i,i+1}) (by
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    omega)
  rw [Finset.sum_insert (by simp),Finset.sum_singleton] at h₁
  have h₂ := edgeExcess_nonneg hs (hy.left ▸ hy.mem 0 (Nat.zero_le m))
    (hy.site (by omega : i ≤ m)) (hy.site hi)
    ((hy.inc i (by omega)).trans (hy.inc _ hi)) (fee W id v)
  unfold edgeExcess at h₁ h₂
  linarith only [hc,h₁,h₂,tollSplit_fee W v (hy.inc i (by omega)) (hy.inc _ hi)]

theorem Route.tollSpan_distance (hx : Route S l r x j) (hs : (S ∩ Set.Icc l r).Finite)
    (ha : UsesSite x j a) (hd : UsesSite x j d) (haz : a ≤ z) (hbd : b ≤ d)
    (hg : (a = z ∧ d = b) ∨ ∀ p ∈ P, p ≤ a ∨ d ≤ p)
    (hy : Route S l d y m)
    (hc : pathCost (fee W id v) y 0 m ≤ segmentValue S l d (fee W id v) + γ)
    (hi : i+2 ≤ m) (hH : 0 < H) (hv : -H ≤ v) (hγ : γ ≤ H/4)
    (ht : H < tollSpan S l P x j (fee W id v) z b) :
    min ((y (i+1)-y i)*(y (i+2)-y (i+1))) (H/(y (i+2)-y i)) <
      16*tollDistance W (y i) (y (i+1)) (y (i+2)) a := by
  have hdr : d ≤ r := by
    obtain ⟨t,ht,rfl⟩ := hd
    exact (hx.site ht).2.2
  have hsd := hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc le_rfl hdr))
  have h₁ := hy.inc i (by omega)
  have h₂ := hy.inc _ hi
  have hL := sub_pos.mpr (h₁.trans h₂)
  refine lt_of_not_ge fun hn => ?_
  obtain ⟨h3,h4⟩ := le_min_iff.mp hn
  obtain ⟨hl,hr,hgap⟩ := tollSplit_gap h₁ h₂ hH
    ((hy.tollSplit_delete hsd hc hi).trans (by linarith only [hv,hγ,hH])) h3
    (by linarith only [(le_div_iff₀ hL).mp h4])
  have hswap := hx.tollSpan_swap hs ha hd haz hbd hg hy hc hi hl hr
  linarith only [ht,hswap,hgap,hγ]

end OracleCount.GridCone
