module
public import GridCounts.StableMark
public import GridCounts.StableSlidePairRoute
public import GridCounts.StableVisitSpan
import Mathlib.Tactic

/-! # Signed turn bound after retaining a subset of knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two endpoint secants cost at most the full energy of the subpath
before adding the price. Comparing to the direct edge charges just
one price budget for all the removed knots.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_skeleton_factor {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    ((z+y)^3/12 + 1)*(1/z+1/y) ≤ ((1+z)^2*(1+y)^2*(z+y+1/√z+1/√y))^2 := by
  rw [mul_pow]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have hs : (z+y)^3/12 + 1 ≤ (1+(z+y))^4 := by
      linarith only [show 0 ≤ z+y by positivity, sq_nonneg (z+y),
        pow_nonneg (show 0 ≤ z+y by positivity) 3, pow_nonneg (show 0 ≤ z+y by positivity) 4]
    refine hs.trans ?_
    rw [← mul_pow,← pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [mul_pos hz hy]) 4
  · have h₁ : (1/√z)^2 = 1/z := by rw [div_pow,sq_sqrt hz.le,one_pow]
    have h₂ : (1/√y)^2 = 1/y := by rw [div_pow,sq_sqrt hy.le,one_pow]
    have h₃ : 0 ≤ 2*(z+y)*(1/√z) := by positivity
    have h₄ : 0 ≤ 2*(z+y+1/√z)*(1/√y) := by positivity
    linarith only [h₁,h₂,h₃,h₄,sq_nonneg (z+y)]

private theorem visit_skeleton_scale {A B X Y t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (he : X^2/A + Y^2/B - (X+Y)^2/(A+B) ≤ (A+B)^3/12 + 1/t^6) :
    let z := A*t^2
    let y := B*t^2
    |Y/B-X/A| ≤ (1+z)^2*(1+y)^2*((z+y+1/√z+1/√y)/t^2) := by
  intro z y
  have hz : 0 < z := by unfold z; positivity
  have hy : 0 < y := by unfold y; positivity
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  calc
    _ = (X^2/A + Y^2/B - (X+Y)^2/(A+B))*t^6*(1/z+1/y) := by
      unfold z y
      field_simp
      ring
    _ ≤ ((A+B)^3/12 + 1/t^6)*t^6*(1/z+1/y) := by gcongr
    _ = ((z+y)^3/12 + 1)*(1/z+1/y) := by
      congr 1
      unfold z y
      field_simp
    _ ≤ _ := visit_skeleton_factor hz hy

theorem BestPath.visit_skeleton_signed {S : Set ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j a b c : ℕ}
    {v t : ℝ} (ox : BestPath S (fee W id v) x j) (ha : a < b) (hb : b < c) (hc : c ≤ j)
    (ht : 0 < t) (hv : |v| * (↑(c-a):ℝ) ≤ 1/t^6) :
    let z := (x b-x a)*t^2
    let y := (x c-x b)*t^2
    |edgeTurn W (x a) (x b) (x c)| ≤ (1+z)^2*(1+y)^2*((z+y+1/√z+1/√y)/t^2) := by
  have h₁ := ox.mono ha (hb.le.trans hc)
  have h₂ := ox.mono hb hc
  refine visit_skeleton_scale (X := W (x b)-W (x a)) (Y := W (x c)-W (x b))
    (sub_pos.mpr h₁) (sub_pos.mpr h₂) ht ?_
  rw [sub_add_sub_cancel',sub_add_sub_cancel']
  have hx := ox.route rfl rfl
  have he := add_le_add (hx.chord_energy ha.le (hb.le.trans hc) W)
    (hx.chord_energy hb.le hc W)
  rw [pathCost_add _ _ ha.le hb.le] at he
  have hd := ox.visit_direct (ha.trans hb) hc
  have hp : pathCost (fee W id v) x a c = pathCost (fee W id 0) x a c + (↑(c-a):ℝ)*v := by
    simp only [pathCost,fee,add_zero,Finset.sum_add_distrib,Finset.sum_const,
      Nat.card_Ico,nsmul_eq_mul]
  rw [hp,fee,energy,targetBias_id (h₁.trans h₂)] at hd
  have hm : (1:ℝ) ≤ ↑(c-a) := Nat.one_le_cast.mpr (Nat.sub_pos_of_lt (ha.trans hb))
  have hprice := (mul_le_mul_of_nonneg_right (neg_le_abs v) (sub_nonneg.mpr hm)).trans
    ((mul_le_mul_of_nonneg_left (sub_le_self _ one_pos.le) (abs_nonneg v)).trans hv)
  linarith only [hd,he,hprice]

end OracleCount.GridCone
