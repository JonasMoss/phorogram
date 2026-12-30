module
public import GridCounts.StableSlidePairRoute
public import GridCounts.StableBlockDistance
import Mathlib.Tactic

/-! # A signed optimal subpath stays close to its chord

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Subtract the energy of the chord from the energy of the two pieces
meeting at a knot. The difference controls the squared height error
divided by the span. A price budget of one cubed span therefore gives
a quadratic height bound, irrespective of the number of short bins.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l L v D : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j a b i : ℕ}

private theorem tube_energy {p s t : ℝ} (hl : s < p) (hr : p < t) (hd : t-s ≤ D)
    (he : (W p-W s)^2/(p-s) + (W t-W p)^2/(t-p) - (W t-W s)^2/(t-s) ≤ 4*D^3) :
    |W p - splitChord W p s t| ≤ 2*D^2 := by
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hl.trans hr)
  have hD := h₃.trans_le hd
  let e := W p - splitChord W p s t
  have h : e^2/(p-s) + e^2/(t-p) =
      (W p-W s)^2/(p-s) + (W t-W p)^2/(t-p) - (W t-W s)^2/(t-s) := by
    unfold e splitChord
    field_simp
    ring
  have hh : e^2/(p-s) ≤ 4*D^3 :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h₂.le)).trans (h.trans_le he)
  have hs : e^2 ≤ (2*D^2)^2 := by
    refine ((div_le_iff₀ h₁).mp hh).trans ?_
    refine (mul_le_mul_of_nonneg_left ((sub_le_sub_right hr.le s).trans hd)
      (by positivity : 0 ≤ 4*D^3)).trans_eq ?_
    ring
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

theorem Route.tube_knot (hx : Route S l L x j) (hab : a < b) (hb : b ≤ j)
    (hai : a ≤ i) (hib : i ≤ b) (hD : x b - x a ≤ D)
    (hv : (↑(b-a):ℝ)*|v| ≤ D^3)
    (hc : pathCost (fee W id v) x a b ≤ fee W id v (x a) (x b)) :
    |W (x i) - splitChord W (x i) (x a) (x b)| ≤ 2*D^2 := by
  have h := hx.mono (hab.le.trans hb) hb hab
  rcases hai.eq_or_lt with rfl | ha
  · simp [splitChord,show 0 ≤ 2*D^2 by positivity]
  rcases hib.eq_or_lt with rfl | hi
  · simp [splitChord,(sub_pos.mpr h).ne',show 0 ≤ 2*D^2 by positivity]
  apply tube_energy (hx.mono (hab.le.trans hb) (hib.trans hb) ha)
    (hx.mono (hib.trans hb) hb hi) hD
  have h₁ := add_le_add (hx.chord_energy hai (hib.trans hb) W) (hx.chord_energy hib hb W)
  rw [pathCost_add _ _ hai hib] at h₁
  have hp : pathCost (fee W id v) x a b = pathCost (fee W id 0) x a b + (↑(b-a):ℝ)*v := by
    simp only [pathCost,fee,add_zero,Finset.sum_add_distrib,Finset.sum_const,
      Nat.card_Ico,nsmul_eq_mul]
  rw [hp,fee,energy,targetBias_id h] at hc
  have hm : (1:ℝ) ≤ ↑(b-a) := Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hab)
  have h₂ : v ≤ D^3 := (le_abs_self v).trans ((le_mul_of_one_le_left (abs_nonneg _) hm).trans hv)
  have h₃ := (mul_le_mul_of_nonneg_left (neg_le_abs v) (Nat.cast_nonneg (α:=ℝ) (b-a))).trans hv
  have h₄ := pow_le_pow_left₀ (sub_nonneg.mpr h.le) hD 3
  have h₅ := pow_nonneg ((sub_nonneg.mpr h.le).trans hD) 3
  linarith only [h₁,h₂,h₃,h₄,h₅,hc]

theorem Route.tube_chord (hx : Route S l L x j) (hab : a < b) (hb : b ≤ j)
    (hai : a ≤ i) (hib : i < b) (hD : x b - x a ≤ D)
    (hv : (↑(b-a):ℝ)*|v| ≤ D^3)
    (hc : pathCost (fee W id v) x a b ≤ fee W id v (x a) (x b))
    {p : ℝ} (hl : x i ≤ p) (hr : p ≤ x (i+1)) :
    |splitChord W p (x i) (x (i+1)) - splitChord W p (x a) (x b)| ≤ 2*D^2 := by
  refine chord_between ?_ ?_ hl hr
  · rw [show splitChord W (x i) (x i) (x (i+1)) = W (x i) by simp [splitChord]]
    exact hx.tube_knot hab hb hai hib.le hD hv hc
  · rw [show splitChord W (x (i+1)) (x i) (x (i+1)) = W (x (i+1)) by
      simp [splitChord,(sub_pos.mpr (hx.inc i (hib.trans_le hb))).ne']]
    exact hx.tube_knot hab hb (hai.trans (Nat.le_succ i)) hib hD hv hc

end OracleCount.GridCone
