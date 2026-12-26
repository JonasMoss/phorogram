module

public import RegularSecond.Aggregate.LineDrift

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

namespace Anchored
open LineSpline
open Spline (menu_ord ord_small)
variable {v : ℝ → ℝ} {C c η : ℝ} {U Ω : Set ℝ} {k : ℕ → ℝ → ℝ → ℝ}


private theorem max_tail (D : LineSpline.Dens U f v C) (A : Draw → ℕ → ℝ)
    {L : ℝ} (h : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ A ⟨n,X⟩ m ≤ z * (n:ℝ)^(-(5/6+1/100):ℝ)} ≤
        ENNReal.ofReal (L * (n:ℝ)^(-(42/100):ℝ) / z^4)) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
      A ⟨n,X⟩ m ≤ Y ⟨n,X⟩ := by
  let Q := fun n m z X => A ⟨n,X⟩ m ≤ z * (n:ℝ)^(-(5/6+1/100):ℝ)
  have ht := menu_tail (A := Q) h
  let P := fun (d : Draw) (z : ℝ) => ∀ m ∈ menu d.n, Q d.n m z d.X
  have hb : ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 1 ≤ z →
      sampleLaw f n {X | ¬ P ⟨n,X⟩ z} ≤ ENNReal.ofReal (|L| / z^4) := by
    filter_upwards [ht,eventually_ge_atTop 1] with n hn h1 z hz
    refine (hn z hz).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast h1) (by norm_num))
  obtain ⟨Y,hy,hY⟩ := tail_envelope D.weak.isProbability_sample P (abs_nonneg _) hb
  refine ⟨Y,hy,?_⟩
  filter_upwards [hY,eventually_ge_atTop 1] with n hn h1
  filter_upwards [hn] with X hX m hm
  obtain ⟨z,hz,hp,he⟩ := hX
  exact (hp m hm).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1:ℝ) ≤ n)
      (by norm_num : -(5/6+1/100:ℝ) ≤ -(5/6))) (zero_le_one.trans hz)).trans he)

theorem rho_remainder (D : LineSpline.Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
      |rho f (1/m) (fun x => linePilot (k n) X x - f x) X| ≤ Y ⟨n,X⟩ + 2*fac c n m := by
  obtain ⟨L,hL⟩ := rho_menu_scaled D P hc K
  let A := fun (d : Draw) (m : ℕ) => |rhoOut f (1/m) (k d.n) d.X|
  let B := fun (d : Draw) (m : ℕ) =>
    |(∑ i, dq (k d.n) (1/m) (d.X i) (d.X i)) / N d ^ 2| - fac c d.n m * spread f (1/m)
  obtain ⟨Y,hy,hY⟩ := max_tail D A (L := L) (hL.mono fun n h m hm z hz => (h m hm z hz).1)
  have hb := max_tail (f := f) D B (L := L)
  obtain ⟨Z,hz,hZ⟩ := hb (by
    filter_upwards [hL] with n hn m hm z h1
    unfold B N
    simp only [sub_le_iff_le_add]
    exact (hn m hm z h1).2)
  refine ⟨_,hy.add hz,?_⟩
  filter_upwards [hY,hZ,menu_pos] with n h1 h2 hm
  filter_upwards [h1,h2] with X hx hy m h
  have hp := hm m h
  have hu := spread_le D (show (0:ℝ) < 1/m by positivity)
  have hf : 0 ≤ fac c n m := by unfold fac; positivity
  have he : rho f (1/m) (fun x => linePilot (k n) X x - f x) X =
      rhoOut f (1/m) (k n) X + (∑ i, dq (k n) (1/m) (X i) (X i)) / (n:ℝ)^2 := by
    rw [rhoOut]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  have h3 := hx m h
  have h4 := hy m h
  dsimp only [A,B,N] at h3 h4
  linarith only [h3,h4,mul_le_mul_of_nonneg_left hu hf]

theorem diagonal_gap (D : LineSpline.Dens U f v C) (hc : 0 < c) (he : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
      4 * fac c n m ≤ η * gap (LineSpline.pr v) n m + K * (n:ℝ)^(-(5/6):ℝ) := by
  have ha := D.energy_pos
  let a := (slopeEnergy (LineSpline.pr v)/6)^(1/3:ℝ)
  let K := 4*(7*(2*a⁻¹)*c⁻¹^2)
  have hk : 0 ≤ K := by unfold K a; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [nums D hc,ord_small (7*1*c⁻¹^2*1) (a := -(1/3-1/100)-1/2+(-(1/3-1/100))+1)
    (b := 0) (ε := η/40) (by norm_num) (by positivity)] with n O hs m hm
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  obtain ⟨hm0,hi⟩ := O.menu m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  by_cases hnear : CloseTo (LineSpline.pr v) n m
  · have hu := (fac_ord (p := 1/3) O (O.close m hnear).2).2
    rw [show -(1/3:ℝ)-1/2 = -(5/6) by norm_num] at hu
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg he.le (gap_nonneg ha O.one hm')))
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · have hu := ((fac_ord (p := 1/3-1/100) O hi).mul hn hi).mul hn
      (show Spline.Ord n n 1 1 from ⟨hn.le, by simp⟩)
    rw [mul_one] at hu
    have hb := hs _ hu
    rw [rpow_zero,mul_one] at hb
    have hq : fac c n m ≤ η/40 * (m/n) := by
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hm'] at hb
      rw [← mul_div_assoc, le_div_iff₀ hn]
      exact hb
    have hg := gap_far ha O.one hm' (not_le.mp hnear)
    unfold smoothRisk at hg
    have ht : (m:ℝ)/n ≤ 10 * gap (LineSpline.pr v) n m := by
      linarith [show 0 ≤ slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2) by positivity]
    linarith only [hq,mul_le_mul_of_nonneg_left ht he.le,
      mul_nonneg hk (by positivity : 0 ≤ (n:ℝ)^(-(5/6):ℝ))]

end Anchored
end OracleCount.RegularSecond.Aggregate
