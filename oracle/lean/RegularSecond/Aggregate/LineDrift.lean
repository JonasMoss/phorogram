module

public import RegularSecond.Aggregate.Gain

public import RegularSecond.LineSpline.Main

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

/-- The deterministic oscillatory term has the target order near the
optimum. Away from it a small fraction of the bias suffices. -/
theorem wave_gap (D : LineSpline.Dens U f v C)
    (hc : 0 < c) (he : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
      2 * (|wave v (gap4 c n) m| * (m:ℝ)⁻¹^2) ≤
        η/2 * gap (LineSpline.pr v) n m + K * (n:ℝ)^(-(5/6):ℝ) := by
  have hA := D.energy_pos
  let a := (slopeEnergy (LineSpline.pr v)/6)^(1/3:ℝ)
  obtain ⟨B,hb⟩ := wave_ord (c := c) D (2*a⁻¹) (p := 1/3) le_rfl
  obtain ⟨L,hl⟩ := wave_ord (c := c) D 1 (p := 1/3-1/100) (by norm_num)
  let K := 2 * |B * (2*a⁻¹)^2|
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [nums D hc,ord_small L (a := -((1/3-1/100)/2)) (b := 0)
    (ε := η*slopeEnergy (LineSpline.pr v)/480) (by norm_num) (by positivity)] with n O hs m hm
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  obtain ⟨hm0,hi⟩ := O.menu m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hg := gap_nonneg hA O.one hm'
  by_cases hnear : CloseTo (LineSpline.pr v) n m
  · have hu := (O.close m hnear).2
    have hw := ((hb O hm hu).mul hn (hu.pow hn 2)).2
    norm_num at hw
    rw [← inv_pow] at hw
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) hg))
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (by positivity))) (by norm_num)
  · have hw := hs _ (hl O hm hi)
    rw [rpow_zero, mul_one] at hw
    have hf := gap_far hA O.one hm' (not_le.mp hnear)
    have hu : slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2) ≤ 10 * gap (LineSpline.pr v) n m := by
      unfold smoothRisk at hf
      linarith [show 0 ≤ (m:ℝ)/n by positivity]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hk (by positivity)))
    calc
      _ ≤ 2 * (η*slopeEnergy (LineSpline.pr v)/480 * (m:ℝ)⁻¹^2) := by gcongr
      _ = η/20 * (slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2)) := by field_simp; ring
      _ ≤ η/20 * (10 * gap (LineSpline.pr v) n m) := by gcongr
      _ = _ := by ring

private theorem rest_scale {A R D t : ℝ} {J : ℝ} (hJ : 0 < J) {m : ℕ} (hr : 1 ≤ R) (hd : D ≤ R*t) :
    rest A C J m D ≤ R * rest A C J m t := by
  have hs : D + √(2*C*J) ≤ R * (t + √(2*C*J)) := by
    linarith only [hd, mul_le_mul_of_nonneg_right hr (sqrt_nonneg (2*C*J))]
  unfold rest
  linarith only [mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ √(2*C*J) + 1 / m / J * √A), mul_le_mul_of_nonneg_left hs (sqrt_nonneg (2*C*(1/m)))]

/-- The linear displacement of the common slope correction is paid for
by part of the risk gap and a quadratic remainder. -/
theorem drift_gap (D : LineSpline.Dens U f v C) (hc : 0 < c) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ R x : ℝ, 1 ≤ R →
      x ≤ R * (n:ℝ)^(-(1/8)+1/200:ℝ) →
      let M := bestCount (LineSpline.pr v) n
      let J := gap4 c n
      2 * (rest (∫ x, v x ^ 2) C J m x * (m:ℝ)⁻¹ ^ 2) +
        √(∫ x, v x ^ 2) * (2 * (x + √(2*C*J))) *
          (|(m:ℝ) - M| * ((m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹)) ≤
      η/2 * gap (LineSpline.pr v) n m + (2 + 1/(2*η)) * (R^2 * (n:ℝ)^(-(5/6):ℝ)) := by
  obtain ⟨Kr,h1⟩ := rest_ord (c := c) D
  obtain ⟨Ks,h2⟩ := sg_ord (c := c) D
  have hA := D.energy_pos
  let a := ((slopeEnergy (LineSpline.pr v)/6)^(1/3:ℝ))⁻¹
  let K := Ks * (1 * a^2 + 1^2 * a)
  filter_upwards [nums D hc, menu_ord,
    ord_small (Kr * 1^2) (a := -(19/100) + (-(1/3-1/100))*2) (b := -(5/6)) (by norm_num) one_pos,
    ord_small (K^2*(1*1)) (a := (-(12/100) + -(98/100))*2 + (1/3+1/100+1))
      (b := -(5/6)) (by norm_num) one_pos] with n O ho h3 h4 m hm R x hr hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  obtain ⟨hm0,hmu,hmi⟩ := ho m hm
  let t := (n:ℝ)^(-(1/8)+1/200:ℝ)
  let s := (n:ℝ)^(-(5/6):ℝ)
  let M := bestCount (LineSpline.pr v) n
  let J := gap4 c n
  let u := (m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹
  let p := √(∫ x, v x ^ 2) * (2*(t + √(2*C*J))) * u
  have ht : Spline.Ord n t 1 (-(1/8)+1/200) := ⟨by unfold t; positivity, by rw [one_mul]⟩
  have hrst := (h1 O hmi ht).mul hn (hmi.pow hn 2)
  push_cast at hrst
  have hr1 := h3 _ hrst
  rw [one_mul] at hr1
  have hr2 : rest (∫ x, v x ^ 2) C J m x * (m:ℝ)⁻¹^2 ≤ R^2*s := by
    calc
      _ ≤ R * rest (∫ x, v x ^ 2) C J m t * (m:ℝ)⁻¹^2 :=
        mul_le_mul_of_nonneg_right (rest_scale O.pos hr hd) (sq_nonneg _)
      _ ≤ R*s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr1 hr0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by unfold s; positivity)
  have ou : Spline.Ord n u (1*a^2 + 1^2*a) (-(98/100)) :=
    (hmi.mul hn (O.Mi.pow hn 2)).add hn1 ((hmi.pow hn 2).mul hn O.Mi) (by norm_num) (by norm_num)
  have on' : Spline.Ord n n 1 1 := ⟨hn.le, by simp⟩
  have op := (((h2 O ht).mul hn ou).pow hn 2).mul hn (hmu.mul hn on')
  push_cast at op
  have hp : p^2*(m*n:ℝ) ≤ s := by simpa only [one_mul] using h4 _ op
  have hy := young_gap (R := R) he (by positivity : 0 < (m*n:ℝ))
    (displacement hA O.one hm0) hp
  have hs : x + √(2*C*J) ≤ R * (t + √(2*C*J)) := by
    change x ≤ R*t at hd
    linarith only [hd, mul_le_mul_of_nonneg_right hr (sqrt_nonneg (2*C*J))]
  have hmpos : 0 < M := O.Mpos
  have hu : 0 ≤ u := by unfold u; positivity
  have hv := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ √(∫ x, v x ^ 2) * (|(m:ℝ)-M| * u) by positivity)
  dsimp only
  unfold p u M J s at *
  linarith only [hr2,hy,hv]

end Anchored
end OracleCount.RegularSecond.Aggregate
