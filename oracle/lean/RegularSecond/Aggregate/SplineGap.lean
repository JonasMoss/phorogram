module

public import RegularSecond.Aggregate.SplineMoment

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {v : ℝ → ℝ} {C c η : ℝ}

/-- The deterministic oscillatory term has the target order near the
optimum. Away from it a small fraction of the bias suffices. -/
theorem wave_gap (hA : 0 < slopeEnergy f') (h : Slope v (slopeEnergy f') C)
    (hc : 0 < c) (he : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
      2 * (|wave v (Spline.cells c n) m| * (m:ℝ)⁻¹^2) ≤
        η/2 * gap f' n m + K * (n:ℝ)^(-(5/6):ℝ) := by
  let a := (slopeEnergy f'/6)^(1/3:ℝ)
  obtain ⟨B,hb⟩ := wave_ord (R := standard hc) h.pos hA (2*a⁻¹) (p := 1/3) (by norm_num) le_rfl
  obtain ⟨L,hl⟩ := wave_ord (R := standard hc) h.pos hA 1 (p := 1/3-1/100) le_rfl (by norm_num)
  let K := 2 * |B * (2*a⁻¹)^2|
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [ords hA C hc,ord_small L (a := -((1/3-1/100)/2)) (b := 0)
    (ε := η*slopeEnergy f'/480) (by norm_num) (by positivity)] with n O hs m hm
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  obtain ⟨hm0,hi⟩ := O.menu m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hg := gap_nonneg hA O.one hm'
  by_cases hnear : CloseTo f' n m
  · have hu := (O.close m hnear).2
    have hw := ((hb h O hm0 hu).mul hn (hu.pow hn 2)).2
    norm_num at hw
    rw [← inv_pow] at hw
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) hg))
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (by positivity))) (by norm_num)
  · have hw := hs _ (hl h O hm0 hi)
    rw [rpow_zero, mul_one] at hw
    have hf := gap_far hA O.one hm' (not_le.mp hnear)
    have hu : slopeEnergy f' / (12 * (m:ℝ)^2) ≤ 10 * gap f' n m := by
      unfold smoothRisk at hf
      linarith [show 0 ≤ (m:ℝ)/n by positivity]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hk (by positivity)))
    calc
      _ ≤ 2 * (η*slopeEnergy f'/480 * (m:ℝ)⁻¹^2) := by gcongr; exact hw
      _ = η/20 * (slopeEnergy f' / (12 * (m:ℝ)^2)) := by field_simp; ring
      _ ≤ η/20 * (10 * gap f' n m) := by gcongr
      _ = _ := by ring

theorem young_gap {x p g R s b : ℝ} (he : 0 < η) (hb : 0 < b)
    (hx : x^2 ≤ g*b) (hp : p^2*b ≤ s) :
    R*p*x ≤ η/2*g + 1/(2*η) * (R^2*s) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*η*b by positivity)
  have hq : 2*η*b * (1/(2*η) * (R^2*s)) = b * (R^2*s) := by field_simp
  rw [mul_add,hq]
  linarith only [sq_nonneg (η*x - R*p*b), mul_le_mul_of_nonneg_left hx (sq_nonneg η),
    mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg R) hb.le)]

theorem displacement (hA : 0 < slopeEnergy f') {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    |(m:ℝ) - bestCount f' n|^2 ≤ gap f' n m * (m*n : ℝ) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hM := bestCount_pos hA hn
  rw [sq_abs, gap_eq hA hn hm0]
  field_simp
  linarith only [mul_nonneg (sq_nonneg ((m:ℝ)-bestCount f' n)) hM.le]


private theorem rest_scale {A R D t : ℝ} {J m : ℕ} (hr : 1 ≤ R) (hd : D ≤ R*t) :
    rest A C J m D ≤ R * rest A C J m t := by
  have hs : D + √(C / J) ≤ R * (t + √(C / J)) := by
    linarith only [hd, mul_le_mul_of_nonneg_right hr (sqrt_nonneg (C / J))]
  unfold rest
  linarith only [mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ √(C / J) + J / m * √A), mul_le_mul_of_nonneg_left hs (sqrt_nonneg (C / m))]

/-- The linear displacement of the common slope correction is paid for
by part of the risk gap and a quadratic remainder. -/
theorem drift_gap (hA : 0 < slopeEnergy f') (hC : 0 ≤ C) (hc : 0 < c) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, ∀ R D : ℝ, 1 ≤ R →
      D ≤ R * (n:ℝ)^(-(1/8)+1/200:ℝ) →
      let M := bestCount f' n
      let J := Spline.cells c n
      2 * (rest (slopeEnergy f') C J m D * (m:ℝ)⁻¹ ^ 2) +
        √(slopeEnergy f') * (2 * (D + √(C / J))) *
          (|(m:ℝ) - M| * ((m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹)) ≤
      η/2 * gap f' n m + (2 + 1/(2*η)) * (R^2 * (n:ℝ)^(-(5/6):ℝ)) := by
  obtain ⟨Kr,h1⟩ := rest_ord (A := slopeEnergy f') (R := standard hc) hC
  obtain ⟨Ks,h2⟩ := sg_ord (A := slopeEnergy f') (R := standard hc) hC
  let a := ((slopeEnergy f'/6)^(1/3:ℝ))⁻¹
  let K := Ks * (1 * a^2 + 1^2 * a)
  filter_upwards [ords hA C hc, menu_ord,
    ord_small (Kr * 1^2) (a := -(19/100) + (-(1/3-1/100))*2) (b := -(5/6)) (by norm_num) one_pos,
    ord_small (K^2*(1*1)) (a := (-(12/100) + -(98/100))*2 + (1/3+1/100+1))
      (b := -(5/6)) (by norm_num) one_pos] with n O ho h3 h4 m hm R D hr hd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  obtain ⟨hm0,hmu,hmi⟩ := ho m hm
  let t := (n:ℝ)^(-(1/8)+1/200:ℝ)
  let s := (n:ℝ)^(-(5/6):ℝ)
  let M := bestCount f' n
  let J := Spline.cells c n
  let u := (m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹
  let p := √(slopeEnergy f') * (2*(t + √(C/J))) * u
  have ht : Spline.Ord n t 1 (-(1/8)+1/200) := ⟨by unfold t; positivity, by rw [one_mul]⟩
  have hrst := (h1 O hmi ht).mul hn (hmi.pow hn 2)
  push_cast at hrst
  have hr1 := h3 _ hrst
  rw [one_mul] at hr1
  have hr2 : rest (slopeEnergy f') C J m D * (m:ℝ)⁻¹^2 ≤ R^2*s := by
    calc
      _ ≤ R * rest (slopeEnergy f') C J m t * (m:ℝ)⁻¹^2 :=
        mul_le_mul_of_nonneg_right (rest_scale hr hd) (sq_nonneg _)
      _ ≤ R*s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr1 hr0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by unfold s; positivity)
  have ou : Spline.Ord n u (1*a^2 + 1^2*a) (-(98/100)) :=
    (hmi.mul hn (O.Mi.pow hn 2)).add hn1 ((hmi.pow hn 2).mul hn O.Mi) (by norm_num) (by norm_num)
  have on' : Spline.Ord n n 1 1 := ⟨hn.le, by simp⟩
  have op := (((h2 O ht).mul hn ou).pow hn 2).mul hn (hmu.mul hn on')
  push_cast at op
  have hp : p^2*(m*n:ℝ) ≤ s := by simpa only [one_mul,standard] using h4 _ op
  have hy := young_gap (R := R) he (by positivity : 0 < (m*n:ℝ))
    (displacement hA O.one hm0) hp
  have hs : D + √(C / J) ≤ R * (t + √(C / J)) := by
    change D ≤ R*t at hd
    linarith only [hd, mul_le_mul_of_nonneg_right hr (sqrt_nonneg (C / J))]
  have hmpos : 0 < M := O.Mpos
  have hu : 0 ≤ u := by unfold u; positivity
  have hv := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ √(slopeEnergy f') * (|(m:ℝ)-M| * u) by positivity)
  dsimp only
  unfold p u M J s at *
  linarith only [hr2,hy,hv]

end OracleCount.RegularSecond.Aggregate
