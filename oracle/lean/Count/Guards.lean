module

public import Count.ZoneMax

/-! A linear bound on all path increments from a specified point. We
intersect the maximal events over intervals with linearly growing radii. -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

private theorem guard_prob {P : Measure Batch} [IsProbabilityMeasure P] {E : ℕ → Set Batch}
    (hm : MeasurableSet (⋂ k, E k))
    (hp : ∀ k : ℕ, P.real (E k)ᶜ ≤ 2 * exp (-((k:ℝ)+4))) :
    1/2 ≤ P.real (⋂ k, E k) := by
  have he : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  have he4 : exp (-4) ≤ (1/16:ℝ) := by
    rw [show (-4:ℝ) = (4:ℕ)*(-1:ℝ) by norm_num, exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le he 4).trans (by norm_num)
  have hd (k : ℕ) : P.real (E k)ᶜ ≤ 1/8 * (1/2:ℝ)^k := by
    refine (hp k).trans ?_
    rw [neg_add, add_comm (-(k:ℝ)), exp_add, ← mul_neg_one (k:ℝ), exp_natCast_mul, ← mul_assoc]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (exp_pos _).le he _) (by positivity)
      (by positivity)
  have hbad : P.real (⋂ k, E k)ᶜ ≤ 1/4 := by
    rw [compl_iInter, measureReal_def]
    have hs := (hasSum_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_left (1/8)
    have ht : ∑' k : ℕ, 1/8 * (1/2:ℝ)^k = 1/4 := by rw [hs.tsum_eq]; norm_num
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [← ht, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun k =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mpr (hd k))
  rw [measureReal_compl hm, probReal_univ] at hbad
  linarith

private theorem guard_radius {n : ℕ} {T a b z x : ℝ}
    (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hz : z ∈ Icc a b) (hx : 0 < x) :
    ∃ E : Set Batch, MeasurableSet[regionField (zone T a b)] E ∧
      (batchLaw n).real Eᶜ ≤ 2*exp (-x) ∧
      ∀ w ∈ E, ∀ t ∈ Icc a b, |t-z| ≤ 64*x →
        |batchZ n T w t - batchZ n T w z| ≤ 64*x := by
  let l := max a (z-64*x)
  let r := min b (z+64*x)
  have ht := zero_lt_one.trans_le hT
  have hal : a ≤ l := le_max_left _ _
  have hrb : r ≤ b := min_le_left _ _
  have hlr : l < r := by
    unfold l r
    exact max_lt (lt_min hab (by linarith [hz.1])) (lt_min (by linarith [hz.2]) (by linarith))
  obtain ⟨E,hm,hp,hall⟩ := zone_max ht hn (ha.trans hal) hlr (hrb.trans hb) hx
  have hsub : zone T l r ⊆ zone T a b := Ioc_subset_Ioc
    (div_le_div_of_nonneg_right hal ht.le) (div_le_div_of_nonneg_right hrb ht.le)
  refine ⟨E, region_mono measurableSet_Ioc measurableSet_Ioc hsub _ hm, hp, ?_⟩
  intro w hw t hmt hd
  have hzt : z ∈ Icc l r := ⟨max_le hz.1 (by linarith), le_min hz.2 (by linarith)⟩
  have htt : t ∈ Icc l r := ⟨max_le hmt.1 (by linarith [(abs_le.mp hd).1]),
    le_min hmt.2 (by linarith [(abs_le.mp hd).2])⟩
  have hwidth : r-l ≤ 128*x := by
    linarith [show z-64*x ≤ l from le_max_right _ _, show r ≤ z+64*x from min_le_right _ _]
  have hs : √(2*(r-l)*x) ≤ 16*x := by
    rw [← sqrt_sq (by positivity : 0 ≤ 16*x)]
    exact sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hwidth hx.le])
  have hd' : 1/T ≤ 1 := (div_le_one ht).mpr hT
  refine (abs_sub_le _ (batchZ n T w l) _).trans ?_
  rw [abs_sub_comm _ (batchZ n T w z)]
  linarith only [hs, hx, mul_le_mul_of_nonneg_right hd' hx.le, hall w hw t htt, hall w hw z hzt]

theorem zone_guard :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T a b z : ℝ), 1 ≤ T → (n:ℝ) = T^3 →
      0 ≤ a → a < b → b ≤ T → z ∈ Icc a b →
    ∃ E : Set Batch, MeasurableSet[regionField (zone T a b)] E ∧
      1/2 ≤ (batchLaw n).real E ∧ ∀ w ∈ E, ∀ t ∈ Icc a b,
        |batchZ n T w t - batchZ n T w z| ≤ A + |t-z| := by
  refine ⟨256, by norm_num, ?_⟩
  intro n T a b z hT hn ha hab hb hz
  choose E hm hp hs using fun k : ℕ =>
    guard_radius hT hn ha hab hb hz (by positivity : 0 < (k:ℝ)+4)
  have hm' : MeasurableSet[regionField (zone T a b)] (⋂ k, E k) := by
    let _ : MeasurableSpace Batch := regionField (zone T a b)
    exact MeasurableSet.iInter hm
  refine ⟨_, hm', guard_prob (region_le measurableSet_Ioc _ hm') hp, ?_⟩
  intro w hw t ht
  let k := ⌊|t-z|/64⌋₊
  have hlo : (k:ℝ) ≤ |t-z|/64 := Nat.floor_le (by positivity)
  have hhi : |t-z|/64 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  exact (hs k w (mem_iInter.mp hw k) t ht (by linarith)).trans (by linarith)

end OracleCount
