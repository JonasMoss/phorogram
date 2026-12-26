module

public import RegularSecond.LineFormula.FarXi
public import RegularSecond.LineFormula.Domain

/-! # The bounds for the pieces of a density on ℝ or [0,∞)

As in `Upper/Local.lean`, for the pieces on which the density has a slope. The other pieces of a
density on [0,∞) carry no mass, up to finitely many. -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open Upper
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {i : ℤ}

namespace LineFormula

theorem cost_nonneg_c (hw : WeakDensity f) (i : ℤ) : 0 ≤ cost f f' i :=
  add_nonneg (mul_nonneg (root_nonneg i) (pm_nonneg_weak hw i)) (energy_nonneg f f' i)

theorem size_sq_c (hw : WeakDensity f) (i : ℤ) : size f i ^ 2 = peak f i * pm f i :=
  sq_sqrt (mul_nonneg (peak_nonneg_weak hw i) (pm_nonneg_weak hw i))

theorem size_six_c (hw : WeakDensity f) (h3 : peak f i ^ 3 ≤ 8 * pm f i * energy f f' i) : lg i * size f i ^ 6 ≤ 8 * cost f f' i ^ 5 := by
  have hP := pm_nonneg_weak hw i
  have he := energy_nonneg f f' i
  have hr := root_nonneg i
  have h1 : root i * pm f i ≤ cost f f' i := le_add_of_nonneg_right he
  have h2 : energy f f' i ≤ cost f f' i := le_add_of_nonneg_left (by positivity)
  calc lg i * size f i ^ 6 = lg i * pm f i ^ 3 * peak f i ^ 3 := by
        rw [show size f i ^ 6 = (size f i ^ 2) ^ 3 by ring, size_sq_c hw]; ring
    _ ≤ lg i * pm f i ^ 3 * (8 * pm f i * energy f f' i) := by
        have := (lg_pos i).le
        gcongr
    _ = 8 * ((root i * pm f i) ^ 4 * energy f f' i) := by rw [mul_pow, root_pow]; ring
    _ ≤ 8 * (cost f f' i ^ 4 * cost f f' i) := by gcongr
    _ = _ := by ring

theorem size_large_c (hw : WeakDensity f) (h3 : peak f i ^ 3 ≤ 8 * pm f i * energy f f' i) (h : 1 ≤ size f i * lg i) :
    size f i ≤ 2 * cost f f' i := by
  have h1 := size_six_c hw h3
  have h2 := size_nonneg f i
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num)
    (by have := cost_nonneg_c (f' := f') hw i; positivity) ?_
  calc size f i ^ 5 ≤ size f i ^ 5 * (size f i * lg i) := le_mul_of_one_le_right (by positivity) h
    _ = lg i * size f i ^ 6 := by ring
    _ ≤ (2 * cost f f' i) ^ 5 := by
        have := pow_nonneg (cost_nonneg_c (f' := f') hw i) 5
        rw [mul_pow]; linarith

theorem one_le_large_c (hw : WeakDensity f) (h3 : peak f i ^ 3 ≤ 8 * pm f i * energy f f' i) (h : 1 ≤ size f i * lg i) :
    1 ≤ 2 * lg i * cost f f' i := by
  have := mul_le_mul_of_nonneg_right (size_large_c hw h3 h) (lg_pos i).le
  linarith

theorem size_small_c (hw : WeakDensity f) (h3 : peak f i ^ 3 ≤ 8 * pm f i * energy f f' i) (h : size f i * lg i ≤ 1) :
    lg i * (peak f i * pm f i) ≤ 2 * cost f f' i := by
  have h1 := size_six_c hw h3
  have h2 := size_nonneg f i
  have h4 := (lg_pos i).le
  rw [← size_sq_c hw]
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num)
    (by have := cost_nonneg_c (f' := f') hw i; positivity) ?_
  calc (lg i * size f i ^ 2) ^ 5 = lg i * size f i ^ 6 * (size f i * lg i) ^ 4 := by ring
    _ ≤ lg i * size f i ^ 6 * 1 := by gcongr; exact pow_le_one₀ (by positivity) h
    _ ≤ (2 * cost f f' i) ^ 5 := by
        have := pow_nonneg (cost_nonneg_c (f' := f') hw i) 5
        rw [mul_pow]; linarith

theorem peak_large_c (hw : WeakDensity f) (h3 : peak f i ^ 3 ≤ 8 * pm f i * energy f f' i) (h : 1 ≤ size f i * lg i) :
    peak f i ≤ 3 * root i * cost f f' i := by
  have hP := pm_nonneg_weak hw i
  have he := energy_nonneg f f' i
  have hc := cost_nonneg_c (f' := f') hw i
  have hr : 0 < root i := rpow_pos_of_pos (lg_pos i) _
  have h1 : root i * pm f i ≤ cost f f' i := le_add_of_nonneg_right he
  have h2 : energy f f' i ≤ cost f f' i := le_add_of_nonneg_left (by positivity)
  have h4 := one_le_large_c hw h3 h
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  refine le_of_mul_le_mul_left ?_ hr
  calc root i * peak f i ^ 3 ≤ root i * (8 * pm f i * energy f f' i) := by gcongr
    _ = 8 * ((root i * pm f i) * energy f f' i) := by ring
    _ ≤ 8 * (cost f f' i * cost f f' i) := by gcongr
    _ ≤ 8 * (cost f f' i * cost f f' i) * (2 * lg i * cost f f' i) :=
        le_mul_of_one_le_right (by positivity) h4
    _ ≤ root i * (3 * root i * cost f f' i) ^ 3 := by
        rw [← root_pow]
        have : 0 ≤ root i ^ 4 * cost f f' i ^ 3 := by positivity
        nlinarith

end LineFormula

namespace LineH1
open LineFormula

theorem slope_wide (hf : LineH1 Ω f f') (hi : Icc ((i:ℝ) - 1) (i + 2) ⊆ Ω) {x y : ℝ}
    (hx : x ∈ Icc ((i:ℝ) - 1) (i + 2)) (hy : y ∈ Icc ((i:ℝ) - 1) (i + 2)) :
    (f y - f x) ^ 2 ≤ |y - x| * ∫ u in wide i, f' u ^ 2 := by
  wlog hxy : x ≤ y generalizing x y
  · have := this hy hx (le_of_not_ge hxy)
    rwa [← neg_sub (f y), neg_sq, abs_sub_comm] at this
  rw [hf.ftc x (hi hx) y (hi hy), intervalIntegral.integral_of_le hxy, abs_of_nonneg (by linarith)]
  have := sq_setIntegral_le (S := Ioc x y) (μ := volume) measure_Ioc_lt_top.ne (hf.slope.restrict _)
  rw [Real.volume_real_Ioc_of_le hxy] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  exact setIntegral_mono_set hf.slope.integrable_sq.integrableOn (.of_forall fun _ => sq_nonneg _)
    (Ioc_subset_Ioc hx.1 hy.2).eventuallySubset

variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

theorem contOn : ContinuousOn f Ω := by
  intro x hx
  have h1 : ContinuousOn (fun y => f x + ∫ t in x..y, f' t) Ω :=
    (continuous_const.add
      (intervalIntegral.continuous_primitive (fun u v => hf.slope_int u v) x)).continuousOn
  exact (h1.congr fun y hy => by rw [← hf.ftc x hx y hy]; ring) x hx

/-- The bound for the peak of a piece inside Ω. -/
theorem peak_cube_dom (hi : Icc ((i:ℝ) - 1) (i + 2) ⊆ Ω) : peak f i ^ 3 ≤ 8 * pm f i * energy f f' i := by
  have hw := weak hΩ hf
  have hei : Integrable fun x => f x ^ 2 + f' x ^ 2 := hf.sq.integrable_sq.add hf.slope.integrable_sq
  have hP := pm_nonneg_weak hw i
  have he := energy_nonneg f f' i
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (i:ℝ) - 1 ≤ i + 2 by linarith)) ((contOn hΩ hf).mono hi)
  have hφ : peak f i = f x := le_antisymm
    (csSup_le ⟨_, mem_image_of_mem f hx⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)) (le_peak_weak hw hx)
  rw [hφ]
  rcases (hf.nonneg x).eq_or_lt with h0 | h0
  · have : 0 ≤ 8 * pm f i * energy f f' i := by positivity
    rw [← h0]; simpa using this
  set e := energy f f' i
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ 4 * t * e ≤ f x ^ 2 ∧
      (t = 1 ∨ 4 * t * e = f x ^ 2) := by
    rcases le_or_gt (4 * e) (f x ^ 2) with h | h
    · exact ⟨1, one_pos, le_rfl, by linarith, .inl rfl⟩
    · have he0 : 0 < e := by nlinarith [sq_nonneg (f x)]
      refine ⟨f x ^ 2 / (4 * e), by positivity, (div_le_one (by positivity)).mpr h.le, ?_, .inr ?_⟩
      · exact le_of_eq (by field_simp)
      · field_simp
  obtain ⟨l, hl, hl'⟩ : ∃ l, Ioc l (l + t) ⊆ wide i ∧ ∀ y ∈ Ioc l (l + t), |y - x| ≤ t := by
    rcases le_or_gt (x + t) (i + 2) with h | h
    · exact ⟨x, Ioc_subset_Ioc hx.1 h, fun y hy =>
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    · exact ⟨x - t, Ioc_subset_Ioc (by linarith) (by linarith [hx.2]), fun y hy =>
        abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hs : ∫ u in wide i, f' u ^ 2 ≤ e :=
    setIntegral_mono hf.slope.integrable_sq.integrableOn hei.integrableOn
      fun u => by simpa using sq_nonneg (f u)
  have low (y : ℝ) (hy : y ∈ Ioc l (l + t)) : f x / 2 ≤ f y := by
    have h1 := slope_wide hf hi hx (Ioc_subset_Icc_self (hl hy))
    have h2 : (f y - f x) ^ 2 ≤ t * e :=
      h1.trans (mul_le_mul (hl' y hy) hs (integral_nonneg fun _ => sq_nonneg _) ht0.le)
    have h3 : |f y - f x| ≤ f x / 2 := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    linarith [(abs_le.mp h3).1]
  have hv (c : ℝ) : ∫ _ in Ioc l (l + t), c = t * c := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring
  have b1 : t * (f x / 2) ≤ pm f i := by
    rw [← hv]
    exact (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      hf.integrable.integrableOn measurableSet_Ioc low).trans
      (setIntegral_mono_set hf.integrable.integrableOn (.of_forall hf.nonneg) hl.eventuallySubset)
  have b2 : t * (f x / 2) ^ 2 ≤ e := by
    rw [← hv]
    refine (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      hei.integrableOn measurableSet_Ioc fun y hy => ?_).trans
      (setIntegral_mono_set hei.integrableOn
        (.of_forall fun _ => by positivity) hl.eventuallySubset)
    have := low y hy
    have : (f x / 2) ^ 2 ≤ f y ^ 2 := by gcongr
    linarith [sq_nonneg (f' y)]
  rcases ht3 with rfl | h
  · have h1 : f x ≤ 2 * pm f i := by linarith
    have h2 : f x ^ 2 ≤ 4 * e := by linarith
    calc f x ^ 3 = f x * f x ^ 2 := by ring
      _ ≤ 2 * pm f i * (4 * e) := by gcongr
      _ = _ := by ring
  · calc f x ^ 3 = f x * (4 * t * e) := by rw [h]; ring
      _ = 8 * (t * (f x / 2)) * e := by ring
      _ ≤ _ := by gcongr

/-- **The log-moment makes the total cost finite.** -/
theorem summable_cost_dom (hm : LogMoment f (1/4)) : Summable (cost f f') := by
  have hw := weak hΩ hf
  refine .add ?_ (summable_wide (hf.sq.integrable_sq.add hf.slope.integrable_sq))
  have hi : Integrable fun x => 2 * f x + posLog |x| ^ (1/4 : ℝ) * f x :=
    (hf.integrable.const_mul 2).add hm
  refine .of_nonneg_of_le (fun i => mul_nonneg (root_nonneg i) (pm_nonneg_weak hw i)) (fun i => ?_)
    (summable_wide hi)
  rw [pm, ← integral_const_mul]
  refine setIntegral_mono_on (hf.integrable.integrableOn.const_mul _) hi.integrableOn
    (measurableSet_wide i) fun x hx => ?_
  have := mul_le_mul_of_nonneg_right (root_le hx) (hf.nonneg x)
  linarith

/-- **All pieces but finitely many are cheap.** -/
theorem cheap : ∃ N : Finset ℤ, ∀ i ∉ N, Cheap f (cost f f') i := by
  have hw := weak hΩ hf
  have good (i : ℤ) (hi : Icc ((i:ℝ) - 1) (i + 2) ⊆ Ω) : Cheap f (cost f f') i := by
    have h3 := peak_cube_dom hΩ hf hi
    refine ⟨le_add_of_nonneg_right (energy_nonneg f f' i), ?_⟩
    rcases le_total 1 (size f i * lg i) with h | h
    · exact .inl ⟨size_large_c hw h3 h, one_le_large_c hw h3 h, peak_large_c hw h3 h⟩
    · exact .inr (size_small_c hw h3 h)
  rcases hΩ with rfl | rfl
  · exact ⟨∅, fun i _ => good i (subset_univ _)⟩
  · refine ⟨Finset.Icc (-2) 0, fun i hi => ?_⟩
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · have h1 : (i:ℝ) + 2 < 0 := by exact_mod_cast (by omega : i + 2 < 0)
      have h2 : pm f i = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        (hf.outside x (by rw [mem_Ici, not_le]; linarith [hx.2])).1
      have h3 := cost_nonneg_c (f' := f') hw i
      exact ⟨by rw [h2, mul_zero]; exact h3, .inr (by rw [h2]; linarith)⟩
    · exact good i fun x hx => mem_Ici.mpr (by
        have h1 : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
        linarith [hx.1])

end LineH1
end OracleCount.RegularSecond
