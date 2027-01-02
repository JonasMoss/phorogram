module

public import RegularSecond.LineFormula.Cheap

/-! # Summable costs of the far pieces in the two log-moment cases -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Far
open Upper

variable {Ω : Set ℝ} {f v : ℝ → ℝ} {θ L s u : ℝ} {i : ℤ}

def factor (θ L : ℝ) : ℝ := if θ = 2 then √L else 1
def toll (f v : ℝ → ℝ) (θ : ℝ) (i : ℤ) : ℝ :=
  energy f v i + pm f i + (300 * lg i)^θ * pm f i

theorem factor_pos (θ : ℝ) (hL : 1 ≤ L) : 0 < factor θ L := by
  have h : 0 < L := by linarith
  unfold factor
  split <;> positivity

theorem factor_sq (θ : ℝ) (hL : 1 ≤ L) : factor θ L ^ 2 ≤ L := by
  unfold factor
  split
  · exact (sq_sqrt (by linarith)).le
  · simpa

theorem pm_le_toll (hw : WeakDensity f) (v : ℝ → ℝ) (θ : ℝ) (i : ℤ) :
    pm f i ≤ toll f v θ i := by
  have hp := pm_nonneg_weak hw i
  have hl := lg_pos i
  exact (le_add_of_nonneg_left (energy_nonneg f v i)).trans (le_add_of_nonneg_right (by positivity))

theorem toll_nonneg (hw : WeakDensity f) (v : ℝ → ℝ) (θ : ℝ) (i : ℤ) : 0 ≤ toll f v θ i :=
  (pm_nonneg_weak hw i).trans (pm_le_toll hw v θ i)

theorem term_le (hw : WeakDensity f) (v : ℝ → ℝ) (θ : ℝ) (i : ℤ) :
    (300 * lg i)^θ * pm f i ≤ toll f v θ i :=
  le_add_of_nonneg_left (add_nonneg (energy_nonneg _ _ _) (pm_nonneg_weak hw _))

theorem lg_on_wide {x : ℝ} (hx : x ∈ wide i) : lg i ≤ 5 * max 1 (posLog |x|) := by
  have h1 : |(i:ℝ)| ≤ |x| + 2 := by
    have h2 : |(i:ℝ) - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith [abs_sub_abs_le_abs_sub (i:ℝ) x]
  have h2 : lg i ≤ 2 + posLog |x| := by
    have h3 : |(i:ℝ)| + 2 ≤ 5 * max 1 |x| := by
      have := le_max_left 1 |x|; have := le_max_right 1 |x|; linarith
    have h4 : log 5 ≤ 2 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := exp_one_gt_d9
      rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith
    calc lg i ≤ log (5 * max 1 |x|) := log_le_log (by positivity) h3
      _ = log 5 + posLog |x| := by
        rw [log_mul (by norm_num) (by positivity), posLog_eq_log_max_one (abs_nonneg x)]
      _ ≤ _ := by linarith
  have h3 : 0 ≤ posLog |x| := posLog_nonneg
  linarith [le_max_left 1 (posLog |x|),le_max_right 1 (posLog |x|)]

theorem summable_toll (hf : LineH1 Ω f v) (hθ : 0 ≤ θ) (hm : LogMoment f θ) :
    Summable (toll f v θ) := by
  have he := summable_wide (hf.sq.integrable_sq.add hf.slope.integrable_sq)
  refine (he.add (summable_wide hf.integrable)).add ?_
  have hg : Integrable (fun x => 1500^θ * (f x + posLog |x| ^ θ * f x)) :=
    (hf.integrable.add hm).const_mul _
  refine .of_nonneg_of_le (fun i => by
    have := lg_pos i
    exact mul_nonneg (by positivity) (integral_nonneg hf.nonneg)) (fun i => ?_) (summable_wide hg)
  rw [pm,← integral_const_mul]
  refine setIntegral_mono_on (hf.integrable.integrableOn.const_mul _) hg.integrableOn
    (measurableSet_wide i) fun x hx => ?_
  have h1 : 300 * lg i ≤ 1500 * max 1 (posLog |x|) := by linarith [lg_on_wide hx]
  have h2 := rpow_le_rpow (mul_nonneg (by norm_num) (lg_pos i).le) h1 hθ
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 1500) (zero_le_one.trans (le_max_left _ _))] at h2
  have h3 : max 1 (posLog |x|) ^ θ ≤ 1 + posLog |x| ^ θ := by
    rcases le_total 1 (posLog |x|) with h | h
    · rw [max_eq_right h];linarith
    · rw [max_eq_left h,one_rpow];exact le_add_of_nonneg_right (rpow_nonneg posLog_nonneg _)
  calc _ ≤ 1500^θ * (1 + posLog |x| ^ θ) * f x :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (hf.nonneg x)
    _ = _ := by ring

theorem cube_away (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hi : i ∉ Finset.Icc (-2) 0) :
    peak f i ^ 3 ≤ 8 * pm f i * energy f v i ∨ pm f i = 0 := by
  rcases hΩ with rfl | rfl
  · exact .inl (LineH1.peak_cube_dom (by simp [lineDomains]) hf (subset_univ _))
  rw [Finset.mem_Icc,not_and_or,not_le,not_le] at hi
  rcases hi with hi | hi
  · have h1 : (i:ℝ) + 2 < 0 := by exact_mod_cast (by omega : i + 2 < 0)
    exact .inr (setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      (hf.outside x (by rw [mem_Ici,not_le];linarith [hx.2])).1)
  · refine .inl (LineH1.peak_cube_dom (by simp [lineDomains]) hf ?_)
    intro x hx
    have h1 : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
    exact mem_Ici.mpr (by linarith [hx.1])

theorem factor_bound (hθ : θ = 3/4 ∨ θ = 2) (hL : 1 ≤ L) (hs : L ≤ s) (hi : s ≤ 300 * lg i) :
    s^3 * factor θ L ^ 6 ≤ ((300 * lg i)^θ)^4 := by
  have h1 := lg_pos i
  have h2 : 1 ≤ 300 * lg i := hL.trans (hs.trans hi)
  rw [← rpow_natCast ((300 * lg i)^θ),← rpow_mul (by positivity)]
  rcases hθ with rfl | rfl
  · norm_num [factor]
    exact pow_le_pow_left₀ (by linarith) hi _
  · rw [factor,ite_eq_left rfl,show √L ^ 6 = (√L ^ 2)^3 by ring,sq_sqrt (by linarith)]
    norm_num
    calc _ ≤ (300 * lg i)^3 * (300 * lg i)^3 := by gcongr <;> linarith
      _ ≤ _ := by rw [← pow_add];exact pow_le_pow_right₀ h2 (by norm_num)

theorem main_bound (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hθ : θ = 3/4 ∨ θ = 2)
    (hL : 1 ≤ L) (hs : L ≤ s) (hi : s ≤ 300 * lg i) (hi' : i ∉ Finset.Icc (-2) 0) :
    (s * (peak f i * pm f i) * factor θ L ^ 2)^3 ≤ 8 * toll f v θ i ^ 5 := by
  have hw := LineH1.weak hΩ hf
  have hp := pm_nonneg_weak hw i
  have he := energy_nonneg f v i
  have hl := lg_pos i
  have ht := toll_nonneg hw v θ i
  have hr := factor_pos θ hL
  have hs0 : 0 < s := by linarith
  rcases cube_away hΩ hf hi' with hc | hc
  · have hE : energy f v i ≤ toll f v θ i :=
      (le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (by positivity))
    calc _ = s^3 * factor θ L ^ 6 * (peak f i ^ 3 * pm f i ^ 3) := by ring
      _ ≤ ((300 * lg i)^θ)^4 * (8 * pm f i * energy f v i * pm f i ^ 3) := by
        have := peak_nonneg_weak hw i
        gcongr
        exact factor_bound hθ hL hs hi
      _ = 8 * ((300 * lg i)^θ * pm f i)^4 * energy f v i := by ring
      _ ≤ 8 * toll f v θ i ^ 4 * toll f v θ i := by gcongr;exact term_le hw _ _ _
      _ = _ := by ring
  · rw [hc,mul_zero,mul_zero,zero_mul,zero_pow (by decide)]
    positivity

theorem outer (hw : WeakDensity f) (v : ℝ → ℝ) (hθ : θ = 3/4 ∨ θ = 2)
    (hL : 1 ≤ L) (hu : L ≤ u) (hi : u^2 ≤ lg i) : u * factor θ L * pm f i ≤ toll f v θ i := by
  have h1 : 1 ≤ u := hL.trans hu
  have h2 : 0 < u := by linarith
  have h3 : 1 ≤ u^2 := one_le_pow₀ h1
  have h4 := lg_pos i
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pm_nonneg_weak hw i)) (term_le hw v θ i)
  have hr := factor_pos θ hL
  calc _ ≤ u * √u := by gcongr;exact le_sqrt_of_sq_le ((factor_sq θ hL).trans hu)
    _ = (u^2)^(3/4:ℝ) := by
      rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul h2.le]
      rw [mul_comm,← rpow_add_one h2.ne']
      norm_num
    _ ≤ (300 * lg i) ^ θ := by
      refine (rpow_le_rpow (sq_nonneg _) (show u^2 ≤ 300 * lg i by linarith)
        (by norm_num : (0:ℝ) ≤ 3/4)).trans (rpow_le_rpow_of_exponent_le (by linarith) ?_)
      rcases hθ with h | h <;> linarith

end OracleCount.RegularSecond.Continuous.Far
