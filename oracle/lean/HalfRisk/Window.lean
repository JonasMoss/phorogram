module

public import HalfRisk.Extend
public import HalfRisk.Couple
public import LineRisk.WindowLine

/-! # Short bins in [0,∞)

`half_window`: one variable bounds the loss of every bin of length between w and 3w in a window
[a,a+3w] with a ≥ 0. `half_tail` adds these bounds over a sequence of windows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open LineRisk SharpRisk
variable {f F φ : ℝ → ℝ} {a b o W : ℝ} {n : ℕ}

theorem half_prob (h : HalfH1 f) : IsProbabilityMeasure (tailLaw (cut f)) := h.density.prob

/-! ### Laws that agree on an interval -/

theorem law_agree (ha : 0 ≤ a) (hF : ∀ x ∈ Icc a b, F x = ext f x) {E : Set ℝ}
    (hE : MeasurableSet E) (hab : E ⊆ Icc a b) : tailLaw (cut f) E = tailLaw F E := by
  rw [tailLaw, tailLaw, withDensity_apply _ hE, withDensity_apply _ hE]
  refine setLIntegral_congr_fun hE fun x hx => ?_
  have h1 := ha.trans (hab hx).1
  simp only [hF x (hab hx), cut_eq h1, ext_eq h1]

theorem agree_line (ha : 0 ≤ a) (hF : ∀ x ∈ Icc a b, F x = ext f x) :
    Agree (tailLaw (cut f)) (tailLaw F) 0 1 a b := fun E hE => by
  have h1 : (fun x : ℝ => (x-0)/1) ⁻¹' E = E := by simp
  rw [h1, zero_add, zero_add, one_mul, one_mul]
  exact law_agree ha hF (measurableSet_Ico.inter hE)
    (inter_subset_left.trans Ico_subset_Icc_self)

theorem agree_unit (h : LineH1 F) (hW : 0 < W) (h0 : 0 ≤ o+W*(1/8))
    (hF : ∀ x ∈ Icc (o+W*(1/8)) (o+W*(7/8)), F x = ext f x)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*F (o+W*y)) :
    Agree (tailLaw (cut f)) (densLaw φ) o W (1/8) (7/8) := fun E hE => by
  have h1 : Measurable fun x : ℝ => (x-o)/W := by fun_prop
  rw [law_agree h0 hF (measurableSet_Ico.inter (h1 hE))
    (inter_subset_left.trans Ico_subset_Icc_self)]
  exact law_window h hW hφ hE

/-- The loss of a bin depends only on the density in the bin and on the count. -/
theorem binLoss_agree (ha : 0 ≤ a) (hF : ∀ x ∈ Icc a b, F x = ext f x) {X Y : Fin n → ℝ} {l r : ℝ}
    (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) (hm : sampleMass Y l r = sampleMass X l r) :
    binLossOf (cut f) X l r = binLossOf F Y l r := by
  rw [binLossOf, binLossOf, sampleHeight, sampleHeight, hm]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hlr] at hx
  have h1 : 0 ≤ x := ha.trans (hl.trans hx.1)
  simp only [cut_eq h1, hF x ⟨hl.trans hx.1, hx.2.trans hr⟩, ext_eq h1]

/-! ### One window -/

/-- Short intervals have small mass, uniformly in the position. -/
theorem half_mass_small (h : HalfH1 f) : ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w, 0 < w → w ≤ w₀ →
    ∀ a, ∫ x in a-3*w..a+3*w+3*w, ext f x ≤ 1/2 := by
  have hf0 := h.nonneg 0 le_rfl
  set S := ∫ x, cut f x ^ 2
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  refine ⟨1/(144*(f 0 + S + 1)), by positivity, fun w hw hw1 a => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hw1
  have hi : IntervalIntegrable (cut f) volume (a-3*w) (a+3*w+3*w) :=
    h.density.integrable.intervalIntegrable
  have h1 : ∫ x in a-3*w..a+3*w+3*w, ext f x ≤ ∫ x in a-3*w..a+3*w+3*w, (f 0 + cut f x) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((ext_cont h).intervalIntegrable _ _) (intervalIntegrable_const.add hi) fun x _ => ?_
    rcases le_or_gt 0 x with hx | hx
    · rw [ext_eq hx, cut_eq hx]; linarith
    · rw [ext, max_eq_left hx.le, cut_neg hx, add_zero]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul] at h1
  have h2 := integral_cauchy (show a-3*w < a+3*w+3*w by linarith) hi
    h.density.sq.intervalIntegrable
  have h3 : ∫ x in a-3*w..a+3*w+3*w, cut f x ^ 2 ≤ S := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral h.density.sq (ae_of_all _ fun _ => sq_nonneg _)
  set v := ∫ x in a-3*w..a+3*w+3*w, cut f x
  have h4 : v^2 ≤ (1/4)^2 := by
    refine h2.trans ?_
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a+3*w+3*w-(a-3*w) by linarith)
    have h6 : 0 ≤ w*f 0 := by positivity
    refine h5.trans ?_
    linarith
  have h5 := (le_abs_self v).trans (abs_le_of_sq_le_sq h4 (by norm_num))
  have h6 : 0 ≤ w*S := by positivity
  linarith

theorem half_window : ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, HalfH1 f → ∀ n : ℕ, 2 ≤ n →
    ∀ a w : ℝ, 0 ≤ a → 0 < w → ∫ x in a-3*w..a+3*w+3*w, ext f x ≤ 1/2 →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (sampleLaw n (tailLaw (cut f))) ∧
      (∫ X, Z X ∂sampleLaw n (tailLaw (cut f))) ≤ 9*w^2*(∫ x in a..a+3*w, slope f x ^ 2) +
        A*(∫ x in a..a+3*w, cut f x)/(n*w) ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)), ∀ l r, a ≤ l → l + w ≤ r → r ≤ a+3*w →
        binLossOf (cut f) X l r ≤ Z X := by
  obtain ⟨A, hA, hw1⟩ := line_window
  refine ⟨A, hA, fun {f} h n hn a w ha hw hm => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3w : 0 < 3*w := by positivity
  obtain ⟨F, hFH, hF⟩ := exists_line h (show a ≤ a+3*w by linarith) h3w
    (hm.trans (by norm_num))
  have := half_prob h
  have := hFH.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw F)) := by unfold sampleLaw; infer_instance
  have hIcc : uIcc a (a+3*w) = Icc a (a+3*w) := uIcc_of_le (by linarith)
  have e1 : ∫ x in a..a+3*w, F x = ∫ x in a..a+3*w, cut f x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [hIcc] at hx
      simp only [hF x hx, cut_eq (ha.trans hx.1), ext_eq (ha.trans hx.1)]
  have e2 : ∫ x in a..a+3*w, deriv F x ^ 2 = ∫ x in a..a+3*w, slope f x ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [deriv_agree ha hF hx, slope, indicator_of_mem (mem_Ioi.mpr (ha.trans_lt hx.1))]
  have hmF : ∫ x in a..a+3*w, F x ≤ 1/2 := by
    rw [intervalIntegral.integral_congr (g := ext f) fun x hx => hF x (hIcc ▸ hx)]
    exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall (ext_nonneg h)) ((ext_cont h).intervalIntegrable _ _)).trans hm
  obtain ⟨Z, hZi, hZe, hZ⟩ := hw1 hFH n hn a (3*w) h3w hmF
  set E := ∫ x in a..a+3*w, slope f x ^ 2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  obtain ⟨Q, _, Φ, hΦ, hc⟩ := exists_move one_pos (agree_line ha hF) n
  have hGi : Integrable (fun X => 9*w^2*E + Z X/w) (sampleLaw n (tailLaw F)) :=
    (integrable_const _).add (hZi.div_const w)
  obtain ⟨H, hHi, hHe, hH⟩ := couple_avg hΦ hGi
  refine ⟨H, hHi, ?_, ?_⟩
  · rw [hHe]
    change ∫ X, (9*w^2*E + Z X/w) ∂sampleLaw n (tailLaw F) ≤ _
    rw [integral_add (integrable_const _) (hZi.div_const w), integral_const, probReal_univ,
      one_smul, integral_div]
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ hw]
    rw [e1] at hZe
    exact hZe.trans_eq (by field_simp)
  · filter_upwards [hH, couple_ae hΦ hZ] with X h1 h2 l r hl hlr hr
    refine h1 _ ?_
    filter_upwards [h2, hc] with V h3 h4
    have hlt : l < r := by linarith
    have h5 := h4 X l r hl hr
    rw [zero_add, zero_add, one_mul, one_mul] at h5
    rw [binLoss_agree ha hF hl hlt.le hr h5]
    refine (line_bin_le hFH _ hlt).trans (add_le_add ?_ ?_)
    · have h7 : ∫ x in l..r, deriv F x ^ 2 ≤ E := by
        rw [← e2]
        exact intervalIntegral.integral_mono_interval hl hlt.le hr
          (Eventually.of_forall fun _ => sq_nonneg _) (lineH1_sq hFH _ _)
      have h8 : (r-l)^2 ≤ 9*w^2 := by nlinarith
      exact mul_le_mul h8 h7 (intervalIntegral.integral_nonneg_of_forall hlt.le
        fun _ => sq_nonneg _) (by positivity)
    · have h9 := h3 l r hl hlt.le hr
      exact div_le_div₀ ((sq_nonneg _).trans h9) h9 hw (by linarith)

/-- **Many windows.** One variable bounds the sum of the losses of all chains with one bin in each
window and bins of length at least w. -/
theorem half_tail : ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, HalfH1 f → ∀ n : ℕ, 2 ≤ n →
    ∀ (a : ℕ → ℝ) (w e p : ℝ), 0 < w → 0 ≤ e → 0 ≤ p → (∀ i, 0 ≤ a i) →
    (∀ i, ∫ x in a i-3*w..a i+3*w+3*w, ext f x ≤ 1/2) →
    (∀ m, ∑ i ∈ Finset.range m, ∫ x in a i..a i+3*w, cut f x ≤ p) →
    (∀ m, ∑ i ∈ Finset.range m, ∫ x in a i..a i+3*w, slope f x ^ 2 ≤ e) →
    ∃ T : (Fin n → ℝ) → ℝ, Integrable T (sampleLaw n (tailLaw (cut f))) ∧
      (∫ X, T X ∂sampleLaw n (tailLaw (cut f))) ≤ 9*w^2*e + A*p/(n*w) ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)), ∀ l r : ℕ → ℝ,
        (∀ i, a i ≤ l i ∧ l i + w ≤ r i ∧ r i ≤ a i+3*w) →
          ∀ m, ∑ i ∈ Finset.range m, binLossOf (cut f) X (l i) (r i) ≤ T X := by
  obtain ⟨A, hA, hw1⟩ := half_window
  refine ⟨A, hA, fun {f} h n hn a w e p hw he hp h0 h1 h2 h3 => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  choose Z hZi hZe hZ using fun i => hw1 h n hn (a i) w (h0 i) hw (h1 i)
  have hZ0 (i : ℕ) : ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)), 0 ≤ Z i X := by
    filter_upwards [hZ i] with X hX
    exact (binLossOf_nonneg (by linarith)).trans (hX (a i) (a i+w) le_rfl le_rfl (by linarith))
  obtain ⟨T, hTi, hTe, hT⟩ := exists_sum_bound hZi hZ0 (c := 9*w^2*e + A*p/(n*w))
    (by positivity) fun m => by
      refine (Finset.sum_le_sum fun i _ => hZe i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
      have h4 := h2 m
      have h5 := h3 m
      gcongr
  refine ⟨T, hTi, hTe, ?_⟩
  filter_upwards [hT, ae_all_iff.mpr hZ] with X h4 h5 l r hlr m
  exact (Finset.sum_le_sum fun i _ => h5 i _ _ (hlr i).1 (hlr i).2.1 (hlr i).2.2).trans (h4 m)

end OracleCount.HalfRisk
