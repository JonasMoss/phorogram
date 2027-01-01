import PrunedTree.GoodHaar

/-! # Step functions near a density of the class

`gap a b` is |a - b| as an extended number. `near_step`: on each dyadic interval of level i there is a value of f that
is close to f in L^p on average over the intervals. It comes from the mean of the gaps over pairs of points. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.PrunedTree.Good
open ClassRisk

variable {f : ℝ → ℝ} {α p L : ℝ}

def gap (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal |a - b|

theorem gap_comm (a b : ℝ) : gap a b = gap b a := by rw [gap, abs_sub_comm]; rfl

theorem gap_tri (a b c : ℝ) : gap a c ≤ gap a b + gap b c := by
  rw [gap, gap, gap, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le a b c)

theorem gap_rpow (hp : 0 < p) (a b : ℝ) : gap a b ^ p = ENNReal.ofReal (|a - b|^p) :=
  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le

theorem gap_meas {Ω : Type*} [MeasurableSpace Ω] {g h : Ω → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => gap (g x) (h x) := (hg.sub hh).norm.ennreal_ofReal

/-- The gap of two values in (0,1], and 0 elsewhere. -/
def pairGap (f : ℝ → ℝ) (p : ℝ) (x y : ℝ) : ℝ≥0∞ :=
  (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1).indicator (fun z => gap (f z.1) (f z.2) ^ p) (x, y)

theorem pairGap_meas (hf : Measurable f) : Measurable fun z : ℝ × ℝ => pairGap f p z.1 z.2 :=
  ((gap_meas (hf.comp measurable_fst) (hf.comp measurable_snd)).pow_const p).indicator
    (measurableSet_Ioc.prod measurableSet_Ioc)

theorem pairGap_comm (x y : ℝ) : pairGap f p x y = pairGap f p y x := by
  by_cases h : x ∈ Ioc (0:ℝ) 1 ∧ y ∈ Ioc (0:ℝ) 1
  · rw [pairGap, pairGap, indicator_of_mem (by exact h), indicator_of_mem (by exact h.symm), gap_comm]
  · rw [pairGap, pairGap, indicator_of_notMem (by exact h), indicator_of_notMem (by exact fun g => h g.symm)]

theorem shift_pos (hp : 0 < p) (hf : InClass α p L f) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    ∫⁻ y, pairGap f p (y+h) y ≤ ENNReal.ofReal ((L*h^α)^p) := by
  refine le_trans ?_ (hf.steps h hh)
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun y => ?_
  by_cases hy : y+h ∈ Ioc (0:ℝ) 1 ∧ y ∈ Ioc (0:ℝ) 1
  · rw [pairGap, indicator_of_mem (by exact hy), indicator_of_mem
      (show y ∈ Icc 0 (1-h) from ⟨hy.2.1.le, by linarith [hy.1.2]⟩), gap_rpow hp]
  · rw [pairGap, indicator_of_notMem (by exact hy)]; exact zero_le

theorem shift_le (hα : 0 < α) (hp : 0 < p) (hL : 0 < L) (hf : InClass α p L f) {h l : ℝ} (h0 : h ≠ 0)
    (hl : |h| < l) (hl1 : l ≤ 1) : ∫⁻ y, pairGap f p (y+h) y ≤ ENNReal.ofReal ((L*l^α)^p) := by
  have hh : 0 < |h| := abs_pos.mpr h0
  have a1 : ∫⁻ y, pairGap f p (y+h) y ≤ ENNReal.ofReal ((L*|h|^α)^p) := by
    rcases lt_or_gt_of_ne h0 with hn | hn
    · rw [← lintegral_add_right_eq_self _ (-h)]
      simp only [neg_add_cancel_right]
      rw [abs_of_neg hn]
      exact (lintegral_congr fun y => pairGap_comm _ _).trans_le
        (shift_pos hp hf ⟨by linarith, by rw [abs_of_neg hn] at hl; linarith⟩)
    · rw [abs_of_pos hn]
      exact shift_pos hp hf ⟨hn, by rw [abs_of_pos hn] at hl; linarith⟩
  refine a1.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

/-- The gaps of the pairs of points in the same interval. -/
theorem pairs_le (hα : 0 < α) (hp : 0 < p) (hL : 0 < L) (hf : InClass α p L f) (i : ℕ) :
    ∑ k ∈ Finset.range (2^i), ∫⁻ y in cell (i,k), ∫⁻ x in cell (i,k), gap (f x) (f y) ^ p ≤
      ENNReal.ofReal (2*(1/2^i)) * ENNReal.ofReal ((L*(1/2^i)^α)^p) := by
  have h2 : (0:ℝ) < 2^i := by positivity
  set l : ℝ := 1/2^i with hl
  have hl1 : l ≤ 1 := (div_le_one h2).mpr (one_le_pow₀ (by norm_num))
  have hm : Measurable fun z : ℝ × ℝ => pairGap f p (z.1+z.2) z.1 :=
    (pairGap_meas hf.meas).comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)
  have a1 : ∀ k ∈ Finset.range (2^i), ∫⁻ y in cell (i,k), ∫⁻ x in cell (i,k), gap (f x) (f y) ^ p ≤
      ∫⁻ y in cell (i,k), ∫⁻ h in Ioo (-l) l, pairGap f p (y+h) y := fun k hk => by
    refine setLIntegral_mono' (cell_meas _) fun y hy => ?_
    have hk' := Finset.mem_range.mp hk
    rw [← lintegral_indicator (cell_meas _), ← lintegral_indicator measurableSet_Ioo, ← lintegral_add_left_eq_self _ y]
    refine lintegral_mono fun h => ?_
    by_cases hx : y+h ∈ cell (i,k)
    · have e : ((k:ℝ)+1)/2^i = k/2^i + l := by rw [hl]; ring
      have hx2 := hx.2
      have hy2 := hy.2
      rw [e] at hx2 hy2
      rw [indicator_of_mem hx, indicator_of_mem
        (show h ∈ Ioo (-l) l from ⟨by linarith [hx.1], by linarith [hy.1]⟩), pairGap,
        indicator_of_mem (by exact ⟨cell_sub hk' hx, cell_sub hk' hy⟩)]
    · rw [indicator_of_notMem hx]; exact zero_le
  calc _ ≤ ∑ k ∈ Finset.range (2^i), ∫⁻ y in cell (i,k), ∫⁻ h in Ioo (-l) l, pairGap f p (y+h) y := Finset.sum_le_sum a1
    _ = ∫⁻ y in Ioc 0 1, ∫⁻ h in Ioo (-l) l, pairGap f p (y+h) y := (lintegral_cells _ i).symm
    _ ≤ ∫⁻ y, ∫⁻ h in Ioo (-l) l, pairGap f p (y+h) y := setLIntegral_le_lintegral _ _
    _ = ∫⁻ h in Ioo (-l) l, ∫⁻ y, pairGap f p (y+h) y := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ h in Ioo (-l) l, ENNReal.ofReal ((L*l^α)^p) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ))] with h hh h0
        exact shift_le hα hp hL hf h0 (abs_lt.mpr hh) hl1
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 2; ring

/-- **A step function near f.** -/
theorem near_step (hα : 0 < α) (hp : 0 < p) (hL : 0 < L) (hf : InClass α p L f) (i : ℕ) :
    ∃ s : ℕ → ℝ, ∑ k ∈ Finset.range (2^i), ∫⁻ x in cell (i,k), gap (f x) (s k) ^ p ≤
      2 * ENNReal.ofReal ((L*(1/2^i)^α)^p) := by
  have h2 : (0:ℝ) < 2^i := by positivity
  have hv : ∀ k, volume (cell (i,k)) ≠ 0 := fun k => by
    rw [cell_vol]; simp
  have hm : Measurable fun z : ℝ × ℝ => gap (f z.2) (f z.1) ^ p :=
    (gap_meas (hf.meas.comp measurable_snd) (hf.meas.comp measurable_fst)).pow_const p
  have h3 : ∀ k, ∃ y ∈ cell (i,k), ∫⁻ x in cell (i,k), gap (f x) (f y) ^ p ≤
      ⨍⁻ y in cell (i,k), ∫⁻ x in cell (i,k), gap (f x) (f y) ^ p ∂volume := fun k =>
    exists_le_setLAverage (hv k) (by rw [cell_vol]; exact ENNReal.ofReal_ne_top) hm.lintegral_prod_right'.aemeasurable
  choose y _ hy using h3
  refine ⟨fun k => f (y k), ?_⟩
  calc _ ≤ ∑ k ∈ Finset.range (2^i), ENNReal.ofReal (2^i) *
          ∫⁻ y in cell (i,k), ∫⁻ x in cell (i,k), gap (f x) (f y) ^ p := Finset.sum_le_sum fun k _ => by
        refine (hy k).trans_eq ?_
        rw [setLAverage_eq, cell_vol, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), one_div,
          inv_inv]
    _ ≤ ENNReal.ofReal (2^i) * (ENNReal.ofReal (2*(1/2^i)) * ENNReal.ofReal ((L*(1/2^i)^α)^p)) := by
        rw [← Finset.mul_sum]; gcongr; exact pairs_le hα hp hL hf i
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul h2.le, show (2:ℝ)^i*(2*(1/2^i)) = 2 by field_simp]
        simp

end OracleCount.PrunedTree.Good
