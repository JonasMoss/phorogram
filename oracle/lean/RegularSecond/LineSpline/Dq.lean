module

public import RegularSecond.LineSpline.Kernel
public import RegularSecond.LineSpline.Density

/-! # The kernel minus its bin averages

$q(x,y)=k(x,y)-$ the average of $k(\cdot,y)$ over the bin of x. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Spline (Bdd rowMean colMean allMean bdd_int mean_abs mean_sq)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v e u : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {C δ h x y : ℝ} {j : ℤ}

theorem dev_off (hU : IsDom U) (hh : 0 < h) (he : ∀ x ∉ U, e x = 0) (hx : x ∉ U) : dev e h x = 0 := by
  rw [dev, avg, mass, setIntegral_eq_zero_of_forall_eq_zero, he x hx, zero_div, sub_zero]
  exact fun y hy => he y fun hc => hx (hU.side hh hy (mem_bin hh x) hc)

theorem dev_sub (he : MemLp e 2 volume) (hu : MemLp u 2 volume) (h x : ℝ) :
    dev (fun x => e x - u x) h x = dev e h x - dev u h x := by
  simp only [dev, avg, mass]
  rw [integral_sub (memLp_cell he _ _) (memLp_cell hu _ _)]; ring

theorem dev_smul (c : ℝ) (e : ℝ → ℝ) (h x : ℝ) : dev (fun x => c * e x) h x = c * dev e h x := by
  simp only [dev, avg, mass, integral_const_mul]; ring

theorem dev_sum {ι : Type*} (S : Finset ι) {β : ι → ℝ → ℝ} (H : ∀ i ∈ S, MemLp (β i) 2 volume)
    (h x : ℝ) : dev (fun x => ∑ i ∈ S, β i x) h x = ∑ i ∈ S, dev (β i) h x := by
  simp only [dev, avg, mass]
  rw [integral_finsetSum _ fun i hi => memLp_cell (H i hi) _ _, Finset.sum_sub_distrib,
    Finset.sum_div]

/-- The kernel q. -/
def dq (k : ℝ → ℝ → ℝ) (h x y : ℝ) : ℝ := dev (fun z => k z y) h x

variable (K : Ker U δ k) (hU : IsDom U) (hδ : 0 < δ) (hh : 0 < h)
include K hU hδ hh

omit hh in
theorem dq_meas : Measurable (Function.uncurry (dq k h)) := by
  have hm := K.meas hU hδ
  set F : ℤ → ℝ → ℝ := fun j y => mass (fun z => k z y) h 0 j / h with hF
  have h1 (j : ℤ) : Measurable (F j) :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (cell h 0 j))).measurable.div_const _
  have h2 : Measurable (Function.uncurry F) := measurable_from_prod_countable_right h1
  have h3 : Measurable fun p : ℝ × ℝ => (bin h 0 p.1, p.2) :=
    ((measurable_bin h 0).comp measurable_fst).prodMk measurable_snd
  have h4 := hm.sub (h2.comp h3)
  exact h4

theorem dq_sup (x y : ℝ) : |dq k h x y| ≤ 7 * h / δ ^ 2 := by
  by_cases hx : x ∈ U
  · refine dev_le hh (H1.sq (K.spl y)) fun z hz => ?_
    have hzU := hU.side hh (mem_bin hh x) hz hx
    refine (K.lip hU hδ hx hzU y).trans ?_
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨a1, a2⟩ := mem_bin hh x
    obtain ⟨b1, b2⟩ := hz
    rw [abs_le]; constructor <;> linarith
  · rw [dq, dev_off hU hh (H1.off (K.spl y)) hx, abs_zero]; positivity

omit hU hδ in
theorem dq_memLp (y : ℝ) : MemLp (fun x => dq k h x y) 2 volume := dev_memLp hh (H1.sq (K.spl y))

theorem dq_col (y : ℝ) : ∫ x, dq k h x y ^ 2 ≤ 48 * h ^ 2 / δ ^ 3 := by
  refine (H1.osc_sq hU (K.spl y) hh).trans ?_
  calc _ ≤ h ^ 2 * (12 / δ ^ 2 * (4 / δ)) := by
        gcongr
        exact ((K.spl y).energy hU hδ).trans (mul_le_mul_of_nonneg_left (K.diag_le hU hδ y)
          (by positivity))
    _ = _ := by field_simp; norm_num

theorem dq_lint (x : ℝ) : ∫⁻ y, ENNReal.ofReal (dq k h x y ^ 2) ≤ ENNReal.ofReal (12 * h ^ 2 / δ ^ 3) := by
  by_cases hx : x ∈ U
  swap
  · have (y : ℝ) : dq k h x y = 0 := dev_off hU hh (H1.off (K.spl y)) hx
    simp [this]
  have hm := K.meas hU hδ
  set S := cell h 0 (bin h 0 x) with hS
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using (volume_cell_ne_top _).lt_top⟩
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((k x p.1 - k p.2 p.1) ^ 2) :=
    ((((K.meas_right hU x).comp measurable_fst).sub (hm.comp measurable_swap)).pow_const 2).ennreal_ofReal
  have key (y : ℝ) : ENNReal.ofReal (dq k h x y ^ 2) ≤
      ENNReal.ofReal (1 / h) * ∫⁻ z in S, ENNReal.ofReal ((k x y - k z y) ^ 2) := by
    have hL : MemLp (fun z => k x y - k z y) 2 (volume.restrict S) :=
      (memLp_const (k x y)).sub ((H1.sq (K.spl y)).restrict _)
    rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := sq_setInt_le (volume_cell_ne_top _) hL
    rw [volume_cell hh] at h1
    rw [dq, dev_eq hh (H1.sq (K.spl y)), div_pow, div_le_iff₀ (by positivity)]
    exact h1.trans_eq (by rw [← hS]; field_simp)
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul _ hF.lintegral_prod_right', lintegral_lintegral_swap hF.aemeasurable]
  have h2 (z : ℝ) (hz : z ∈ S) : ∫⁻ y, ENNReal.ofReal ((k x y - k z y) ^ 2) ≤
      ENNReal.ofReal (12 / δ ^ 3 * h ^ 2) := by
    have hzU := hU.side hh (mem_bin hh x) hz hx
    have e (y : ℝ) : (k x y - k z y) ^ 2 = (k y x - k y z) ^ 2 := by rw [K.symm x y, K.symm z y]
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (H1.sq ((K.spl x).sub (K.spl z))).integrable_sq
      (.of_forall fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((K.dist hU hδ hx hzU).2.trans ?_)
    gcongr
    obtain ⟨a1, a2⟩ := mem_bin hh x
    obtain ⟨b1, b2⟩ := hz
    rw [abs_le]; constructor <;> linarith
  refine (mul_le_mul_right (setLIntegral_mono measurable_const h2) _).trans ?_
  rw [setLIntegral_const, show volume S = ENNReal.ofReal h by
    rw [← volume_cell (a := 0) hh (bin h 0 x), ofReal_measureReal (volume_cell_ne_top _)], ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem dq_row (x : ℝ) : Integrable (fun y => dq k h x y ^ 2) ∧
    ∫ y, dq k h x y ^ 2 ≤ 12 * h ^ 2 / δ ^ 3 := by
  have hm : Measurable fun y => dq k h x y ^ 2 :=
    ((dq_meas K hU hδ).comp measurable_prodMk_left).pow_const 2
  have h1 := dq_lint K hU hδ hh x
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

theorem dq_bdd (D : Dens U f v C) :
    Bdd (law f) (dq k h) (7 * h / δ ^ 2) (top v * (48 * h ^ 2 / δ ^ 3)) := by
  have hF := (top_pos v).le
  refine ⟨dq_meas K hU hδ, dq_sup K hU hδ hh, fun x => ?_, fun y => ?_⟩
  · obtain ⟨h1, h2⟩ := dq_row K hU hδ hh x
    refine (D.int_le (fun _ => sq_nonneg _) h1).trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hF)
    gcongr; norm_num
  · exact (D.int_le (fun _ => sq_nonneg _) (dq_memLp K hh y).integrable_sq).trans
      (mul_le_mul_of_nonneg_left (dq_col K hU hδ hh y) hF)

end OracleCount.RegularSecond.LineSpline
