module

public import LineSlope.Basic

/-! # Count errors on all short intervals at once

`line_sup`: for the cells [iw,(i+1)w) of the line there is a variable S with mean at most A/n and,
for almost every sample, a function D with integral at most w S, such that D x bounds the squared
count error of every interval with both ends within w of x. There are infinitely many cells, but
the bound of each is proportional to its mass.

`gap_norm`: the squared norm of the gap is at most 8 w S + 8 w⁴ ∫ f'² for every fit with bins of
length at most w. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w x l r : ℝ} {e : ℝ × ℝ}

/-- D bounds the squared count errors of the intervals with ends within w of x. -/
structure ErrBound (f : ℝ → ℝ) (X : Fin n → ℝ) (w S : ℝ) (D : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ D x
  int : Integrable D
  total : ∫ x, D x ≤ w * S
  bound : ∀ x l r, l ≤ r → |l - x| ≤ w → |r - x| ≤ w → massErr f X l r ^ 2 ≤ D x

/-! ### Cells -/

/-- The cell with index i. -/
def cell (w : ℝ) (i : ℤ) : Set ℝ := {x | ⌊x / w⌋ = i}

theorem cell_eq (hw : 0 < w) (i : ℤ) : cell w i = Ico (i * w) ((i + 1) * w) := by
  ext x
  rw [cell, mem_ofPred_eq, Int.floor_eq_iff, le_div_iff₀ hw, div_lt_iff₀ hw, mem_Ico]

theorem cell_meas (w : ℝ) (i : ℤ) : MeasurableSet (cell w i) :=
  (Int.measurable_floor.comp (measurable_id.div_const w)) (measurableSet_singleton i)

theorem cell_sum (w : ℝ) (g : ℝ → ℝ≥0∞) : ∑' i, ∫⁻ x in cell w i, g x = ∫⁻ x, g x := by
  rw [← lintegral_iUnion (cell_meas w) fun i j hij => disjoint_left.mpr fun x hx hy =>
    hij (hx.symm.trans hy), show ⋃ i, cell w i = univ from
      eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⌊x / w⌋, rfl⟩, Measure.restrict_univ]

/-- Windows of three cells. -/
theorem window_sum (hw : 0 < w) (h : LineH1 f) :
    ∑' i : ℤ, ENNReal.ofReal (∫ x in ((i:ℝ) - 1) * w..((i:ℝ) - 1) * w + 3 * w, f x) ≤ 3 := by
  let g (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (f x)
  have hg : ∫⁻ x, g x = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal h.density.integrable
      (ae_of_all _ h.density.nonneg), h.density.total, ENNReal.ofReal_one]
  have h1 (i : ℤ) : ENNReal.ofReal (∫ x in ((i:ℝ) - 1) * w..((i:ℝ) - 1) * w + 3 * w, f x) ≤
      (∫⁻ x in cell w (i - 1), g x) + (∫⁻ x in cell w i, g x) + ∫⁻ x in cell w (i + 1), g x := by
    have hs : Ico (((i:ℝ) - 1) * w) (((i:ℝ) - 1) * w + 3 * w) ⊆
        cell w (i - 1) ∪ cell w i ∪ cell w (i + 1) := by
      intro x hx
      rw [cell_eq hw, cell_eq hw, cell_eq hw]
      push_cast
      simp only [mem_union, mem_Ico] at hx ⊢
      by_cases a : x < (i:ℝ) * w
      · left; left; constructor <;> linarith [hx.1]
      by_cases b : x < ((i:ℝ) + 1) * w
      · left; right; exact ⟨not_lt.mp a, b⟩
      · right; exact ⟨not_lt.mp b, by linarith [hx.2]⟩
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal h.density.integrable.integrableOn
        (ae_of_all _ h.density.nonneg)]
    refine (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans ?_)
    exact add_le_add (lintegral_union_le _ _ _) le_rfl
  refine (tsum_le_tsum h1).trans ?_
  have e1 : ∑' i : ℤ, ∫⁻ x in cell w (i - 1), g x = 1 := by
    refine ((Equiv.subRight (1:ℤ)).tsum_eq fun i => ∫⁻ x in cell w i, g x).trans ?_
    rw [cell_sum, hg]
  have e2 : ∑' i : ℤ, ∫⁻ x in cell w (i + 1), g x = 1 := by
    refine ((Equiv.addRight (1:ℤ)).tsum_eq fun i => ∫⁻ x in cell w i, g x).trans ?_
    rw [cell_sum, hg]
  rw [tsum_add, tsum_add, e1, e2, cell_sum, hg]
  norm_num

/-- **All short intervals at once.** -/
theorem line_sup : ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, LineH1 f → ∀ n : ℕ, 2 ≤ n →
    ∀ w : ℝ, 0 < w → 3 * w * ((∫ x, f x ^ 2) + 1) ≤ 1/4 →
    ∃ S : (Fin n → ℝ) → ℝ, Integrable S (sampleLaw n (tailLaw f)) ∧ (∀ X, 0 ≤ S X) ∧
      (∫ X, S X ∂sampleLaw n (tailLaw f)) ≤ A / n ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∃ D, ErrBound f X w (S X) D := by
  obtain ⟨A, hA, hu⟩ := line_window
  refine ⟨A * 3, by positivity, fun {f} h n hn w hw hs => ?_⟩
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  set μ := sampleLaw n (tailLaw f)
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  choose Z hZi hZe hZ using fun i : ℤ => hu h n hn (((i:ℝ) - 1) * w) (3 * w) (by positivity)
    (mass_small h (by positivity) hs _)
  have hZ0 (i : ℤ) : ∀ᵐ X ∂μ, 0 ≤ Z i X := by
    filter_upwards [hZ i] with X hX
    exact (sq_nonneg _).trans (hX _ _ le_rfl le_rfl (by linarith))
  let R (X : Fin n → ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (Z i X)
  have hm (i : ℤ) : AEMeasurable (fun X => ENNReal.ofReal (Z i X)) μ :=
    (hZi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hRm : AEMeasurable R μ := AEMeasurable.tsum hm
  have hR : ∫⁻ X, R X ∂μ ≤ ENNReal.ofReal (A * 3 / n) := by
    rw [lintegral_tsum hm]
    have h1 (i : ℤ) : ∫⁻ X, ENNReal.ofReal (Z i X) ∂μ ≤ ENNReal.ofReal (A / n) *
        ENNReal.ofReal (∫ x in ((i:ℝ) - 1) * w..((i:ℝ) - 1) * w + 3 * w, f x) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hZi i) (hZ0 i),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((hZe i).trans_eq (by ring))
    refine (tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left, show A * 3 / n = A / n * 3 by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (window_sum hw h) _
  have hRt : ∫⁻ X, R X ∂μ ≠ ∞ := (hR.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun X => (R X).toReal, integrable_toReal_of_lintegral_ne_top hRm hRt,
    fun X => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [integral_toReal hRm (ae_lt_top' hRm hRt)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hR
  filter_upwards [ae_lt_top' hRm hRt, ae_all_iff.mpr hZ0, ae_all_iff.mpr hZ] with X hX h0 hb
  let D (x : ℝ) : ℝ := Z ⌊x / w⌋ X
  have hD0 (x : ℝ) : 0 ≤ D x := h0 _
  have hDm : Measurable D := (Measurable.of_discrete (f := fun i : ℤ => Z i X)).comp
    (Int.measurable_floor.comp (measurable_id.div_const w))
  have hDl : ∫⁻ x, ENNReal.ofReal (D x) = ENNReal.ofReal w * R X := by
    rw [← cell_sum w, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (Z i X)) (cell_meas w i)
      fun x hx => by simp only [D]; rw [show ⌊x / w⌋ = i from hx], setLIntegral_const, cell_eq hw,
      Real.volume_Ico, mul_comm]
    congr 2; ring
  have hDt : ∫⁻ x, ENNReal.ofReal (D x) ≠ ∞ := by
    rw [hDl]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX.ne
  refine ⟨D, hD0, ⟨hDm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hD0)).mpr hDt.lt_top⟩, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hD0) hDm.aestronglyMeasurable, hDl,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le]
  · intro x l r hlr hl hr
    have h1 : x ∈ cell w ⌊x / w⌋ := rfl
    rw [cell_eq hw] at h1
    rw [abs_le] at hl hr
    refine hb _ l r ?_ hlr ?_ <;> linarith [h1.1, h1.2]

/-! ### The norm of the gap -/

theorem slope_var (h : LineH1 f) {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |f t - f s| ≤ ∫ u in a..b, |deriv f u| := by
  have hab := hs.1.trans hs.2
  rw [lineH1_ftc h, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (lineH1_int h a b).abs)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun u hu => ?_)
  exact ⟨(le_min hs.1 ht.1).trans_lt hu.1, hu.2.trans (max_le hs.2 ht.2)⟩

/-- Deviation of the distribution function from its chord. -/
theorem chord_le (h : LineH1 f) (he : l < r) (hx : x ∈ Icc l r) :
    |prim f x - prim f l - (x - l) / (r - l) * (prim f r - prim f l)| ≤
      2 * (r - l) * ∫ u in l..r, |deriv f u| := by
  set L := ∫ u in l..r, |deriv f u|
  have hF := lineH1_cont h
  have key (y : ℝ) (hy : y ∈ Icc l r) : |prim f y - prim f l - f l * (y - l)| ≤ L * (y - l) := by
    have e1 : prim f y - prim f l - f l * (y - l) = ∫ t in l..y, (f t - f l) := by
      rw [prim_sub hF, intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm (f l)]
    rw [e1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) fun t ht => ?_).trans_eq
      (by rw [abs_of_nonneg (by linarith [hy.1])])
    rw [uIoc_of_le hy.1] at ht
    exact slope_var h (left_mem_Icc.mpr he.le) ⟨ht.1.le, ht.2.trans hy.2⟩
  have hw := sub_pos.mpr he
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall he.le fun _ => abs_nonneg _
  have k1 := key x hx
  have k2 := key r (right_mem_Icc.mpr he.le)
  have hθ : 0 ≤ (x - l)/(r - l) := div_nonneg (by linarith [hx.1]) hw.le
  have hθ1 : (x - l)/(r - l) ≤ 1 := (div_le_one hw).mpr (by linarith [hx.2])
  have e2 : prim f x - prim f l - (x - l) / (r - l) * (prim f r - prim f l) =
      (prim f x - prim f l - f l * (x - l)) -
        (x - l)/(r - l) * (prim f r - prim f l - f l * (r - l)) := by field_simp; ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hθ]
  have k3 := mul_le_mul hθ1 k2 (abs_nonneg _) zero_le_one
  have k4 : L * (x - l) ≤ L * (r - l) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL
  linarith

theorem gap_le {S : ℝ} {D : ℝ → ℝ} (h : LineH1 f) (hD : ErrBound f X w S D) (he : l < r)
    (hlr : r - l ≤ w) (hx : x ∈ Ico l r) :
    (sampleMass X l x - sampleHeight X l r * (x - l)) ^ 2 ≤
      8 * D x + 8 * w ^ 3 * ∫ u in l..r, deriv f u ^ 2 := by
  have a1 := hD.bound x l x hx.1 (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    (by rw [sub_self, abs_zero]; linarith)
  have a2 := hD.bound x l r he.le (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  have a3 := chord_le h he (Ico_subset_Icc_self hx)
  have a4 := integral_cauchy he (g := fun u => |deriv f u|) (lineH1_int h l r).abs
    (by simpa only [sq_abs] using lineH1_sq h l r)
  simp only [sq_abs] at a4
  set L := ∫ u in l..r, |deriv f u|
  set J := ∫ u in l..r, deriv f u ^ 2
  have hl := sub_pos.mpr he
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall he.le fun _ => sq_nonneg _
  set θ := (x - l) / (r - l) with hθdef
  have hθ : 0 ≤ θ := div_nonneg (by linarith [hx.1]) hl.le
  have hθ1 : θ ≤ 1 := (div_le_one hl).mpr (by linarith [hx.2])
  set c := prim f x - prim f l - θ * (prim f r - prim f l)
  have e1 : sampleMass X l x - sampleHeight X l r * (x - l) =
      massErr f X l x - θ * massErr f X l r + c := by
    simp only [massErr, sampleHeight, c, hθdef]; field_simp; ring
  have b1 : (θ * massErr f X l r) ^ 2 ≤ D x := by
    rw [mul_pow]
    have : θ ^ 2 ≤ 1 := pow_le_one₀ hθ hθ1
    exact (mul_le_of_le_one_left (sq_nonneg _) this).trans a2
  have b2 : c ^ 2 ≤ 4 * w ^ 3 * J := by
    have h1 : c ^ 2 ≤ (2 * (r - l) * L) ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) a3 2
    have h2 : (2 * (r - l) * L) ^ 2 ≤ 4 * (r - l) ^ 3 * J := by
      calc _ = 4 * (r - l) ^ 2 * L ^ 2 := by ring
        _ ≤ 4 * (r - l) ^ 2 * ((r - l) * J) := by gcongr
        _ = _ := by ring
    exact h1.trans (h2.trans (by gcongr))
  rw [e1]
  set a := massErr f X l x
  set b := θ * massErr f X l r
  have : (a - b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 2 * c ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - b - c)]
  linarith

/-- Integrals over the bins of a fit add up to at most the integral over the line. -/
theorem bins_le {g : ℝ → ℝ} (hB : LineFit X B) (hg : Integrable g) (h0 : ∀ x, 0 ≤ g x) :
    ∑ e ∈ B, ∫ x in Ico e.1 e.2, g x ≤ ∫ x, g x := by
  rw [← integral_biUnion_finset B (fun _ _ => measurableSet_Ico) (fun _ he _ hg' hne =>
    hB.disjoint he hg' hne) fun _ _ => hg.integrableOn]
  exact setIntegral_le_integral hg (ae_of_all _ h0)

/-- **The norm of the gap**, for all fits with short bins at once. -/
theorem gap_norm {S : ℝ} {D : ℝ → ℝ} (h : LineH1 f) (hw : 0 ≤ w) (hD : ErrBound f X w S D)
    (hB : LineShort X w B) :
    ∫ x, lineGap X B x ^ 2 ≤ 8 * w * S + 8 * w ^ 4 * ∫ x, deriv f x ^ 2 := by
  have hsq (x : ℝ) : lineGap X B x ^ 2 = ∑ e ∈ B, binGap X e x ^ 2 := by
    rw [lineGap_eq hB.1]
    by_cases hx : ∃ e ∈ B, x ∈ Ico e.1 e.2
    · obtain ⟨e, he, hx⟩ := hx
      have h0 : ∀ g ∈ B, g ≠ e → binGap X g x = 0 := fun g hg hne =>
        indicator_of_notMem (fun hy => disjoint_left.mp (hB.1.disjoint hg he hne) hy hx) _
      rw [Finset.sum_eq_single_of_mem e he h0, Finset.sum_eq_single_of_mem e he fun g hg hne => by
        rw [h0 g hg hne, zero_pow two_ne_zero]]
    · push Not at hx
      have h0 : ∀ g ∈ B, binGap X g x = 0 := fun g hg => indicator_of_notMem (hx g hg) _
      rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun g hg => by
        rw [h0 g hg, zero_pow two_ne_zero], zero_pow two_ne_zero]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun e _ => (binGap_memLp X e).integrable_sq]
  have h1 (e : ℝ × ℝ) (he : e ∈ B) : ∫ x, binGap X e x ^ 2 ≤
      8 * (∫ x in Ico e.1 e.2, D x) + 8 * w ^ 4 * ∫ x in Ico e.1 e.2, deriv f x ^ 2 := by
    have hp := hB.1.proper e he
    have hle := hB.2 e he
    have e0 : (fun x => binGap X e x ^ 2) = (Ico e.1 e.2).indicator fun x =>
        (sampleMass X e.1 x - sampleHeight X e.1 e.2 * (x - e.1)) ^ 2 := by
      funext x; simp only [binGap, indicator]; split <;> simp
    have hi : IntegrableOn (fun x =>
        (sampleMass X e.1 x - sampleHeight X e.1 e.2 * (x - e.1)) ^ 2) (Ico e.1 e.2) := by
      rw [← integrable_indicator_iff measurableSet_Ico, ← e0]
      exact (binGap_memLp X e).integrable_sq
    have hJ : ∫ u in e.1..e.2, deriv f u ^ 2 = ∫ x in Ico e.1 e.2, deriv f x ^ 2 :=
      (setIntegral_Ico_eq hp.le).symm
    have hJ0 : 0 ≤ ∫ x in Ico e.1 e.2, deriv f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [e0, integral_indicator measurableSet_Ico]
    refine (setIntegral_mono_on hi ((hD.int.integrableOn.const_mul 8).add
      (integrableOn_const (C := 8 * w ^ 3 * ∫ u in e.1..e.2, deriv f u ^ 2) (by simp)))
      measurableSet_Ico fun x hx => gap_le h hD hp hle hx).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hD.int.integrableOn.const_mul 8) (integrableOn_const (by simp)),
      integral_const_mul, setIntegral_const, Real.volume_real_Ico_of_le hp.le, smul_eq_mul, hJ]
    refine add_le_add le_rfl ?_
    calc _ ≤ w * (8 * w ^ 3 * ∫ x in Ico e.1 e.2, deriv f x ^ 2) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := (bins_le hB.1 hD.int hD.nonneg).trans hD.total
  have h3 := bins_le hB.1 h.deriv_sq fun x => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * w ^ 4 by positivity)
  linarith

end OracleCount.LineSlope
