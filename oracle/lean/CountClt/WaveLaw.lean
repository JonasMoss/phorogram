module

public import CountClt.Envelope
public import CountClt.Covariance
import Mathlib.Tactic

/-! # A square wave on a window

The window is cut into 2L half cells of the same mass m, with ends q 0 < … < q (2L). The wave is κ
on the half cells of even index and -κ on the others. So its integral against f is zero over each
cell, which is a pair of half cells. The file has the wave and the distribution function of the law
with density f(1+h), for section 7 of `oracle/notes/clt-lean.md`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

variable {f h : ℝ → ℝ} {q : ℕ → ℝ} {L n i j : ℕ} {m κ l r x lo hi Λ : ℝ}

/-- The ends of 2L half cells of mass m. -/
structure HalfCells (f : ℝ → ℝ) (q : ℕ → ℝ) (L : ℕ) (m : ℝ) : Prop where
  left : 0 ≤ q 0
  right : q (2*L) ≤ 1
  lt : ∀ i < 2*L, q i < q (i+1)
  mass : ∀ i < 2*L, ∫ x in q i..q (i+1), f x = m

/-- The value κ on even half cells, -κ on odd half cells, and zero outside. -/
def wave (q : ℕ → ℝ) (L : ℕ) (κ : ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2*L), (Ico (q i) (q (i+1))).indicator (fun _ => (-1)^i*κ) x

namespace HalfCells

theorem mono (h : HalfCells f q L m) (hij : i ≤ j) (hj : j ≤ 2*L) : q i ≤ q j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.lt j hj).le

theorem mem (h : HalfCells f q L m) (hi : i ≤ 2*L) : q i ∈ Icc (0:ℝ) 1 :=
  ⟨h.left.trans (h.mono (Nat.zero_le i) hi), (h.mono hi le_rfl).trans h.right⟩

theorem wave_eq (h : HalfCells f q L m) (hi : i < 2*L) (hx : x ∈ Ico (q i) (q (i+1))) :
    wave q L κ x = (-1)^i*κ := by
  unfold wave
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) fun j hj hji => ?_,
    indicator_of_mem hx]
  refine indicator_of_notMem (fun hx' => ?_) _
  have hj := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hji with h1 | h1
  · exact (hx'.2.trans_le (h.mono h1 hi.le)).not_ge hx.1
  · exact (hx.2.trans_le (h.mono h1 hj.le)).not_ge hx'.1

theorem wave_out (h : HalfCells f q L m) (hx : x ∉ Ico (q 0) (q (2*L))) : wave q L κ x = 0 := by
  refine Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun hx' => hx ?_) _
  have hi := Finset.mem_range.mp hi
  exact ⟨(h.mono (Nat.zero_le i) hi.le).trans hx'.1, hx'.2.trans_le (h.mono hi le_rfl)⟩

theorem wave_abs (h : HalfCells f q L m) (x : ℝ) : |wave q L κ x| ≤ |κ| := by
  by_cases hx : x ∈ Ico (q 0) (q (2*L))
  · obtain ⟨i, hi, h1⟩ := exists_cell hx.1 hx.2
    rw [h.wave_eq hi h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · rw [h.wave_out hx, abs_zero]; exact abs_nonneg _

end HalfCells

theorem wave_meas (q : ℕ → ℝ) (L : ℕ) (κ : ℝ) : Measurable (wave q L κ) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

/-- The product of a continuous function and the wave is integrable. -/
theorem wave_int_mul (hf : Continuous f) (q : ℕ → ℝ) (L : ℕ) (κ : ℝ) :
    Integrable fun x => f x * wave q L κ x := by
  have e : (fun x => f x * wave q L κ x) = fun x => ∑ i ∈ Finset.range (2*L),
      (Ico (q i) (q (i+1))).indicator (fun x => f x * ((-1)^i*κ)) x := by
    ext x
    rw [wave, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ Ico (q i) (q (i+1)) <;> simp [h]
  rw [e]
  exact integrable_finsetSum _ fun i _ => ((hf.mul continuous_const).continuousOn.integrableOn_Icc
    |>.mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico

theorem HalfCells.wave_sq_int (h : HalfCells f q L m) (hf : Continuous f) (κ : ℝ) :
    Integrable fun x => (f x * wave q L κ x)^2 := by
  have e : (fun x => (f x * wave q L κ x)^2) =
      fun x => (f x * wave q L κ x) * wave q L κ x * f x := by ext x; ring
  have h1 : Integrable fun x => (f x * f x) * wave q L κ x := wave_int_mul (hf.mul hf) q L κ
  have h2 := h1.bdd_mul (c := |κ|) (wave_meas q L κ).aestronglyMeasurable
    (ae_of_all _ fun x => h.wave_abs (κ := κ) x)
  exact h2.congr (ae_of_all _ fun x => by simp only; ring)

namespace HalfCells

/-- The integral inside a half cell. -/
theorem wave_inner (h : HalfCells f q L m) (hi : i < 2*L) (h1 : q i ≤ l) (hlr : l ≤ r)
    (h2 : r ≤ q (i+1)) : ∫ x in l..r, f x * wave q L κ x = (-1)^i*κ*∫ x in l..r, f x := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume r] with x hx hx'
  rw [uIoc_of_le hlr] at hx'
  rw [h.wave_eq hi ⟨h1.trans hx'.1.le, (hx'.2.lt_of_ne hx).trans_le h2⟩]; ring

/-- The integral on one side of the window. -/
theorem wave_side (h : HalfCells f q L m) (hlr : l ≤ r) (h1 : r ≤ q 0 ∨ q (2*L) ≤ l) :
    ∫ x in l..r, f x * wave q L κ x = 0 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
  filter_upwards [Measure.ae_ne volume r] with x hx hx'
  rw [uIoc_of_le hlr] at hx'
  rw [h.wave_out fun h2 => ?_, mul_zero]
  rcases h1 with h1 | h1
  · exact ((hx'.2.lt_of_ne hx).trans_le h1).not_ge h2.1
  · exact (h2.2.trans_le h1).not_gt hx'.1

/-- The integral is zero over one cell. -/
theorem wave_cell (h : HalfCells f q L m) (hf : Continuous f) (hj : j < L) :
    ∫ x in q (2*j)..q (2*j+2), f x * wave q L κ x = 0 := by
  have hI (a b : ℝ) := (wave_int_mul hf q L κ).intervalIntegrable (a := a) (b := b)
  have h1 : 2*j < 2*L := by omega
  have h2 : 2*j+1 < 2*L := by omega
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ (q (2*j+1))) (hI _ _),
    h.wave_inner h1 le_rfl (h.lt _ h1).le le_rfl, h.wave_inner h2 le_rfl (h.lt _ h2).le le_rfl,
    h.mass _ h1, h.mass _ h2, pow_succ, pow_mul]
  norm_num

theorem wave_total (h : HalfCells f q L m) (hf : Continuous f) :
    ∫ x in q 0..q (2*L), f x * wave q L κ x = 0 := by
  have hI (a b : ℝ) := (wave_int_mul hf q L κ).intervalIntegrable (a := a) (b := b)
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun j => q (2*j)) (n := L)
    fun j _ => hI (q (2*j)) (q (2*(j+1)))
  simp only [mul_zero] at this
  rw [← this]
  exact Finset.sum_eq_zero fun j hj => h.wave_cell hf (Finset.mem_range.mp hj)

end HalfCells

/-! ### The law with density f(1+h) -/

instance waveLaw_null {μ : Measure ℝ} [NullSingletonClass μ] :
    NullSingletonClass (waveLaw μ h) := by unfold waveLaw; infer_instance

theorem HalfCells.wave_mean_zero (h : HalfCells f q L m) (hf : Continuous f) (hd : H1Density f) :
    ∫ x, wave q L κ x ∂densLaw f = 0 := by
  have e : ∫ x, wave q L κ x ∂densLaw f = ∫ x in (0:ℝ)..1, f x * wave q L κ x := by
    rw [densLaw, integral_withDensity_eq_integral_toReal_smul
      (f := fun x => ENNReal.ofReal (f x)) hf.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hd.nonneg x (Ioc_subset_Icc_self hx))]
  have hI (a b : ℝ) := (wave_int_mul hf q L κ).intervalIntegrable (a := a) (b := b)
  have h1 := h.mono (Nat.zero_le (2*L)) le_rfl
  rw [e, ← intervalIntegral.integral_add_adjacent_intervals (hI _ (q 0)) (hI _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (q 0) (q (2*L))) (hI _ _),
    h.wave_side h.left (.inl le_rfl), h.wave_side h.right (.inr le_rfl), h.wave_total hf]
  simp

theorem HalfCells.waveLaw_prob (h : HalfCells f q L m) (hf : Continuous f) (hd : H1Density f)
    (hκ : |κ| ≤ 1) : IsProbabilityMeasure (waveLaw (densLaw f) (wave q L κ)) := by
  have := hd.prob
  exact CLT.waveLaw_prob (wave_meas q L κ) (fun x => (h.wave_abs x).trans hκ)
    (h.wave_mean_zero hf hd)

/-- The increments of the distribution function. -/
theorem HalfCells.waveLaw_time (h : HalfCells f q L m) (hf : Continuous f) (hd : H1Density f)
    (hκ : |κ| ≤ 1) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    lawTime (waveLaw (densLaw f) (wave q L κ)) r - lawTime (waveLaw (densLaw f) (wave q L κ)) l =
      (∫ x in l..r, f x) + ∫ x in l..r, f x * wave q L κ x := by
  have := hd.prob
  have := h.waveLaw_prob hf hd hκ
  have p (x) : 0 ≤ 1 + wave q L κ x := by
    linarith [(abs_le.mp ((h.wave_abs (κ := κ) x).trans hκ)).1]
  have hm : Measurable fun x => 1 + wave q L κ x := measurable_const.add (wave_meas q L κ)
  have e1 : lawTime (waveLaw (densLaw f) (wave q L κ)) r -
      lawTime (waveLaw (densLaw f) (wave q L κ)) l =
        (waveLaw (densLaw f) (wave q L κ)).real (Ioc l r) := by
    rw [lawTime, cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hlr,
      measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left]
  have e2 : (waveLaw (densLaw f) (wave q L κ)).real (Ioc l r) =
      ∫ x in Ioc l r, (1 + wave q L κ x) ∂densLaw f := by
    rw [measureReal_def, waveLaw, withDensity_apply _ measurableSet_Ioc,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ p) hm.aestronglyMeasurable]
  have hs : Ioc l r ⊆ Ioc 0 1 := Ioc_subset_Ioc hl hr
  rw [e1, e2, ← intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (wave_int_mul hf q L κ).intervalIntegrable, densLaw,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun x => ENNReal.ofReal (f x)) hf.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hs,
    intervalIntegral.integral_of_le hlr]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hd.nonneg x (Ioc_subset_Icc_self (hs hx)))]
  ring

/-- With |κ| ≤ 1/2 the density stays above half of its lower bound. -/
theorem HalfCells.waveLaw_slope (h : HalfCells f q L m) (hB : Bounds f lo hi Λ) (hf : Continuous f)
    (hd : H1Density f) (hκ : |κ| ≤ 1/2) :
    MinSlope (lawTime (waveLaw (densLaw f) (wave q L κ))) (lo/2) := by
  refine ⟨half_pos hB.lo_pos, fun x y hx hxy hy => ?_⟩
  rw [h.waveLaw_time hf hd (by linarith) hx hxy hy]
  have h1 := (hB.mass hf hx hxy hy).1
  have hI := (wave_int_mul hf q L κ).intervalIntegrable (a := x) (b := y)
  have h2 : -(1/2*∫ z in x..y, f z) ≤ ∫ z in x..y, f z * wave q L κ z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hxy
      ((hf.intervalIntegrable _ _).const_mul _).neg hI fun z hz => ?_
    have h3 := hB.lo_pos.le.trans (hB.low z ⟨hx.trans hz.1, hz.2.trans hy⟩)
    have h4 := (abs_le.mp ((h.wave_abs (κ := κ) z).trans hκ)).1
    nlinarith
  linarith

end OracleCount.CLT
