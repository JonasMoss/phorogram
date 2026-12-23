module

public import SharpCount.WindowCell

/-! # Tube time of one cell

The tube mass of a histogram is a finite measure on positions. On a cell of length ℓ in time TF, the
tube of width a has mass at most ℓ/a. If the energy is at most one and a² ≤ ℓ, the envelope gives
√ℓ times a constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a b p x K d l r : ℝ}

theorem tri_ge_zero (ha : 0 < a) (x : ℝ) : 0 ≤ tri a x := div_nonneg (le_max_left _ _) ha.le

/-- The kernel is at most 1/a, and vanishes beyond a. -/
theorem tri_le_ind (ha : 0 < a) (x : ℝ) :
    tri a x ≤ (1/a) * {y : ℝ | |y| ≤ a}.indicator (fun _ => 1) x := by
  unfold tri
  by_cases h : |x| ≤ a
  · rw [indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ a} from h), mul_one]
    refine div_le_div_of_nonneg_right (max_le zero_le_one ?_) ha.le
    linarith [show 0 ≤ |x|/a by positivity]
  · rw [indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ a} from h), mul_zero]
    have : 1 ≤ |x|/a := by rw [le_div_iff₀ ha]; linarith [not_le.mp h]
    rw [max_eq_left (by linarith), zero_div]

theorem continuous_tri (a : ℝ) : Continuous (tri a) := by unfold tri; fun_prop

theorem integrable_histogram (X : Fin n → ℝ) (B : Bins) : Integrable (histogram X B) := by
  unfold histogram
  refine integrable_finsetSum _ fun e _ => ?_
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico

theorem measurable_gap (X : Fin n → ℝ) (B : Bins) : Measurable (gap X B) := by
  unfold gap
  refine ((leftCDF_mono X).measurable.sub ?_).const_mul _
  exact (intervalIntegral.continuous_primitive
    (fun a b => (integrable_histogram X B).intervalIntegrable) 0).measurable

/-- The tube mass as a measure on positions. -/
def tubeMeasure (a T : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : Measure ℝ :=
  (densLaw f).withDensity fun x => ENNReal.ofReal (T^2*tri a (gap X B x/T))

/-- The set of positions in the tube. -/
def tubeSet (a T : ℝ) (X : Fin n → ℝ) (B : Bins) : Set ℝ := {x | |gap X B x/T| ≤ a}

theorem tubeSet_meas (a T : ℝ) (X : Fin n → ℝ) (B : Bins) : MeasurableSet (tubeSet a T X B) :=
  measurableSet_le (continuous_abs.measurable.comp ((measurable_gap X B).div_const T))
    measurable_const

theorem tubeMeasure_le (ha : 0 < a) (T : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) {S : Set ℝ}
    (hS : MeasurableSet S) :
    tubeMeasure a T f X B S ≤ ENNReal.ofReal (T^2/a) * densLaw f (S ∩ tubeSet a T X B) := by
  have hG := tubeSet_meas a T X B
  rw [tubeMeasure, withDensity_apply _ hS]
  calc _ ≤ ∫⁻ x in S, (tubeSet a T X B).indicator (fun _ => ENNReal.ofReal (T^2/a)) x
          ∂densLaw f := by
        refine lintegral_mono fun x => ?_
        have h := tri_le_ind ha (gap X B x/T)
        by_cases hx : x ∈ tubeSet a T X B
        · rw [indicator_of_mem (show gap X B x/T ∈ {y : ℝ | |y| ≤ a} from hx), mul_one] at h
          rw [indicator_of_mem hx]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ T^2*(1/a) := by gcongr
            _ = _ := by ring
        · rw [indicator_of_notMem (show gap X B x/T ∉ {y : ℝ | |y| ≤ a} from hx), mul_zero] at h
          rw [indicator_of_notMem hx, le_antisymm h (tri_ge_zero ha _), mul_zero,
            ENNReal.ofReal_zero]
    _ = _ := by
        rw [lintegral_indicator hG, setLIntegral_const, Measure.restrict_apply hG, inter_comm S]

theorem tubeMeasure_finite (hD : Dens f g) (ha : 0 < a) (T : ℝ) (X : Fin n → ℝ) (B : Bins) :
    IsFiniteMeasure (tubeMeasure a T f X B) := by
  have := hD.prob
  refine ⟨(tubeMeasure_le ha T f X B MeasurableSet.univ).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Tube mass of a set of times. -/
def tubeTime (a T : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) : ℝ :=
  (tubeMeasure a T f X B).real (prim f ⁻¹' S)

theorem tubeTime_sub (hD : Dens f g) (ha : 0 < a) (T : ℝ) (X : Fin n → ℝ) (B : Bins) :
    SubCount (tubeTime a T f X B) :=
  have := tubeMeasure_finite hD ha T X B
  SubCount.of_measure _ _

theorem densLaw_window (hD : Dens f g) (hp : 0 ≤ p) (hpb : p+b ≤ 1) :
    densLaw f (prim f ⁻¹' Ioc p (p+b)) = ENNReal.ofReal b := by
  rw [← Measure.map_apply (prim_cont hD.cont).measurable measurableSet_Ioc, hD.map, uniformTime,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioc hp hpb),
    Real.volume_Ioc, add_sub_cancel_left]

/-- The bound by total time. -/
theorem tubeTime_trivial (hD : Dens f g) (ha : 0 < a) (T : ℝ) (X : Fin n → ℝ) (B : Bins)
    (hp : 0 ≤ p) (hb : 0 < b) (hpb : p+b ≤ 1) :
    tubeTime a T f X B (Ioc p (p+b)) ≤ T^2/a*b := by
  have hS : MeasurableSet (prim f ⁻¹' Ioc p (p+b)) :=
    (prim_cont hD.cont).measurable measurableSet_Ioc
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((tubeMeasure_le ha T f X B hS).trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), ← densLaw_window hD hp hpb]
  gcongr
  exact inter_subset_left

/-- The bound by the envelope. -/
theorem tubeTime_charge (hD : Dens f g) (hr : Reg f X) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hB : FreePartition B) (hb : 0 < b) (hnb : 1 ≤ (n:ℝ)*b)
    (ha : 1/T ≤ a) (hab : a^2 ≤ T*b)
    (hu : HasEnergyOn (timeCurve f X B T) p (p+b) 1)
    (hK : ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc (1/√((n:ℝ)*b)) 1,
      tubeMass (1/√((n:ℝ)*b)) (windowJumps p b (times f X)) u d ≤ K*d) :
    tubeTime a T f X B (Ioc p (p+b)) ≤ √((n:ℝ)*b)*K := by
  obtain ⟨u, hu1, hgap⟩ := window_gap hD hr hT hn hB hb hnb hu
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hℓ : 0 < √(T*b) := by positivity
  have hsq : √(T*b)^2 = T*b := Real.sq_sqrt (by positivity)
  have hs : √((n:ℝ)*b) = T*√(T*b) := by
    rw [hn, show T^3*b = T^2*(T*b) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]
  let ε := 1/√((n:ℝ)*b)
  let d := a/√(T*b)
  have hd : d ∈ Icc ε 1 := by
    constructor
    · unfold ε d
      rw [hs, ← div_div]
      exact div_le_div_of_nonneg_right ha hℓ.le
    · unfold d
      rw [div_le_one hℓ]
      exact Real.le_sqrt_of_sq_le hab
  let τ := windowJumps p b (times f X)
  let W := timeTubeSet (preState ε τ) u d
  have h1 := (time_le_tubeMass ε τ u d).trans (hK u hu1 d hd)
  have hfin : volume W ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (by simp)
  have hS : MeasurableSet (prim f ⁻¹' Ioc p (p+b)) :=
    (prim_cont hD.cont).measurable measurableSet_Ioc
  -- positions in the tube are carried to times in the tube
  have h2 : densLaw f (prim f ⁻¹' Ioc p (p+b) ∩ tubeSet a T X B) ≤
      ENNReal.ofReal (b*volume.real W) := by
    have hae : ∀ᵐ x ∂densLaw f, x ∈ Icc (0:ℝ) 1 ∧ 0 < f x := by
      have h3 : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
      have h4 : ∀ᵐ x ∂densLaw f, 0 < f x := by
        rw [densLaw, ae_withDensity_iff (hD.cont.measurable.ennreal_ofReal)]
        exact Eventually.of_forall fun x hx => by simpa using hx
      filter_upwards [h3, h4] with x h3 h4 using ⟨Ioc_subset_Icc_self h3, h4⟩
    let V := (fun t => (t-p)/b) ⁻¹' W
    have h5 : densLaw f (prim f ⁻¹' Ioc p (p+b) ∩ tubeSet a T X B) ≤ densLaw f (prim f ⁻¹' V) := by
      refine measure_mono_ae ?_
      filter_upwards [hae] with x hx hm
      obtain ⟨hm1, hm2⟩ := hm
      have hm1 : prim f x ∈ Ioc p (p+b) := hm1
      change (prim f x - p)/b ∈ W
      refine ⟨⟨div_pos (by linarith [hm1.1]) hb, ?_⟩, ?_⟩
      · rw [div_le_one hb]; linarith [hm1.2]
      · change |preState ε τ _ - u _| ≤ d
        rw [hgap x hx.1 hx.2 hm1, hs, ← div_div, abs_div, abs_of_pos hℓ]
        exact div_le_div_of_nonneg_right hm2 hℓ.le
    refine h5.trans ((Measure.le_map_apply (prim_cont hD.cont).aemeasurable V).trans ?_)
    rw [hD.map]
    refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
    have h6 : V = (fun t => t + -p) ⁻¹' ((fun t => b⁻¹*t) ⁻¹' W) := by
      ext t; simp only [V, mem_preimage]; rw [div_eq_inv_mul, sub_eq_add_neg]
    rw [h6, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hb.ne'), inv_inv,
      abs_of_pos hb, ENNReal.ofReal_mul hb.le, ofReal_measureReal hfin]
  have h0 : 0 ≤ K*d := measureReal_nonneg.trans h1
  refine ENNReal.toReal_le_of_le_ofReal ?_ ((tubeMeasure_le ha0 T f X B hS).trans ?_)
  · have : 0 ≤ K := nonneg_of_mul_nonneg_left h0 (by unfold d; positivity)
    positivity
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc T^2/a*(b*volume.real W) ≤ T^2/a*(b*(K*d)) := by gcongr
    _ = _ := by
        rw [hs]; unfold d
        field_simp
        rw [hsq]
        ring

/-- The tube mass of an interval of positions, as an integral. -/
theorem tube_integral (hD : Dens f g) (ha : 0 < a) (T : ℝ) (X : Fin n → ℝ) (B : Bins)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    T * ∫ x in l..r, tri a (gap X B x/T) * (T*f x) = (tubeMeasure a T f X B).real (Ioc l r) := by
  have := hD.prob
  let φ (x : ℝ) := T^2*tri a (gap X B x/T)
  have hφm : Measurable φ :=
    ((continuous_tri a).measurable.comp ((measurable_gap X B).div_const T)).const_mul _
  have hφ0 (x) : 0 ≤ φ x := mul_nonneg (sq_nonneg _) (tri_ge_zero ha _)
  have hφ1 (x) : φ x ≤ T^2*(1/a) := by
    refine mul_le_mul_of_nonneg_left ((tri_le_ind ha _).trans ?_) (sq_nonneg _)
    refine mul_le_of_le_one_right (by positivity) ?_
    exact indicator_le_self' (fun _ _ => zero_le_one) _
  have hi : Integrable φ ((densLaw f).restrict (Ioc l r)) :=
    Integrable.of_bound hφm.aestronglyMeasurable (T^2*(1/a))
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hφ0 x)]; exact hφ1 x)
  have h1 : (tubeMeasure a T f X B).real (Ioc l r) = ∫ x in Ioc l r, φ x ∂densLaw f := by
    rw [measureReal_def, tubeMeasure, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hφ0),
      ENNReal.toReal_ofReal (integral_nonneg hφ0)]
  rw [h1, densLaw, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (hD.cont.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _
      measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hl hr),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlr]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [φ, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hD.nonneg x)]
  ring

/-- The integral over positions is at most the tube mass of any window of times that contains
them. -/
theorem tube_integral_le (hD : Dens f g) (ha : 0 < a) (T : ℝ) (X : Fin n → ℝ) (B : Bins)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hp : p ≤ prim f l) (hq : prim f r ≤ d) :
    T * ∫ x in l..r, tri a (gap X B x/T) * (T*f x) ≤ tubeTime a T f X B (Ioc p d) := by
  have := tubeMeasure_finite hD ha T X B
  rw [tube_integral hD ha T X B hl hlr hr, tubeTime]
  have h0 : tubeMeasure a T f X B (prim f ⁻¹' {p}) = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [← Measure.map_apply (prim_cont hD.cont).measurable (measurableSet_singleton p), hD.map]
    exact measure_singleton p
  have h1 : Ioc l r ⊆ prim f ⁻¹' Ioc p d ∪ prim f ⁻¹' {p} := by
    intro x hx
    rcases (hp.trans (hD.mono hx.1.le)).eq_or_lt with h | h
    · exact .inr h.symm
    · exact .inl ⟨h, (hD.mono hx.2).trans hq⟩
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_def (s := prim f ⁻¹' {p}), h0, ENNReal.toReal_zero, add_zero]

end OracleCount.SharpCount
