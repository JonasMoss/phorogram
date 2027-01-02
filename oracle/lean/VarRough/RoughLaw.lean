module

public import VarRough.RoughZoom
public import VarRough.LawClose
public import CountClt.LimitZoom
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

/-! # The data in a window near a point

In the units of φ the sample from the rough density f has almost the law of a sample from φ
(`Model.law_close`). The densities differ by a factor 1 + o(w) in a window of length w, and the
window has order n w observations. So the bound of `exists_change` is of order n w³ o(1). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open OracleCount.CLT GeneralPilot

variable {f φ γ F G : ℝ → ℝ} {a x c d s t lam : ℝ} {u v : ℕ → ℝ}

/-- Integrals with respect to the law with density f. -/
theorem densLaw_integral (hf : Measurable f) (h0 : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ f y) {S : Set ℝ}
    (hS : MeasurableSet S) (hS1 : S ⊆ Ioc 0 1) (g : ℝ → ℝ) :
    ∫ y in S, g y ∂densLaw f = ∫ y in S, f y*g y := by
  rw [densLaw, restrict_withDensity hS, Measure.restrict_restrict hS, inter_eq_left.mpr hS1,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hS fun y hy => ?_
  rw [ENNReal.toReal_ofReal (h0 y (Ioc_subset_Icc_self (hS1 hy))), smul_eq_mul]

theorem densLaw_set (hf : Measurable f) (h0 : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ f y)
    [IsProbabilityMeasure (densLaw f)] {S : Set ℝ} (hS : MeasurableSet S) (hS1 : S ⊆ Ioc 0 1) :
    (densLaw f).real S = ∫ y in S, f y := by
  have h := densLaw_integral hf h0 hS hS1 fun _ => 1
  simpa using h

theorem integral_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (bX : ∀ w, |X w| ≤ 1) :
    (∫ w, X w ∂μ) + 1 = ∫ r in Ioc (0:ℝ) 2, μ.real {w | r-1 ≤ X w} := by
  have i : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ bX)
  have i1 : Integrable (X + fun _ => (1:ℝ)) μ := i.add (integrable_const 1)
  have h1 := i1.integral_eq_integral_Ioc_meas_le (M := 2)
    (ae_of_all _ fun w => by
      have := (abs_le.mp (bX w)).1
      change 0 ≤ X w + 1; linarith)
    (ae_of_all _ fun w => by
      have := (abs_le.mp (bX w)).2
      change X w + 1 ≤ 2; linarith)
  have h2 : ∫ w, (X w + 1) ∂μ = (∫ w, X w ∂μ) + 1 := by
    rw [integral_add i (integrable_const _)]; simp
  rw [← h2]
  refine h1.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  change μ.real {w | r ≤ X w + 1} = μ.real {w | r-1 ≤ X w}
  congr 1; ext w; simp only [mem_setOf_eq, sub_le_iff_le_add]

theorem shift_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} :
    IntegrableOn (fun r => μ.real {w | r-1 ≤ X w}) (Ioc (0:ℝ) 2) := by
  have h1 : Antitone fun r : ℝ => μ.real {w | r-1 ≤ X w} := fun r q hrq =>
    measureReal_mono fun w (hw : q-1 ≤ X w) => show r-1 ≤ X w by linarith
  exact (h1.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Means of bounded statistics are close if their laws are close. -/
theorem integral_close {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (bX : ∀ w, |X w| ≤ 1) (bY : ∀ w, |Y w| ≤ 1) {ε : ℝ}
    (h : ∀ r, |μ.real {w | r ≤ X w} - ν.real {w | r ≤ Y w}| ≤ ε) :
    |(∫ w, X w ∂μ) - ∫ w, Y w ∂ν| ≤ 2*ε := by
  have e : (∫ w, X w ∂μ) - ∫ w, Y w ∂ν = ((∫ w, X w ∂μ) + 1) - ((∫ w, Y w ∂ν) + 1) := by ring
  rw [e, integral_shift hX bX, integral_shift hY bY, ← integral_sub shift_integrable shift_integrable]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 2)
    (f := fun r => μ.real {w | r-1 ≤ X w} - ν.real {w | r-1 ≤ Y w}) (C := ε)
    (by simp) fun r _ => h (r-1)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  simp; ring

/-- **The laws of the data.** -/
theorem Model.law_close (hM : Model f a x c d s t φ γ F G) (hf : H1Density f) (hfc : Continuous f)
    (hR : RoughOn F G φ γ (fun n => t+s*u n) fun n => t+s*v n) (hs : NearSeq x lam u v)
    (hl : 0 < lam) (hc : ∀ᶠ n in atTop, c < u n ∧ v n < d) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∀ᶠ n : ℕ in atTop, ∀ E, MeasurableSet[countField (Ico (t+s*u n) (t+s*v n))] E →
      |(poissonSample (densLaw f) n).real (zoom t s ⁻¹' E) -
        (poissonSample (densLaw φ) n).real E| ≤ ϑ := by
  have hφ := hM.smooth
  have := hφ.prob
  have := hf.prob
  have hs0 := hM.pos
  obtain ⟨_, m, C, -, hm, hC, hb⟩ := hφ.bounds
  obtain ⟨K, hK, hr⟩ := hs.ratio hl
  let A := 5*C*(s*(2*lam))^3/m^2
  have hA : 0 < A := by positivity
  obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ Real.exp (A*ε^2) ≤ 1 + ϑ^2 := by
    have h1 : Tendsto (fun e : ℝ => Real.exp (A*e^2)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun e : ℝ => Real.exp (A*e^2) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨e, h2, h3⟩ := ((h1.eventually_lt_const (show 1 < 1 + ϑ^2 by
      linarith [pow_pos hϑ 2])).and self_mem_nhdsWithin).exists
    exact ⟨e, h3, h2.le⟩
  have hw := hs.width
  filter_upwards [hR.near ε hε, hr, hc, eventually_gt_atTop 0,
    hs.len.eventually_le_const (show lam < 2*lam by linarith),
    hw.eventually_le_const (show 0 < m/(s*ε) by positivity),
    hw.eventually_le_const (show 0 < 1/(2*(C*s)) by positivity)]
    with n h1 ⟨h2, _⟩ ⟨h3, h4⟩ hn h5 h6 h7 E hE
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set w := v n - u n
  have hw0 : 0 < w := sub_pos.mpr h2
  have hsw : (t+s*v n) - (t+s*u n) = s*w := by simp only [w]; ring
  have huv : t+s*u n < t+s*v n := by linarith [mul_pos hs0 hw0]
  have l1 : 0 < t+s*u n := by
    have : s*c < s*u n := by gcongr
    linarith [hM.low']
  have l2 : t+s*v n ≤ 1 := by
    have : s*v n ≤ s*d := by gcongr
    linarith [hM.high']
  set W := Ico (t+s*u n) (t+s*v n)
  have hW01 : W ⊆ Ioc 0 1 := fun z hz => ⟨l1.trans_le hz.1, hz.2.le.trans l2⟩
  have hWm : MeasurableSet W := measurableSet_Ico
  have hφ0 : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ φ y := fun y hy => (hφ.pos hy).le
  have hmass : (densLaw φ).real W ≤ C*(s*w) := by
    rw [densLaw_mass hφ.sloped.h1 l1.le huv.le l2, ← hsw]
    have := intervalIntegral.integral_mono_on (μ := volume) huv.le (hφ.cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := C)) fun z hz => (hb z ⟨l1.le.trans hz.1, hz.2.trans l2⟩).2.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hP : (densLaw φ).real W ≤ 1/2 := by
    refine hmass.trans ?_
    rw [le_div_iff₀ (by positivity)] at h7
    linarith
  let θ := ε*(s*w)/m
  have hθ : θ ≤ 1 := by
    rw [div_le_one hm]
    rw [le_div_iff₀ (by positivity)] at h6; linarith
  have hσ : ∀ z ∈ W, |F z/φ z - 1| ≤ θ := by
    intro z hz
    have hz1 := Ioc_subset_Icc_self (hW01 hz)
    have hp := hφ.pos hz1
    have e : F z/φ z - 1 = (F z - φ z)/φ z := by field_simp
    rw [e, abs_div, abs_of_pos hp]
    have := h1 z ⟨hz.1, hz.2.le⟩
    rw [hsw] at this
    exact div_le_div₀ (by positivity) this hm (hb z hz1).1
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have hT3 : ((n:ℝ)^(1/3:ℝ))^3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_change (P := densLaw φ) (σ := fun z => F z/φ z) hWm hP
    (hM.cont.measurable.div hφ.cont.measurable) hθ hσ (r := n) hϑ (by
      refine (Real.exp_le_exp.mpr ?_).trans hε1
      have h8 : (n:ℝ)*w^3 ≤ (2*lam)^3 := by
        have := pow_le_pow_left₀ (by positivity) h5 3
        rwa [mul_pow, hT3] at this
      calc ((n:ℝ≥0):ℝ)*(5*θ^2*(densLaw φ).real W) ≤ n*(5*θ^2*(C*(s*w))) := by
            rw [NNReal.coe_natCast]; gcongr
        _ = 5*C*s^3/m^2*ε^2*(n*w^3) := by simp only [θ]; ring
        _ ≤ 5*C*s^3/m^2*ε^2*(2*lam)^3 := by gcongr
        _ = A*ε^2 := by simp only [A]; ring)
  have hz : Measurable fun y : ℝ => t + s*y := by fun_prop
  have hlaw : poissonSample Q n E = poissonSample (densLaw f) n (mapBatch (fun y => t+s*y) ⁻¹' E) :=
    move_law Q (densLaw f) n n hz hWm (fun S hS hSW => by
      congr 1
      have hpre : (fun y => t+s*y) ⁻¹' S ⊆ Ico (u n) (v n) := fun y hy => by
        have := hSW hy
        constructor
        · have h8 : t+s*u n ≤ t+s*y := this.1
          exact le_of_mul_le_mul_left (by linarith) hs0
        · have h8 : t+s*y < t+s*v n := this.2
          exact lt_of_mul_lt_mul_left (by linarith) hs0.le
      have hpre1 : (fun y => t+s*y) ⁻¹' S ⊆ Ioc 0 1 := fun y hy => by
        have := hpre hy
        exact ⟨hM.low.trans_lt (h3.trans_le this.1), (this.2.trans h4).le.trans hM.high⟩
      rw [hQ1 S hS hSW, densLaw_integral hφ.cont.measurable hφ0 hS (hSW.trans hW01),
        densLaw_set hfc.measurable hf.nonneg (hz hS) hpre1]
      have e1 : ∫ z in S, φ z*(F z/φ z) = ∫ z in S, F z :=
        setIntegral_congr_fun hS fun z hz => by
          have := (hφ.pos (Ioc_subset_Icc_self (hW01 (hSW hz)))).ne'
          field_simp
      have e2 : ∫ y in (fun y => t+s*y) ⁻¹' S, f y =
          ∫ y, s*(S.indicator F (t+s*y)) := by
        rw [← integral_indicator (hz hS)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        by_cases hy : t+s*y ∈ S
        · have h9 := hpre (show y ∈ (fun y => t+s*y) ⁻¹' S from hy)
          simp only [indicator_of_mem hy, indicator_of_mem (show y ∈ (fun y => t+s*y) ⁻¹' S from hy)]
          exact hM.target y ⟨h3.le.trans h9.1, (h9.2.trans h4).le⟩
        · simp only [indicator_of_notMem hy,
            indicator_of_notMem (show y ∉ (fun y => t+s*y) ⁻¹' S from hy), mul_zero]
      rw [e1, e2, integral_const_mul, ← integral_indicator hS]
      have e3 := Measure.integral_comp_mul_left (fun z => S.indicator F (t+z)) s
      rw [integral_add_left_eq_self (fun z => S.indicator F z) t, abs_of_pos (inv_pos.mpr hs0),
        smul_eq_mul] at e3
      rw [e3]; field_simp) hE
  have hE' := countField_le _ _ hE
  have h9 := hQ2 E hE'
  have e : (poissonSample (densLaw f) n).real (zoom t s ⁻¹' E) = (poissonSample Q n).real E := by
    rw [measureReal_def, measureReal_def, hlaw]; rfl
  rw [e]; exact h9

end OracleCount.VarRough
