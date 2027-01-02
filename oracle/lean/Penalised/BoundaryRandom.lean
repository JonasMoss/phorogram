module
public import Penalised.BoundaryHeight
import Penalised.DKW
import Mathlib.Tactic

/-! Simultaneous control within a fixed boundary window. Small windows use
a local empirical-process inequality. For larger windows the global DKW
bound suffices. Neither estimate requires positivity of the density. -/
open MeasureTheory Set Filter ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {f : ℝ → ℝ} {n : ℕ}

private theorem mass_interval (hf : H1Density f) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
    prim (ext f) r - prim (ext f) l = ∫ t in l..r, f t := by
  rw [prim_sub hf.dens.cont]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hlr] at ht
  exact ext_eq (Icc_subset_Icc hl hr ht)

private theorem law_interval (hf : H1Density f) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
    (densLaw f).real (Ico l r) = ∫ t in l..r, f t := by
  rw [← hf.law_ext, measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico]
  have he : (Ico l r ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc l r := by
    filter_upwards [Measure.ae_ne volume l, Measure.ae_ne volume r] with x hx hx'
    refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
    exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, hl.trans_lt h.1, h.2.trans hr⟩
  rw [Measure.restrict_congr_set he, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hf.dens.nonneg) hf.dens.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hlr, ← prim_sub hf.dens.cont,
    mass_interval hf hl hr hlr]

private theorem large_window (hf : H1Density f) [NeZero n] (w z : ℝ) (hw : 0 < w) :
    ∃ U : (Fin n → ℝ) → ℝ, Integrable (fun X => (U X)^2) (iidLaw (densLaw f) n) ∧
      (∫ X, (U X)^2 ∂iidLaw (densLaw f) n) ≤ 4/(n:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, BoundaryNoise X f w z (U X) := by
  have := hf.prob
  have hi : Integrable (fun X : Fin n → ℝ => discrepancy (densLaw f) X ^ 2)
      (iidLaw (densLaw f) n) := by
    unfold iidLaw
    refine (integrable_const 1).mono'
      ((measurable_discrepancy _).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with X
    have h₀ : 0 ≤ discrepancy (densLaw f) X := kolmogorovSmirnovDist_nonneg _ _
    have h₁ : discrepancy (densLaw f) X ≤ 1 := kolmogorovSmirnovDist_le_one _ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  refine ⟨fun X => 2 * discrepancy (densLaw f) X, ?_, ?_, ?_⟩
  · simp only [mul_pow]
    exact hi.const_mul _
  · simp only [mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (discrepancy_second (n := n) (densLaw f))
      (by norm_num : 0 ≤ (2:ℝ)^2)).trans_eq (by ring)
  · filter_upwards with X l r hl hr _ _ hw'
    have hlr := sub_nonneg.mp (hw.le.trans hw')
    rw [← law_interval hf hl hr hlr]
    exact sampleMass_sub_le_discrepancy _ X hlr

open SharpRisk

theorem boundary_random (hf : H1Density f) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (w z : ℝ), 0 < w → 1 ≤ n*w → z ∈ Icc (0:ℝ) 1 →
      ∃ U : (Fin n → ℝ) → ℝ, Integrable (fun X => (U X)^2) (iidLaw (densLaw f) n) ∧
        (∫ X, (U X)^2 ∂iidLaw (densLaw f) n) ≤ K*w/n ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, BoundaryNoise X f w z (U X) := by
  obtain ⟨M,hM,hmax⟩ := window_pairs
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let S := 2 + ∫ t in (0:ℝ)..1, g t ^ 2
  have hS : 2 ≤ S := le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _))
  let K := max (48*S) (√M*(6*S+1))
  have hK : 48*S ≤ K := le_max_left _ _
  refine ⟨K,by linarith,?_⟩
  intro n w z hw hnw hz
  have hn : 0 < n := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hnw
    norm_num at hnw
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases hbig : 1 ≤ 12*S*w
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨U,hi,hm,hu⟩ := large_window (n := n) hf w z hw
    exact ⟨U,hi,hm.trans (div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_right hK hw.le]) hn'.le),hu⟩
  have hn₂ : 2 ≤ n := by
    by_contra! he
    have hh : n = 1 := by omega
    rw [hh, Nat.cast_one,one_mul] at hnw
    nlinarith
  let p := max 0 (z-3*w)
  let q := min 1 (z+3*w)
  have hp : 0 ≤ p := le_max_left _ _
  have hq : q ≤ 1 := min_le_left _ _
  have hpq : p ≤ q := (max_le hz.1 (by linarith : z-3*w ≤ z)).trans
    (le_min hz.2 (by linarith))
  have hlen : q-p ≤ 6*w := by
    unfold p q
    linarith [min_le_right (1:ℝ) (z+3*w),le_max_right (0:ℝ) (z-3*w)]
  have hs : prim (ext f) q - prim (ext f) p ≤ S*(6*w) :=
    (dens_mass_le hf.dens hp hpq hq).trans (mul_le_mul_of_nonneg_left hlen (by linarith : 0 ≤ S))
  have hu : 0 ≤ prim (ext f) q - prim (ext f) p := sub_nonneg.mpr (hf.dens.mono hpq)
  obtain ⟨V,_,hv,hi,hm,hb⟩ := hmax _ g hf.dens n hn₂ p q hp hpq hq (by linarith)
  rw [hf.law_ext] at hi hm hb
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  obtain ⟨hi',hm'⟩ := mean_sqrt hi hv (by positivity) hm
  refine ⟨fun X => √(√(V X)) / n,?_,?_,?_⟩
  · simp only [div_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact hi'.div_const _
  · simp only [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [integral_div]
    have he : n*(prim (ext f) q - prim (ext f) p)+1 ≤ (6*S+1)*(n*w) := by
      linarith [mul_le_mul_of_nonneg_left hs hn'.le]
    calc
      _ ≤ √M*((6*S+1)*(n*w))/(n:ℝ)^2 :=
        div_le_div_of_nonneg_right (hm'.trans (mul_le_mul_of_nonneg_left he
          (Real.sqrt_nonneg _))) (sq_nonneg _)
      _ = √M*(6*S+1)*w/n := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · filter_upwards [hb] with X hX l r hl hr hl' hr' hlen'
    have hlr := sub_nonneg.mp (hw.le.trans hlen')
    have he := hX l r (max_le hl hl') hlr (le_min hr hr')
    rw [← mass_interval hf hl hr hlr, le_div_iff₀ hn',mul_comm,
      ← abs_of_pos hn',← abs_mul]
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,← pow_mul]
    exact he

end OracleCount.Penalised
