module

public import TautString.Limit
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The constant of the taut string

`tautG` is 4^{2/3} ∫ 4u p(u) du over u > 0, with p = `upProb`. The integral is finite
(`upProb_integrable`) and the constant is positive (`tautG_pos`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk MeshExcess

variable {K l : ℕ} {u : ℝ}

/-- **The constant** G of the taut string histogram. -/
def tautG : ℝ := 4^(2/3:ℝ) * ∫ u in Ioi (0:ℝ), 4*u*upProb u

theorem upProb_pow (hu : 1 ≤ u) : upProb u ≤ 96*tailC*u^(-5:ℝ) := by
  have h0 : 0 < u := by linarith
  have h1 : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr hu
  have h2 : (⌊u⌋₊:ℝ) ≤ u := Nat.floor_le h0.le
  have h3 : u/2 ≤ ⌊u⌋₊ := by
    have h4 := Nat.lt_floor_add_one u
    have h5 : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h1
    linarith
  refine (upProb_decay h1 h2).trans ?_
  have ht : 0 < tailC := by norm_num [tailC]
  calc 3*(tailC/(⌊u⌋₊:ℝ)^5) ≤ 3*(tailC/(u/2)^5) := by gcongr
    _ = _ := by
      rw [Real.rpow_neg h0.le, show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      field_simp; norm_num

/-- The second moment of the limit law is finite. -/
theorem upProb_integrable : IntegrableOn (fun u => u*upProb u) (Ioi 0) := by
  have hm : Measurable fun u => u*upProb u := measurable_id.mul upProb_anti.measurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h := upProb_mem u
    rw [Real.norm_of_nonneg (mul_nonneg hu.1.le h.1)]
    nlinarith [hu.1, hu.2, h.1, h.2]
  · refine ((integrableOn_Ioi_rpow_of_lt (show (-4:ℝ) < -1 by norm_num) one_pos).const_mul
      (96*tailC)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu : 1 < u := hu
    have h0 : 0 < u := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg h0.le (upProb_mem u).1)]
    calc _ ≤ u*(96*tailC*u^(-5:ℝ)) := mul_le_mul_of_nonneg_left (upProb_pow hu.le) h0.le
      _ = 96*tailC*(u^(1:ℝ)*u^(-5:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add h0]; norm_num

/-- The right side also wins with positive probability for some positive slope. -/
theorem upProb_pos : ∃ u : ℝ, 0 < u ∧ 0 < upProb u := by
  obtain ⟨K, h1, hK⟩ := ((tail_tendsto.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)).and
    (eventually_gt_atTop 0)).exists
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨η, hη, h2⟩ := gap hK 0 (show (0:ℝ) < 1/4 by norm_num)
  let u := min (1/4) (η/(4*K))
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu1 : u ≤ 1/4 := min_le_left _ _
  have hu2 : 4*K*u ≤ η := by
    have : u ≤ η/(4*K) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  refine ⟨u, hu, ?_⟩
  have h3 : winProb K 0 - 1/4 ≤ winProb K u := by
    refine le_of_tendsto_of_tendsto ((win_tendsto hK 0).sub_const _) (win_tendsto hK u) ?_
    filter_upwards [h2, eventually_gt_atTop 0] with l h4 hl
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    have h5 : {g | Beat 0 (hill (K*l) l 0 g) (K*l)} ⊆ {g | Beat 0 (hill (K*l) l u g) (K*l)} ∪
        {g | BeatEq (-η) (hill (K*l) l 0 g) (K*l) ∧ ¬ Beat η (hill (K*l) l 0 g) (K*l)} := by
      intro g hg
      by_cases h6 : Beat η (hill (K*l) l 0 g) (K*l)
      · left
        obtain ⟨j, hj, h7⟩ := h6
        refine ⟨j, hj, fun i hi => ?_⟩
        have h8 := h7 i hi
        rw [Finset.mem_Ioc] at hj
        simp only [hill] at h8 ⊢
        have h9 : ((j:ℝ) - (K*l:ℕ))/l - ((i:ℝ) - (K*l:ℕ))/l ≤ 2*K := by
          have : (j:ℝ) ≤ 2*(K*l) := by exact_mod_cast hj.2
          rw [← sub_div, div_le_iff₀ hl']
          linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
        nlinarith
      · obtain ⟨j, hj, h7⟩ := hg
        exact .inr ⟨⟨j, hj, fun i hi => by linarith [h7 i hi]⟩, h6⟩
    have h6 := (measureReal_mono (μ := gaussLaw) h5).trans (measureReal_union_le _ _)
    change cross K l 0 - 1/4 ≤ cross K l u
    change cross K l 0 ≤ cross K l u + _ at h6
    linarith [h4.1]
  have h4 := win_neg hK 0
  rw [neg_zero] at h4
  have h5 := (abs_le.mp (up_window (u := u) hK (by rw [abs_of_pos hu]; linarith))).1
  linarith

/-- **The constant is positive.** -/
theorem tautG_pos : 0 < tautG := by
  obtain ⟨v, hv, hv'⟩ := upProb_pos
  refine mul_pos (by positivity) ?_
  have hi : IntegrableOn (fun u => 4*u*upProb u) (Ioi 0) := by
    refine (upProb_integrable.const_mul 4).congr (ae_of_all _ fun u => ?_)
    exact (mul_assoc _ _ _).symm
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hi]
  · refine lt_of_lt_of_le ?_ (measure_mono (show Ioo 0 v ⊆ _ from fun u hu => ?_))
    · rw [Real.volume_Ioo]; simpa using hv
    · refine ⟨?_, hu.1⟩
      have := hv'.trans_le (upProb_anti hu.2.le)
      have := hu.1
      exact (by positivity : (0:ℝ) < 4*u*upProb u).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu : 0 < u := hu
    exact mul_nonneg (by linarith) (upProb_mem u).1

end OracleCount.TautString
