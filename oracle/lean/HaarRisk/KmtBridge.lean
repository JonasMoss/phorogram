module
public import HaarRisk.BridgeLaw
public import Mathlib.Probability.BrownianMotion.Basic

/-! A standard bridge with measurable coordinates from a Brownian motion whose coordinates
are only almost everywhere measurable. Measurable versions are taken at rational times and
extended by limits, so that one null set serves every time simultaneously. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The unit interval inside the time axis of Brownian motion. -/
def clamp (t : ℝ) : ℝ≥0 := min t.toNNReal 1

theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (clamp t : ℝ) = t := by
  rw [clamp,NNReal.coe_min,Real.coe_toNNReal _ ht.1,NNReal.coe_one,min_eq_left ht.2]

theorem clamp_mem (t : ℝ) : (clamp t : ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨(clamp t).2,by exact_mod_cast min_le_right t.toNNReal 1⟩

theorem clamp_continuous : Continuous clamp := continuous_real_toNNReal.min continuous_const

/-- The bridge of a Brownian motion on the unit interval, held constant outside it. -/
def rawBridge (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := W (clamp t) ω - clamp t * W 1 ω

theorem rawBridge_gaussian (h : IsPreBrownianReal W P) : IsGaussianProcess (rawBridge W) P := by
  classical
  refine h.isGaussianProcess.of_isGaussianProcess fun t => ⟨{clamp t,1},
    { toFun x := x ⟨clamp t,by simp⟩ - clamp t * x ⟨1,by simp⟩
      map_add' x y := by simp only [Pi.add_apply]; ring
      map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
    fun ω => rfl⟩

theorem rawBridge_mean (h : IsPreBrownianReal W P) (t : ℝ) : (∫ ω, rawBridge W t ω ∂P) = 0 := by
  unfold rawBridge
  rw [integral_sub (h.integrable_eval _) ((h.integrable_eval _).const_mul _),
    integral_const_mul,h.integral_eval,h.integral_eval,mul_zero,sub_zero]

theorem rawBridge_cov (h : IsPreBrownianReal W P) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : cov[rawBridge W s,rawBridge W t; P] = min s t - s*t := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hm (r : ℝ≥0) : MemLp (W r) 2 P :=
    (h.isGaussianProcess.hasGaussianLaw_eval r).memLp (by simp)
  have hc (a : ℝ) : MemLp (fun ω => a * W 1 ω) 2 P := (hm 1).const_mul a
  have e (r : ℝ) : rawBridge W r = W (clamp r) - fun ω => (clamp r:ℝ) * W 1 ω := rfl
  have hs1 : clamp s ≤ 1 := min_le_right _ _
  have ht1 : clamp t ≤ 1 := min_le_right _ _
  rw [e,e,covariance_sub_left (hm _) (hc _) ((hm _).sub (hc _)),
    covariance_sub_right (hm _) (hm _) (hc _),covariance_sub_right (hc _) (hm _) (hc _),
    covariance_const_mul_right,covariance_const_mul_left,covariance_const_mul_left,
    covariance_const_mul_right,h.covariance_eval,h.covariance_eval,h.covariance_eval,
    h.covariance_eval,min_eq_left hs1,min_eq_right ht1,min_self,NNReal.coe_min,
    clamp_of_mem hs,clamp_of_mem ht,NNReal.coe_one]
  ring

omit [MeasurableSpace Ω] in
theorem rawBridge_continuous {ω : Ω} (h : Continuous (W · ω)) :
    Continuous fun t => rawBridge W t ω :=
  (h.comp clamp_continuous).sub ((NNReal.continuous_coe.comp clamp_continuous).mul
    continuous_const)

theorem rawBridge_aemeasurable (h : IsPreBrownianReal W P) (t : ℝ) :
    AEMeasurable (rawBridge W t) P := (h.aemeasurable _).sub ((h.aemeasurable 1).const_mul _)

/-- A rational sequence tending to the given time. -/
def ratTime (t : ℝ) (j : ℕ) : ℚ := (⌊(clamp t:ℝ)*j⌋₊ : ℚ)/j

theorem ratTime_tendsto {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun j => (ratTime t j : ℝ)) atTop (𝓝 t) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht.1).comp tendsto_natCast_atTop_atTop
  simpa only [ratTime,clamp_of_mem ht,Rat.cast_div,Rat.cast_natCast,Function.comp_def] using h

/-- Everywhere measurable coordinates with one exceptional null set for all times. -/
theorem exists_bridge (h : IsBrownianReal W P) :
    ∃ B : ℝ → Ω → ℝ, StandardBridge P B ∧ ∀ᵐ ω ∂P, (∀ t ∈ Icc (0:ℝ) 1, B t ω = rawBridge W t ω) ∧
      ContinuousOn (fun t => B t ω) (Icc 0 1) ∧ B 0 ω = 0 := by
  have hp := h.toIsPreBrownianReal
  let V : ℚ → Ω → ℝ := fun q => (rawBridge_aemeasurable hp (q:ℝ)).mk _
  have hV : ∀ᵐ ω ∂P, ∀ q : ℚ, rawBridge W q ω = V q ω :=
    ae_all_iff.mpr fun q => (rawBridge_aemeasurable hp (q:ℝ)).ae_eq_mk
  let B : ℝ → Ω → ℝ := fun t ω => limsup (fun j => V (ratTime (clamp t) j) ω) atTop
  have hB : ∀ᵐ ω ∂P, ∀ t, B t ω = rawBridge W t ω := by
    filter_upwards [hV,h.cont] with ω hv hc t
    have hl := ((rawBridge_continuous hc).tendsto (clamp t)).comp (ratTime_tendsto (clamp_mem t))
    have he : clamp (clamp t) = clamp t := NNReal.coe_injective (clamp_of_mem (clamp_mem t))
    have hr : rawBridge W (clamp t) ω = rawBridge W t ω := by unfold rawBridge; rw [he]
    rw [← hr,← hl.limsup_eq]
    simp only [B,Function.comp_def,hv]
  refine ⟨B,⟨(rawBridge_gaussian hp).congr fun t => ?_,
    fun t => Measurable.limsup fun j => (rawBridge_aemeasurable hp _).measurable_mk,
    fun t _ => ?_,fun s hs t ht => ?_⟩,?_⟩
  · filter_upwards [hB] with ω hω using (hω t).symm
  · rw [← rawBridge_mean hp t]
    exact integral_congr_ae (hB.mono fun ω hω => hω t)
  · rw [← rawBridge_cov hp hs ht]
    have he (r : ℝ) : B r =ᵐ[P] rawBridge W r := hB.mono fun ω hω => hω r
    unfold covariance
    rw [integral_congr_ae (he s),integral_congr_ae (he t)]
    refine integral_congr_ae ?_
    filter_upwards [hB] with ω hω
    rw [hω s,hω t]
  filter_upwards [hB,h.cont,hp.eval_zero_ae_eq_zero] with ω hω hc h0
  refine ⟨fun t _ => hω t,?_,?_⟩
  · simp only [hω]
    exact (rawBridge_continuous hc).continuousOn
  · rw [hω,rawBridge]
    have : clamp 0 = 0 := by simp [clamp]
    rw [this,h0]; simp

end OracleCount.HaarRisk
