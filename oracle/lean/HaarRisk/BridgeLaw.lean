module
public import HaarRisk.WhiteLocalization

/-! Add a fresh independent endpoint to a Brownian bridge and change its clock. -/
open MeasureTheory ProbabilityTheory Set
open scoped Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

structure StandardBridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → ℝ) : Prop where
  gaussian : IsGaussianProcess X μ
  measurable : ∀ t, Measurable (X t)
  centered : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, X t ω ∂μ) = 0
  cov : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, cov[X s,X t; μ] = min s t - s*t

def bridgeTime (f : ℝ → ℝ) (t : ℝ) := prim (ext f) (whiteEnd t)

def bridgeProcess {Ω : Type*} (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (m t : ℝ) (p : Ω × ℝ) :=
  (X (bridgeTime f t) p.1 + bridgeTime f t * p.2) / √m

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
  {f : ℝ → ℝ} {m : ℝ}

theorem bridgeTime_mem (hf : H1Density f) (t : ℝ) : bridgeTime f t ∈ Icc (0:ℝ) 1 :=
  ⟨(prim_zero (f := ext f)).symm.trans_le (hf.dens.mono (whiteEnd_mem t).1),
    (hf.dens.mono (whiteEnd_mem t).2).trans_eq hf.dens.prim_one⟩

theorem measurable_bridgeProcess (h : StandardBridge μ X) (f : ℝ → ℝ) (m : ℝ) :
    Measurable (fun p t => bridgeProcess X f m t p) := by
  apply Measurable.of_eval
  intro t
  exact (((h.measurable _).comp measurable_fst).add
    (measurable_const.mul measurable_snd)).div_const _

private theorem StandardBridge.gp (h : StandardBridge μ X) (f : ℝ → ℝ) (m : ℝ) :
    IsGaussianProcess (bridgeProcess X f m) (μ.prod (gaussianReal 0 1)) := by
  constructor
  intro J
  let Y := fun ω => J.restrict (fun t => X (bridgeTime f t) ω)
  have hy : HasGaussianLaw Y μ := (h.gaussian.comp_right (bridgeTime f)).hasGaussianLaw J
  have hm : Measurable Y := Measurable.of_eval (fun i => h.measurable _)
  have hz : HasGaussianLaw (Prod.map Y (id : ℝ → ℝ)) (μ.prod (gaussianReal 0 1)) := by
    refine ⟨(hm.prodMap measurable_id).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map μ _ hm measurable_id, Measure.map_id]
    have := hy.isGaussian_map
    infer_instance
  let L : (J → ℝ) × ℝ →L[ℝ] (J → ℝ) :=
    (√m)⁻¹ • (ContinuousLinearMap.fst ℝ _ _ +
      (ContinuousLinearMap.snd ℝ _ _).smulRight (fun j : J => bridgeTime f j))
  refine (hz.map L).congr (ae_of_all _ fun p => ?_)
  ext i
  change (√m)⁻¹ * (X (bridgeTime f i) p.1 + p.2 * bridgeTime f i) =
    (X (bridgeTime f i) p.1 + bridgeTime f i * p.2) / √m
  ring

private theorem StandardBridge.clock (h : StandardBridge μ X) (hf : H1Density f) (hm : 0 < m) :
    GaussianClock (μ.prod (gaussianReal 0 1)) (bridgeProcess X f m) (whiteClock (densityAmp f) m) := by
  have := h.gaussian.isProbabilityMeasure
  let ν := gaussianReal 0 1
  let Y := fun t (p : Ω × ℝ) => X (bridgeTime f t) p.1
  let Z := fun (p : Ω × ℝ) => p.2
  let W := fun t (p : Ω × ℝ) => bridgeTime f t * Z p
  have hi t := (h.gaussian.hasGaussianLaw_eval (bridgeTime f t)).memLp_two
  have hj : MemLp (id : ℝ → ℝ) 2 ν := IsGaussian.memLp_two_id
  have hy t : MemLp (Y t) 2 (μ.prod ν) := (hi t).comp_fst ν
  have hz : MemLp Z 2 (μ.prod ν) := hj.comp_snd μ
  have hw t : MemLp (W t) 2 (μ.prod ν) := hz.const_mul _
  refine ⟨h.gp f m, fun t => (measurable_pi_apply t).comp (measurable_bridgeProcess h f m), ?_, ?_⟩
  · intro t
    unfold bridgeProcess
    rw [integral_div, integral_add ((hy t).integrable (by norm_num)) ((hw t).integrable (by norm_num)),
      integral_const_mul, integral_fun_fst, integral_fun_snd (fun x : ℝ => x),
      h.centered _ (bridgeTime_mem hf t), integral_id_gaussianReal]
    simp
  intro s t
  have h1 : cov[Y s,Y t; μ.prod ν] = min (bridgeTime f s) (bridgeTime f t) -
      bridgeTime f s * bridgeTime f t := by
    change cov[X (bridgeTime f s) ∘ Prod.fst,X (bridgeTime f t) ∘ Prod.fst; μ.prod ν] = _
    rw [← covariance_map (h.measurable _).aestronglyMeasurable
      (h.measurable _).aestronglyMeasurable measurable_fst.aemeasurable,
      Measure.map_fst_prod, measure_univ, one_smul,
      h.cov _ (bridgeTime_mem hf s) _ (bridgeTime_mem hf t)]
  have h2 : cov[Z,Z; μ.prod ν] = 1 := by
    change cov[id ∘ Prod.snd,id ∘ Prod.snd; μ.prod ν] = _
    rw [← covariance_map measurable_id.aestronglyMeasurable
      measurable_id.aestronglyMeasurable measurable_snd.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul, covariance_self measurable_id.aemeasurable,
      variance_id_gaussianReal, NNReal.coe_one]
  have h3 (u) : cov[Y u,W t; μ.prod ν] = 0 := by
    unfold W
    rw [covariance_const_mul_right, show cov[Y u,Z; μ.prod ν] = 0 from
      covariance_fst_snd_prod (hi u) hj, mul_zero]
  have h4 : cov[W s,Y t; μ.prod ν] = 0 := by
    unfold W
    rw [covariance_comm, covariance_const_mul_right, show cov[Y t,Z; μ.prod ν] = 0 from
      covariance_fst_snd_prod (hi t) hj, mul_zero]
  have h5 : cov[W s,W t; μ.prod ν] = bridgeTime f s * (bridgeTime f t * 1) := by
    unfold W
    rw [covariance_const_mul_left, covariance_const_mul_right, h2]
  have h6 (u) : bridgeProcess X f m u = fun p => (√m)⁻¹ * ((Y u + W u) p) := by
    ext p
    exact (inv_mul_eq_div _ _).symm
  have h7 : Monotone (bridgeTime f) := hf.dens.mono.comp whiteEnd_mono
  have h8 : whiteClock (densityAmp f) m (min s t) = bridgeTime f (min s t) / m := by
    simp only [whiteClock,densityAmp,bridgeTime,prim,Real.sq_sqrt (hf.dens.nonneg _)]
  rw [h6 s,h6 t,covariance_const_mul_left,covariance_const_mul_right,
    covariance_add_left (hy s) (hw s) ((hy t).add (hw t)),
    covariance_add_right (hy s) (hy t) (hw t), covariance_add_right (hw s) (hy t) (hw t),
    h1,h3,h4,h5,h8,h7.map_min,← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt hm.le]
  ring

/-- On the entire product σ-algebra the completed bridge has exactly the white-process law. -/
theorem StandardBridge.law (h : StandardBridge μ X) (hf : H1Density f) (hm : 0 < m) :
    HasLaw (fun p t => bridgeProcess X f m t p)
      (whiteLaw.map (fun ω t => whiteProcess (densityAmp f) m t ω)) (μ.prod (gaussianReal 0 1)) := by
  have hv := (densityAmp_cont hf).intervalIntegrable 0 1 (μ := volume)
  have hv2 := ((densityAmp_cont hf).pow 2).intervalIntegrable 0 1 (μ := volume)
  have hw := whiteProcess_clock hv hv2 hm
  have hb := h.clock hf hm
  let k := fun s t => whiteClock (densityAmp f) m (min s t)
  have hk (J : Finset ℝ) : (Matrix.of fun s t : J => k s.val t.val).PosSemidef := by
    have he : (Matrix.of fun s t : J => k s.val t.val) =
        m⁻¹ • (Matrix.of fun s t : J => whiteKernel (whiteCut (densityAmp f) s)
          (whiteCut (densityAmp f) t)) := by
      ext i j
      simp [k,whiteClock,whiteKernel_self hv hv2,inv_mul_eq_div]
    rw [he]
    exact (Matrix.posSemidef_gram ℝ (fun j : J => whiteCut (densityAmp f) j)).smul
      (inv_nonneg.mpr hm.le)
  exact ⟨(measurable_bridgeProcess h f m).aemeasurable,
    (gaussianLaw_unique hk hb.gaussian hb.measurable hb.centered hb.cov).trans
      (gaussianLaw_unique hk hw.gaussian hw.measurable hw.centered hw.cov).symm⟩

end OracleCount.HaarRisk
