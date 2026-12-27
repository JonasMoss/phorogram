module
public import HistogramAIC.Window
public import HaarRisk.GaussianClock
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic

/-! Exact Gaussian comparison at every sample size. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised.Local HaarRisk

-- Finite-dimensional Gaussian uniqueness as in Penalised.Outward.same_short,
-- now with different source probability spaces.
private theorem sameGP {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
    {X : Ω → Cut → ℝ} {Y : Ω' → Cut → ℝ} (mx : Measurable X) (my : Measurable Y)
    (hx : IsGaussianProcess (fun t W => X W t) μ)
    (hy : IsGaussianProcess (fun t W => Y W t) ν)
    (hm : ∀ t, (∫ W, X W t ∂μ) = ∫ W, Y W t ∂ν)
    (hc : ∀ s t, cov[fun W => X W s, fun W => X W t; μ] =
      cov[fun W => Y W s, fun W => Y W t; ν]) :
    μ.map X = ν.map Y := by
  have := hx.isProbabilityMeasure
  have := hy.isProbabilityMeasure
  let P := fun I : Finset Cut => ν.map (fun W => I.restrict (Y W))
  have hY : IsProjectiveLimit (α := fun _ : Cut => ℝ) (ν.map Y) P := by
    intro I
    rw [Measure.map_map I.measurable_restrict my]
    rfl
  refine IsProjectiveLimit.unique ?_ hY
  intro I
  rw [Measure.map_map I.measurable_restrict mx]
  change μ.map (fun W => I.restrict (fun t => X W t)) =
    ν.map (fun W => I.restrict (fun t => Y W t))
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hx.hasGaussianLaw I).isGaussian_map
  have := (hy.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
      congr 1
      ext i
      rw [eval_integral, eval_integral]
      · exact hm i
      · exact fun _ => (hy.hasGaussianLaw_eval _).integrable
      · exact fun _ => (hx.hasGaussianLaw_eval _).integrable
    all_goals fun_prop
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map, covariance_map]
      · exact hc i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      all_goals first | exact .of_eval fun _ => hx.aemeasurable _ | exact .of_eval fun _ => hy.aemeasurable _
    · exact fun i => ((hy.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i => ((hx.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

theorem W_meas (x : ℝ) : Measurable (fun p => W p x) :=
  ((ContinuousMap.measurable_eval _).comp measurable_fst).add
    ((ContinuousMap.measurable_eval _).comp measurable_snd)

private theorem gp : IsGaussianProcess (fun t p => W p t) law where
  hasGaussianLaw I := by
    let l := fun p : Path => I.restrict (fun t => p (max t 0))
    let r := fun p : Path => I.restrict (fun t => p (max (-t) 0))
    have hl : Measurable l := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    have hr : Measurable r := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    have hb := wiener_brownian.toIsPreBrownianReal.isGaussianProcess
    have gl : HasGaussianLaw l wiener := by
      simpa [l,Real.coe_toNNReal'] using (hb.comp_right (fun x : ℝ => x.toNNReal)).hasGaussianLaw I
    have gr : HasGaussianLaw r wiener := by
      simpa [r,Real.coe_toNNReal'] using (hb.comp_right (fun x : ℝ => (-x).toNNReal)).hasGaussianLaw I
    have a : HasGaussianLaw (fun p : Pair => l p.1) law := by
      refine ⟨(hl.comp measurable_fst).aemeasurable,?_⟩
      change IsGaussian (law.map (l ∘ Prod.fst))
      rw [← Measure.map_map hl measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
      exact gl.isGaussian_map
    have b : HasGaussianLaw (fun p : Pair => r p.2) law := by
      refine ⟨(hr.comp measurable_snd).aemeasurable,?_⟩
      change IsGaussian (law.map (r ∘ Prod.snd))
      rw [← Measure.map_map hr measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
      exact gr.isGaussian_map
    exact iIndepFun.hasGaussianLaw_fun_add a b (indepFun_prod hl hr)

private theorem W_mean (x : ℝ) : (∫ p, W p x ∂law) = 0 := by
  have hb := wiener_brownian.toIsPreBrownianReal
  simp only [W, ← Real.coe_toNNReal']
  rw [integral_add ((hb.integrable_eval _).comp_fst _) ((hb.integrable_eval _).comp_snd _),
      integral_fun_fst (fun w : Path => w x.toNNReal),
      integral_fun_snd (fun w : Path => w (-x).toNNReal),hb.integral_eval,hb.integral_eval]
  simp

private theorem W_cov (s t : ℝ) : cov[fun p => W p s, fun p => W p t; law] =
    min (max s 0) (max t 0) + min (max (-s) 0) (max (-t) 0) := by
  let e (u : ℝ≥0) := fun p : Path => p u
  have hb := wiener_brownian.toIsPreBrownianReal
  have h (u : ℝ≥0) : MemLp (e u) 2 wiener := (hb.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have m (u : ℝ≥0) : Measurable (e u) := ContinuousMap.measurable_eval _
  have ha (u v : ℝ≥0) : cov[e u ∘ Prod.fst,e v ∘ Prod.fst;law] = (↑(min u v):ℝ) := by
    rw [← covariance_map (m u).aestronglyMeasurable (m v).aestronglyMeasurable
      measurable_fst.aemeasurable,Measure.map_fst_prod,measure_univ,one_smul]
    exact hb.covariance_eval _ _
  have hb' (u v : ℝ≥0) : cov[e u ∘ Prod.snd,e v ∘ Prod.snd;law] = (↑(min u v):ℝ) := by
    rw [← covariance_map (m u).aestronglyMeasurable (m v).aestronglyMeasurable
      measurable_snd.aemeasurable,Measure.map_snd_prod,measure_univ,one_smul]
    exact hb.covariance_eval _ _
  have hz (u v : ℝ≥0) : cov[e u ∘ Prod.fst,e v ∘ Prod.snd; law] = 0 :=
    covariance_fst_snd_prod (h u) (h v)
  have i (u) : MemLp (e u ∘ Prod.fst) 2 law := (h u).comp_fst _
  have j (u) : MemLp (e u ∘ Prod.snd) 2 law := (h u).comp_snd _
  simp only [W, ← Real.coe_toNNReal']
  change cov[e s.toNNReal ∘ Prod.fst + e (-s).toNNReal ∘ Prod.snd,
    e t.toNNReal ∘ Prod.fst + e (-t).toNNReal ∘ Prod.snd; law] = _
  rw [covariance_add_left (i _) (j _) ((i _).add (j _)),covariance_add_right (i _) (i _) (j _),
    covariance_add_right (j _) (i _) (j _),hz,covariance_comm (e _ ∘ Prod.snd) (e _ ∘ Prod.fst),
    hz,ha,hb',NNReal.coe_min,NNReal.coe_min,add_zero,zero_add]

theorem F_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : F a ≤ F b := by
  unfold F
  gcongr

theorem x01 (t : Cut) : x t ∈ Icc (0:ℝ) 1 := by
  constructor <;> linarith [(limits t).1,(limits t).2]

private theorem kernel (u v : ℝ) :
    min (max u 0) (max v 0) + min (max (-u) 0) (max (-v) 0) =
      min u v - min u 0 - min 0 v := by
  simp only [min_def,max_def]
  split_ifs <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℝ → Ω → ℝ} {A : ℝ → ℝ} {m s : ℝ}

def field (m : ℝ) (y : ℝ → ℝ) (t : Cut) := m * (y (1/2) - y (x t))
def localField (m s : ℝ) (p : Pair) (t : Cut) := s * W p (time (m/s^2) (x t))

theorem field_meas (m : ℝ) : Measurable (field m) := by
  apply Measurable.of_eval
  intro t
  unfold field
  fun_prop

theorem local_meas (m s : ℝ) : Measurable (localField m s) :=
  Measurable.of_eval fun _ => (W_meas _).const_mul _

theorem field_law (h : GaussianClock μ Y A) (hm : 0 < m) (hs : 0 < s)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, A t = F t / m) :
    μ.map (fun w => field m (fun t => Y t w)) = law.map (localField m s) := by
  refine sameGP ((field_meas m).comp (Measurable.of_eval h.measurable))
    (local_meas m s) ?_ ?_ ?_ ?_
  · apply h.gaussian.of_isGaussianProcess
    intro t
    exact ⟨{1/2,x t},
      { toFun y := m * (y ⟨1/2,by simp⟩ - y ⟨x t,by simp⟩)
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }, by simp [field]⟩
  · apply gp.of_isGaussianProcess
    intro t
    let v := time (m/s^2) (x t)
    exact ⟨{v},
      { toFun y := s * y ⟨v,by simp⟩
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }, by simp [localField,v]⟩
  · intro t
    unfold field localField
    rw [integral_const_mul,integral_const_mul,W_mean]
    change m * (∫ w, (Y (1/2) - Y (x t)) w ∂μ) = _
    rw [h.increment_mean,mul_zero,mul_zero]
  intro i j
  have ha' (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
      A (min u v) = min (F u) (F v)/m := by
    rcases le_total u v with hl|hl
    · rw [min_eq_left hl,min_eq_left (F_mono hu.1 hl),ha u hu]
    · rw [min_eq_right hl,min_eq_right (F_mono hv.1 hl),ha v hv]
  have mh : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  unfold field localField
  rw [covariance_const_mul_left,covariance_const_mul_right,
    covariance_const_mul_left,covariance_const_mul_right,W_cov,kernel]
  change m * (m * cov[Y (1/2) - Y (x i),Y (1/2) - Y (x j);μ]) = _
  rw [h.increment_cov,ha' _ _ mh mh,ha' _ _ mh (x01 j),ha' _ _ (x01 i) mh,
    ha' _ _ (x01 i) (x01 j),min_self]
  have mono : Monotone (fun u : ℝ => m/s^2 * (u - F (1/2))) :=
    fun u v huv => mul_le_mul_of_nonneg_left (sub_le_sub_right huv _) (by positivity)
  have e (u v : ℝ) : min (time (m/s^2) u) (time (m/s^2) v) =
      m/s^2 * (min (F u) (F v)-F (1/2)) := (mono.map_min).symm
  have e0 : time (m/s^2) (1/2) = 0 := by simp [time]
  rw [e,← e0,e,e]
  field_simp
  ring

end OracleCount.HistogramAIC.Linear
