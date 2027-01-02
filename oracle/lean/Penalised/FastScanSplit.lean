module
public import Penalised.FastScanPin
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Splitting one coordinate of a pinned path at an interior time j.
D is the time still to run. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSplit
open MeasureTheory ProbabilityTheory Set Real OracleCount.Penalised.Local
open scoped NNReal

def height (j D : ℝ) (W : Path) := W j - j/(j+D)*W (j+D)

def post (j D : ℝ) (W : Path) : Path :=
  ⟨fun t => W (j+probe D t) - W j - probe D t / D * (W (j+D)-W j), by fun_prop⟩

variable {j D : ℝ}

theorem post_meas (j D : ℝ) : Measurable (post j D) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [post,ContinuousMap.coe_mk]
  fun_prop

private theorem joint (hj : 0 ≤ j) (hd : 0 < D) :
    IsGaussianProcess (Sum.elim (fun t : ℝ => fun W => post j D W t)
      (fun _ : Unit => height j D)) wiener := by
  apply wiener_brownian.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  let a : ℝ≥0 := ⟨j,hj⟩
  let b : ℝ≥0 := ⟨j+D,by positivity⟩
  rintro (t|_)
  · have hp : 0 ≤ probe D t := le_min (le_max_right _ _) hd.le
    let s : ℝ≥0 := ⟨j+probe D t,by positivity⟩
    exact ⟨{s,a,b},
      { toFun x := x ⟨s,by simp⟩ - x ⟨a,by simp⟩ -
          probe D t / D * (x ⟨b,by simp⟩ - x ⟨a,by simp⟩)
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },by intro; rfl⟩
  exact ⟨{a,b},
    { toFun x := x ⟨a,by simp⟩ - j/(j+D) * x ⟨b,by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring },by intro; rfl⟩

private theorem normal (hj : 0 ≤ j) (hd : 0 < D) :
    HasGaussianLaw (height j D) wiener :=
  (joint hj hd).hasGaussianLaw_eval (.inr ())

private theorem L2 {t : ℝ} (ht : 0 ≤ t) : MemLp (fun W : Path => W t) 2 wiener :=
  (wiener_brownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ⟨t,ht⟩).memLp_two

private theorem eval_cov (hj : 0 ≤ j) (hd : 0 < D) {s : ℝ}
    (ha : j ≤ s) (hb : s ≤ j+D) :
    cov[height j D,fun W => W s; wiener] = j - j/(j+D)*s := by
  have h := wiener_brownian.toIsPreBrownianReal
  have hp := add_nonneg hj hd.le
  have hs := hj.trans ha
  unfold height
  rw [covariance_fun_sub_left (L2 hj) ((L2 hp).const_mul _) (L2 hs),covariance_const_mul_left]
  erw [h.covariance_eval ⟨j,hj⟩ ⟨s,hs⟩,h.covariance_eval ⟨j+D,hp⟩ ⟨s,hs⟩]
  change min j s - j/(j+D)*min (j+D) s = _
  rw [min_eq_left ha,min_eq_right hb]

theorem independent (hj : 0 ≤ j) (hd : 0 < D) :
    IndepFun (post j D) (height j D) wiener := by
  have hi : IndepFun (fun W : Path => fun t : ℝ => post j D W t)
      (fun W => fun _ : Unit => height j D W) wiener := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero (joint hj hd)
      (fun t => ((ContinuousMap.measurable_eval t).comp (post_meas j D)).aemeasurable)
      (fun _ => (normal hj hd).aemeasurable) ?_
    intro t _
    have ha : j ≤ j+probe D t :=
      le_add_of_nonneg_right (le_min (le_max_right _ _) hd.le)
    have hb : j+probe D t ≤ j+D := add_le_add_right (min_le_right _ _) _
    have hx := (normal hj hd).memLp_two
    have hy := L2 (add_nonneg hj hd.le)
    have hz := L2 (hj.trans ha)
    have hw := L2 hj
    rw [covariance_comm]
    change cov[height j D,fun W => W (j+probe D t) - W j -
      probe D t/D * (W (j+D)-W j); wiener] = 0
    erw [covariance_fun_sub_right hx (hz.sub hw) ((hy.sub hw).const_mul _),
      covariance_const_mul_right,covariance_fun_sub_right hx hz hw,
      covariance_fun_sub_right hx hy hw,eval_cov hj hd ha hb,
      eval_cov hj hd le_rfl (by linarith),eval_cov hj hd (by linarith) le_rfl]
    field_simp
    ring
  have hm : Measurable[MeasurableSpace.comap
      (fun W : Path => fun t => post j D W t) inferInstance] (post j D) := by
    let : MeasurableSpace Path := MeasurableSpace.comap
      (fun W : Path => fun t => post j D W t) inferInstance
    have hm : Measurable (fun W : Path => fun t => post j D W t) :=
      measurable_iff_comap_le.mpr le_rfl
    exact ContinuousMap.measurable_iff_eval.mpr fun t => (measurable_pi_apply t).comp hm
  have hi' := hi.comp measurable_id (measurable_pi_apply ())
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left
    ((IndepFun_iff_Indep _ _ _).mp hi') (measurable_iff_comap_le.mp hm))


def varianceAt (j D : ℝ) := j*D/(j+D)

theorem variance_lower (hj : 0 < j) (hd : 0 < D) :
    min j D / 2 ≤ varianceAt j D := by
  unfold varianceAt
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left j D) hd.le,
    mul_le_mul_of_nonneg_right (min_le_right j D) hj.le]

theorem height_law (hj : 0 < j) (hd : 0 < D) :
    HasLaw (height j D) (gaussianReal 0 (varianceAt j D).toNNReal) wiener := by
  have hp := add_pos hj hd
  have hB := wiener_brownian.toIsPreBrownianReal
  have hn := normal hj.le hd
  have he : (∫ W, height j D W ∂wiener) = 0 := by
    unfold height
    rw [integral_sub ((L2 hj.le).integrable (by norm_num))
      (((L2 hp.le).const_mul _).integrable (by norm_num)), integral_const_mul]
    erw [hB.integral_eval ⟨j,hj.le⟩,hB.integral_eval ⟨j+D,hp.le⟩]
    ring
  have hv : Var[height j D; wiener] = varianceAt j D := by
    rw [← covariance_self hn.aemeasurable]
    change cov[height j D, fun W => W j - j/(j+D)*W (j+D); wiener] = _
    rw [covariance_fun_sub_right hn.memLp_two (L2 hj.le) ((L2 hp.le).const_mul _),
      covariance_const_mul_right,eval_cov hj.le hd le_rfl (by linarith),
      eval_cov hj.le hd (by linarith) le_rfl]
    unfold varianceAt
    field_simp
    ring
  exact ⟨hn.aemeasurable,by rw [hn.map_eq_gaussianReal,he,hv]⟩

theorem splitting (hj : 0 < j) (hd : 0 < D) (t v : ℝ) (ht : t ∈ Icc 0 D)
    (W : Path) (hW : W 0 = 0) :
    ScanBessel.incr (j+t) W + (j+t)*((j+D)⁻¹*(v-ScanBessel.incr (j+D) W)) =
      (1-t/D)*(height j D W + j/(j+D)*v) + t/D*v + post j D W t := by
  have he : probe D t = t := by simp [probe,max_eq_left ht.1,min_eq_left ht.2]
  simp only [post,ContinuousMap.coe_mk,he,height,ScanBessel.incr,hW,sub_zero]
  field_simp
  ring

end OracleCount.Penalised.Extreme.Fast.ScanSplit
