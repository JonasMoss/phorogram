module
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! # The endpoint of a Brownian window

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
Subtracting a multiple of W(1) from the window endpoint includes
both the Brownian motion and the Brownian bridge.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {a b t : ℝ}

def windowIncrement (W : ℝ≥0 → Ω → ℝ) (a t : ℝ) : Ω → ℝ := W t.toNNReal - W a.toNNReal

def pathEndpoint (W : ℝ≥0 → Ω → ℝ) (a b c : ℝ) : Ω → ℝ :=
  windowIncrement W a b - fun ω => c * W 1 ω

theorem windowIncrement_memLp (h : IsPreBrownianReal W μ) (a t : ℝ) :
    MemLp (windowIncrement W a t) 2 μ :=
  (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.sub
    (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

theorem pathEndpoint_gaussian (h : IsPreBrownianReal W μ) (a b c : ℝ) :
    HasGaussianLaw (pathEndpoint W a b c) μ := by
  have hg : IsGaussianProcess (fun _ : Unit => pathEndpoint W a b c) μ := by
    refine h.isGaussianProcess.of_isGaussianProcess fun _ => ⟨{a.toNNReal,b.toNNReal,1},
      { toFun x := x ⟨b.toNNReal,by simp⟩ - x ⟨a.toNNReal,by simp⟩ - c * x ⟨1,by simp⟩
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' d x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
      fun ω => rfl⟩
  exact hg.hasGaussianLaw_eval ()

private theorem windowIncrement_eval (h : IsPreBrownianReal W μ)
    (ha : 0 ≤ a) (hat : a ≤ t) {s : ℝ≥0} (hts : t ≤ (s:ℝ)) :
    cov[windowIncrement W a t,W s; μ] = t-a := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hm (z : ℝ≥0) := (h.isGaussianProcess.hasGaussianLaw_eval z).memLp_two
  rw [windowIncrement,covariance_sub_left (hm _) (hm _) (hm _),h.covariance_eval,
    h.covariance_eval,NNReal.coe_min,NNReal.coe_min,Real.coe_toNNReal _ ha,
    Real.coe_toNNReal _ (ha.trans hat),min_eq_left hts,min_eq_left (hat.trans hts)]

theorem windowIncrement_cov (h : IsPreBrownianReal W μ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (ht : t ∈ Icc a b) (c : ℝ) :
    cov[windowIncrement W a t,pathEndpoint W a b c; μ] = (t-a)*(1-c) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hm (z : ℝ≥0) := (h.isGaussianProcess.hasGaussianLaw_eval z).memLp_two
  have hi := windowIncrement_memLp h a t
  have ha' : cov[windowIncrement W a t,W a.toNNReal; μ] = 0 := by
    rw [windowIncrement,covariance_sub_left (hm _) (hm _) (hm _),h.covariance_eval,
      h.covariance_eval,min_self,min_eq_right (Real.toNNReal_mono ht.1),sub_self]
  rw [pathEndpoint,covariance_sub_right hi (windowIncrement_memLp h a b) ((hm 1).const_mul c),
    covariance_const_mul_right]
  have he : windowIncrement W a b = W b.toNNReal - W a.toNNReal := rfl
  rw [he,covariance_sub_right hi (hm _) (hm _),
    windowIncrement_eval h ha ht.1 (ht.2.trans (Real.le_coe_toNNReal b)),ha',
    windowIncrement_eval h ha ht.1 (by simpa using ht.2.trans hb)]
  ring

theorem pathEndpoint_law (h : IsPreBrownianReal W μ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (c : ℝ) :
    μ.map (pathEndpoint W a b c) =
      gaussianReal 0 ((b-a)*(1-c) - c*(b-a-c)).toNNReal := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hm (z : ℝ≥0) := (h.isGaussianProcess.hasGaussianLaw_eval z).memLp_two
  have hi := windowIncrement_memLp h a b
  have hg := pathEndpoint_gaussian h a b c
  have hmean : (∫ ω, pathEndpoint W a b c ω ∂μ) = 0 := by
    simp only [pathEndpoint,windowIncrement,Pi.sub_apply]
    have hint : Integrable (fun ω => W b.toNNReal ω - W a.toNNReal ω) μ :=
      (h.integrable_eval _).sub (h.integrable_eval _)
    rw [integral_sub hint
      ((h.integrable_eval _).const_mul _),integral_sub (h.integrable_eval _) (h.integrable_eval _),
      integral_const_mul,h.integral_eval,h.integral_eval,h.integral_eval]
    ring
  have he : cov[W 1,pathEndpoint W a b c; μ] = b-a-c := by
    rw [covariance_comm,pathEndpoint,covariance_sub_left hi ((hm 1).const_mul _) (hm _),
      windowIncrement_eval h ha hab (by simpa using hb),covariance_const_mul_left,
      h.covariance_eval,min_self,NNReal.coe_one,mul_one]
  rw [hg.map_eq_gaussianReal,hmean,← covariance_self hg.aemeasurable,
    show cov[pathEndpoint W a b c,pathEndpoint W a b c; μ] =
      (b-a)*(1-c) - c*(b-a-c) from ?_]
  exact (covariance_sub_left hi ((hm 1).const_mul c) hg.memLp_two).trans
    (by rw [windowIncrement_cov h ha hb (right_mem_Icc.mpr hab),covariance_const_mul_left,he])

end OracleCount.GridCone
