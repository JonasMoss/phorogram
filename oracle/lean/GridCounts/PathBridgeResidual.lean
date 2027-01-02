module
public import GridCounts.PathBridgeEnd
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic

/-! # The same residual process for both Gaussian windows

For oracle/notes/ratio-one-general.md, §4, Gaussian approximation.
Subtract the chord joining the two window endpoints. The residual
is independent of either endpoint by Gaussian orthogonality.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {a b t : ℝ}

def pathResidual (W : ℝ≥0 → Ω → ℝ) (a b t : ℝ) : Ω → ℝ :=
  windowIncrement W a t - fun ω => (t-a)/(b-a) * windowIncrement W a b ω

theorem pathResidual_meas (h : IsPreBrownianReal W μ) (a b t : ℝ) :
    AEMeasurable (pathResidual W a b t) μ :=
  ((h.aemeasurable _).sub (h.aemeasurable _)).sub
    (((h.aemeasurable _).sub (h.aemeasurable _)).const_mul _)

theorem pathResidual_orthogonal (h : IsPreBrownianReal W μ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ Icc a b) (c : ℝ) :
    cov[pathResidual W a b t,pathEndpoint W a b c; μ] = 0 := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hab := ht.1.trans ht.2
  rw [pathResidual,covariance_sub_left (windowIncrement_memLp h _ _)
      ((windowIncrement_memLp h _ _).const_mul _) (pathEndpoint_gaussian h _ _ _).memLp_two,
    covariance_const_mul_left,windowIncrement_cov h ha hb ht,
    windowIncrement_cov h ha hb (right_mem_Icc.mpr hab)]
  rcases hab.eq_or_lt with rfl|hab'
  · simp [ht.1.antisymm ht.2]
  · field_simp
    ring

theorem pathResidual_indep (h : IsPreBrownianReal W μ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (c : ℝ) (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc a b) :
    IndepFun (fun ω i => pathResidual W a b (u i) ω) (pathEndpoint W a b c) μ := by
  let U := fun i => pathResidual W a b (u i)
  let V := fun _ : Unit => pathEndpoint W a b c
  have hj : IsGaussianProcess (Sum.elim U V) μ := by
    apply h.isGaussianProcess.of_isGaussianProcess
    rintro (i|_)
    · refine ⟨{a.toNNReal,b.toNNReal,(u i).toNNReal},
        { toFun x := x ⟨(u i).toNNReal,by simp⟩ - x ⟨a.toNNReal,by simp⟩ -
            (u i-a)/(b-a) * (x ⟨b.toNNReal,by simp⟩ - x ⟨a.toNNReal,by simp⟩)
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' d x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
        fun ω => rfl⟩
    · refine ⟨{a.toNNReal,b.toNNReal,1},
        { toFun x := x ⟨b.toNNReal,by simp⟩ - x ⟨a.toNNReal,by simp⟩ - c * x ⟨1,by simp⟩
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' d x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
        fun ω => rfl⟩
  have hi := hj.indepFun_of_covariance_eq_zero
    (fun i => pathResidual_meas h a b (u i))
    (fun _ => (pathEndpoint_gaussian h a b c).aemeasurable)
    (fun i _ => pathResidual_orthogonal h ha hb (hu i) c)
  exact hi.comp measurable_id (measurable_pi_apply ())

end OracleCount.GridCone
