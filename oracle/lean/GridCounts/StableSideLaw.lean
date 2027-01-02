module
public import GridCounts.StableSlopeTrace
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic

/-! # The deviation at one interior point of a Brownian interval

For oracle/notes/ratio-one-general.md §8, zero-price stability.
The residual about a bin's chord is independent of all observations
outside its interior. Its variance is the product of the two lengths
divided by their sum.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {b z c : ℝ≥0}

def sideDeviation (W : ℝ≥0 → Ω → ℝ) (b z c : ℝ≥0) (ω : Ω) : ℝ :=
  W z ω - W b ω - ((z:ℝ)-b)/((c:ℝ)-b) * (W c ω - W b ω)

private theorem side_joint (h : IsPreBrownianReal W P) (b z c : ℝ≥0) (t : ι → ℝ≥0) :
    IsGaussianProcess (Sum.elim (fun i => W (t i)) (fun _ : Unit => sideDeviation W b z c)) P := by
  apply h.isGaussianProcess.of_isGaussianProcess
  rintro (i|_)
  · exact ⟨{t i},
      { toFun x := x ⟨t i,by simp⟩
        map_add' x y := by simp
        map_smul' d x := by simp },fun ω => rfl⟩
  · exact ⟨{b,z,c},
      { toFun x := x ⟨z,by simp⟩ - x ⟨b,by simp⟩ - ((z:ℝ)-b)/((c:ℝ)-b) *
          (x ⟨c,by simp⟩ - x ⟨b,by simp⟩)
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' d x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring },
      fun ω => rfl⟩

private theorem side_cov (h : IsPreBrownianReal W P) {X : Ω → ℝ} (hx : MemLp X 2 P)
    (b z c : ℝ≥0) :
    cov[X, sideDeviation W b z c; P] = cov[X, W z; P] - cov[X, W b; P] -
      ((z:ℝ)-b)/((c:ℝ)-b) * (cov[X, W c; P] - cov[X, W b; P]) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have h₂ (t) := (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hm (u) : MemLp (fun ω => W u ω - W b ω) 2 P := (h₂ u).sub (h₂ b)
  unfold sideDeviation
  rw [covariance_fun_sub_right hx (hm z) ((hm c).const_mul _),
    covariance_const_mul_right,covariance_fun_sub_right hx (h₂ z) (h₂ b),
    covariance_fun_sub_right hx (h₂ c) (h₂ b)]

private theorem side_outside (h : IsPreBrownianReal W P) (hbz : b < z) (hzc : z < c)
    {u : ℝ≥0} (hu : u ≤ b ∨ c ≤ u) :
    cov[W u, sideDeviation W b z c; P] = 0 := by
  rw [side_cov h (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,
    h.covariance_eval,h.covariance_eval,h.covariance_eval]
  rcases hu with hu|hu
  · rw [min_eq_left (hu.trans hbz.le),min_eq_left hu,min_eq_left (hu.trans (hbz.trans hzc).le)]
    ring
  · rw [min_eq_right (hzc.le.trans hu),min_eq_right ((hbz.trans hzc).le.trans hu),min_eq_right hu]
    have hbc : (b:ℝ) < c := hbz.trans hzc
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hbc.ne'),sub_self]

theorem sideDeviation_law (h : IsPreBrownianReal W P) (hbz : b < z) (hzc : z < c) :
    HasLaw (sideDeviation W b z c)
      (gaussianReal 0 (((z:ℝ)-b)*((c:ℝ)-z)/((c:ℝ)-b)).toNNReal) P := by
  have := h.isGaussianProcess.isProbabilityMeasure
  have hg : HasGaussianLaw (sideDeviation W b z c) P :=
    (side_joint h b z c id).hasGaussianLaw_eval (.inr ())
  have he : (∫ ω, sideDeviation W b z c ω ∂P) = 0 := by
    have hi (t) := (h.isGaussianProcess.hasGaussianLaw_eval t).integrable
    have hm (u) : Integrable (fun ω => W u ω - W b ω) P := (hi u).sub (hi b)
    unfold sideDeviation
    rw [integral_sub (hm z) ((hm c).const_mul _),integral_const_mul,
      integral_sub (hi z) (hi b),integral_sub (hi c) (hi b),h.integral_eval,h.integral_eval,
      h.integral_eval]
    ring
  have hv : Var[sideDeviation W b z c; P] = ((z:ℝ)-b)*((c:ℝ)-z)/((c:ℝ)-b) := by
    have hbc : (b:ℝ) < c := hbz.trans hzc
    rw [← covariance_self hg.aemeasurable,side_cov h hg.memLp_two,
      covariance_comm _ (W b),side_outside h hbz hzc (.inl le_rfl),
      covariance_comm _ (W c),side_outside h hbz hzc (.inr le_rfl),
      covariance_comm _ (W z),side_cov h (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,
      h.covariance_eval,h.covariance_eval,h.covariance_eval,
      min_self,min_eq_right hbz.le,min_eq_left hzc.le]
    field_simp
    ring
  exact ⟨hg.aemeasurable,by rw [hg.map_eq_gaussianReal,he,hv]⟩

theorem sideDeviation_indep (h : IsPreBrownianReal W P) (hbz : b < z) (hzc : z < c)
    (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ b ∨ c ≤ t i) :
    IndepFun (fun ω i => W (t i) ω) (sideDeviation W b z c) P := by
  have hi := (side_joint h b z c t).indepFun_of_covariance_eq_zero
    (fun i => h.aemeasurable _) (fun _ => (sideDeviation_law h hbz hzc).aemeasurable)
    (fun i _ => side_outside h hbz hzc (ht i))
  exact hi.comp measurable_id (measurable_pi_apply ())

end OracleCount.GridCone
