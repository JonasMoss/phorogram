module

public import HaarRisk.KnotHaarBase
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Brownian noise in a compatible family of Haar contrasts

See oracle/notes/knot-stein.md, "A random common refinement" and
"Uniformity over the trees". Every contrast is uncorrelated with values
of the path outside its open interval. For two compatible cuts at least
one of them sees only exterior values of the other. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Cut
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private def scale (c : Cut) :=
  (√(c.x-c.l) * √(c.r-c.x) * √(c.r-c.l))⁻¹

/-- A weighted difference of ordinary Brownian increments. -/
private def Z (W : ℝ≥0 → Ω → ℝ) (c : Cut) (ω : Ω) :=
  c.scale * ((c.x-c.l)*(W c.r.toNNReal ω - W c.x.toNNReal ω) -
    (c.r-c.x)*(W c.x.toNNReal ω - W c.l.toNNReal ω))

omit [MeasurableSpace Ω] in
private theorem Z_eq (c : Cut) (ω : Ω) :
    Z W c ω = c.contrast (fun t => W t.toNNReal ω) := by
  have h1 := sub_pos.mpr c.hx
  have h2 := sub_pos.mpr c.hr
  have h3 := sub_pos.mpr (c.hx.trans c.hr)
  unfold Z scale contrast
  field_simp
  rw [sq_sqrt h1.le, sq_sqrt h2.le]

private theorem gaussian (hw : IsPreBrownianReal W P) : IsGaussianProcess (Z W) P := by
  apply hw.isGaussianProcess.of_isGaussianProcess
  intro c
  refine ⟨{c.l.toNNReal, c.x.toNNReal, c.r.toNNReal},
    { toFun := fun y => c.scale *
        ((c.x-c.l)*(y ⟨c.r.toNNReal,by simp⟩ - y ⟨c.x.toNNReal,by simp⟩) -
          (c.r-c.x)*(y ⟨c.x.toNNReal,by simp⟩ - y ⟨c.l.toNNReal,by simp⟩))
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }, ?_⟩
  intro ω
  rfl

private theorem cov_Z (hw : IsPreBrownianReal W P) (c : Cut) {f : Ω → ℝ}
    (hf : MemLp f 2 P) :
    cov[Z W c, f; P] = c.scale *
      ((c.x-c.l)*(cov[W c.r.toNNReal, f; P] - cov[W c.x.toNNReal, f; P]) -
       (c.r-c.x)*(cov[W c.x.toNNReal, f; P] - cov[W c.l.toNNReal, f; P])) := by
  have := hw.isGaussianProcess.isProbabilityMeasure
  have hm (t) := (hw.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  unfold Z
  rw [covariance_const_mul_left, covariance_fun_sub_left, covariance_const_mul_left,
    covariance_const_mul_left, covariance_fun_sub_left, covariance_fun_sub_left]
  all_goals first | exact hf | exact hm _ | exact ((hm _).sub (hm _)).const_mul _

private theorem cov_outside (hw : IsPreBrownianReal W P) (c : Cut) {t : ℝ}
    (ht : t ≤ c.l ∨ c.r ≤ t) :
    cov[Z W c, W t.toNNReal; P] = 0 := by
  rw [cov_Z hw c (hw.isGaussianProcess.hasGaussianLaw_eval _).memLp_two]
  simp only [hw.covariance_eval]
  rcases ht with h|h
  · rw [min_eq_right (Real.toNNReal_mono (h.trans (c.hx.trans c.hr).le)),
      min_eq_right (Real.toNNReal_mono (h.trans c.hx.le)), min_eq_right (Real.toNNReal_mono h)]
    ring
  · rw [min_eq_left (Real.toNNReal_mono h), min_eq_left (Real.toNNReal_mono (c.hr.le.trans h)),
      min_eq_left (Real.toNNReal_mono ((c.hx.trans c.hr).le.trans h)),
      coe_toNNReal _ c.hl, coe_toNNReal _ (c.hl.trans c.hx.le),
      coe_toNNReal _ (c.hl.trans (c.hx.trans c.hr).le)]
    ring

private theorem cov_cut (hw : IsPreBrownianReal W P) (c : Cut) :
    cov[Z W c, W c.x.toNNReal; P] = -c.scale * (c.r-c.x)*(c.x-c.l) := by
  rw [cov_Z hw c (hw.isGaussianProcess.hasGaussianLaw_eval _).memLp_two]
  simp only [hw.covariance_eval, min_eq_right (Real.toNNReal_mono c.hr.le),
    min_self, min_eq_left (Real.toNNReal_mono c.hx.le), coe_toNNReal _ c.hl,
    coe_toNNReal _ (c.hl.trans c.hx.le)]
  ring

private theorem cov_one (hw : IsPreBrownianReal W P) (c : Cut) :
    cov[Z W c, Z W c; P] = 1 := by
  rw [cov_Z hw c ((gaussian hw).hasGaussianLaw_eval c).memLp_two,
    covariance_comm (W _), covariance_comm (W _), covariance_comm (W _),
    cov_cut hw c, cov_outside hw c (Or.inl le_rfl), cov_outside hw c (Or.inr le_rfl)]
  have h1 := sub_pos.mpr c.hx
  have h2 := sub_pos.mpr c.hr
  have h3 := sub_pos.mpr (c.hx.trans c.hr)
  unfold scale
  field_simp
  rw [sq_sqrt h1.le, sq_sqrt h2.le, sq_sqrt h3.le]
  ring

private theorem cov_exterior (hw : IsPreBrownianReal W P) (a b : Cut)
    (hl : a.l ≤ b.l ∨ b.r ≤ a.l) (hx : a.x ≤ b.l ∨ b.r ≤ a.x)
    (hr : a.r ≤ b.l ∨ b.r ≤ a.r) :
    cov[Z W a, Z W b; P] = 0 := by
  rw [cov_Z hw a ((gaussian hw).hasGaussianLaw_eval b).memLp_two,
    covariance_comm (W _), covariance_comm (W _), covariance_comm (W _),
    cov_outside hw b hl, cov_outside hw b hx, cov_outside hw b hr]
  ring

private theorem cov_zero (hw : IsPreBrownianReal W P) {a b : Cut} (h : Compatible a b) :
    cov[Z W a, Z W b; P] = 0 := by
  rcases h with h|h|⟨hl,hr⟩|⟨hl,hr⟩|⟨hl,hr⟩|⟨hl,hr⟩
  · exact cov_exterior hw a b (.inl ((a.hx.trans a.hr).le.trans h))
      (.inl (a.hr.le.trans h)) (.inl h)
  · exact cov_exterior hw a b (.inr h) (.inr (h.trans a.hx.le))
      (.inr (h.trans (a.hx.trans a.hr).le))
  · exact cov_exterior hw a b (.inl hl) (.inr hr) (.inr (hr.trans a.hr.le))
  · exact cov_exterior hw a b (.inl (a.hx.le.trans hl)) (.inl hl) (.inr hr)
  · rw [covariance_comm]
    exact cov_exterior hw b a (.inl hl) (.inr hr) (.inr (hr.trans b.hr.le))
  · rw [covariance_comm]
    exact cov_exterior hw b a (.inl (b.hx.le.trans hl)) (.inl hl) (.inr hr)

private theorem Z_law (hw : IsPreBrownianReal W P) (c : Cut) :
    P.map (Z W c) = gaussianReal 0 1 := by
  have hz := (gaussian hw).hasGaussianLaw_eval c
  have he : ∫ ω, Z W c ω ∂P = 0 := by
    unfold Z
    have h (u v : ℝ≥0) : Integrable (fun ω => W u ω - W v ω) P :=
      (hw.integrable_eval u).sub (hw.integrable_eval v)
    rw [integral_const_mul, integral_sub ((h _ _).const_mul _) ((h _ _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_sub (hw.integrable_eval _) (hw.integrable_eval _),
      integral_sub (hw.integrable_eval _) (hw.integrable_eval _)]
    simp only [hw.integral_eval, sub_zero, mul_zero]
  rw [hz.map_eq_gaussianReal, he, ← covariance_self hz.aemeasurable, cov_one hw, toNNReal_one]

variable {ι : Type} [Fintype ι]

private theorem joint (c : ι → Cut) (hw : IsPreBrownianReal W P) :
    HasGaussianLaw (fun ω i => Z W (c i) ω) P := by
  classical
  let s := Finset.univ.image c
  let L : (s → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨c i,
      Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
  exact ((gaussian hw).hasGaussianLaw s).map_fun L

/-- A compatible family of cuts gives a vector of independent standard
normal coordinates, directly from the Brownian finite-dimensional laws. -/
theorem haar_law (c : ι → Cut) (h : Pairwise (fun i j => (c i).Compatible (c j)))
    (hw : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    MeasurePreserving (fun ω i => (c i).contrast (fun t => W t.toNNReal ω)) P (law ι) := by
  have := hw.isGaussianProcess.isProbabilityMeasure
  have hi : iIndepFun (fun i => Z W (c i)) P :=
    (joint c hw).iIndepFun_of_covariance_eq_zero fun _ _ hij => cov_zero hw (h hij)
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((gaussian hw).hasGaussianLaw_eval (c i)).aemeasurable)).mp hi
  simp_rw [Z_law hw] at he
  simp_rw [← Z_eq]
  exact ⟨Measurable.of_eval fun i => by unfold Z; fun_prop, he⟩

end OracleCount.Knot.Cut
