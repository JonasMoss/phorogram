module
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic

/-! Midpoint normal innovations on a deterministic nested collection. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse.Innovations
variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

structure Cell where
  a : ℝ≥0
  h : ℝ≥0
  pos : 0 < h

def Cell.m (c : Cell) := c.a + c.h
def Cell.b (c : Cell) := c.m + c.h
def Cell.Outside (c : Cell) (t : ℝ≥0) := t ≤ c.a ∨ c.b ≤ t
def Cell.Avoids (c d : Cell) := c.Outside d.a ∧ c.Outside d.m ∧ c.Outside d.b
def z (B : ℝ≥0 → Ω → ℝ) (c : Cell) (ω : Ω) :=
  (√(2 * (c.h : ℝ)))⁻¹ * (2 * B c.m ω - B c.a ω - B c.b ω)

private theorem joint (h : IsPreBrownianReal B P) (c : ι → Cell) (t : κ → ℝ≥0) :
    IsGaussianProcess (Sum.elim (fun i => z B (c i)) (fun k => B (t k))) P := by
  apply h.isGaussianProcess.of_isGaussianProcess
  rintro (i|k)
  · exact ⟨{(c i).m,(c i).a,(c i).b},
      { toFun x := (√(2 * ((c i).h : ℝ)))⁻¹ * (2 * x ⟨(c i).m, by simp⟩ -
          x ⟨(c i).a, by simp⟩ - x ⟨(c i).b, by simp⟩)
        map_add' x y := by simp; ring
        map_smul' x y := by simp; ring }, by simp [z]⟩
  · exact ⟨{t k},
      { toFun x := x ⟨t k, by simp⟩
        map_add' x y := by simp
        map_smul' x y := by simp }, by simp⟩

private theorem normal (h : IsPreBrownianReal B P) (c : Cell) :
    HasGaussianLaw (z B c) P :=
  (joint h (fun _ : Unit => c) id).hasGaussianLaw_eval (.inl ())

private theorem expand (h : IsPreBrownianReal B P) {X : Ω → ℝ} (hx : MemLp X 2 P)
    (c : Cell) :
    cov[X, z B c; P] = (√(2 * (c.h : ℝ)))⁻¹ *
      (2 * cov[X, B c.m; P] - cov[X, B c.a; P] - cov[X, B c.b; P]) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have h₂ (t) := (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  unfold z
  have hm : MemLp (fun ω => 2 * B c.m ω - B c.a ω) 2 P := ((h₂ c.m).const_mul 2).sub (h₂ c.a)
  rw [covariance_const_mul_right, covariance_fun_sub_right hx
    hm (h₂ c.b),
    covariance_fun_sub_right hx ((h₂ c.m).const_mul 2) (h₂ c.a), covariance_const_mul_right]

private theorem eval_cov (h : IsPreBrownianReal B P) (c : Cell) (t : ℝ≥0) :
    cov[z B c, B t; P] = (√(2 * (c.h : ℝ)))⁻¹ *
      (2 * (min t c.m : ℝ≥0) - (min t c.a : ℝ≥0) - (min t c.b : ℝ≥0)) := by
  rw [covariance_comm, expand h (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
    h.covariance_eval, h.covariance_eval, h.covariance_eval]

theorem outside (h : IsPreBrownianReal B P) {c : Cell} {t : ℝ≥0} (ht : c.Outside t) :
    cov[z B c, B t; P] = 0 := by
  have ha : c.a ≤ c.m := le_self_add
  have hb : c.m ≤ c.b := le_self_add
  rw [eval_cov h]
  rcases ht with ht|ht
  · rw [min_eq_left (ht.trans ha), min_eq_left ht, min_eq_left (ht.trans (ha.trans hb))]
    ring
  rw [min_eq_right (hb.trans ht), min_eq_right (ha.trans (hb.trans ht)), min_eq_right ht]
  simp only [Cell.b, Cell.m, NNReal.coe_add]
  ring

theorem law (h : IsPreBrownianReal B P) (c : Cell) : HasLaw (z B c) (gaussianReal 0 1) P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hn := normal h c
  have ha : c.a ≤ c.m := le_self_add
  have hb : c.m ≤ c.b := le_self_add
  have hi (t) := (h.isGaussianProcess.hasGaussianLaw_eval t).integrable
  have he : ∫ ω, z B c ω ∂P = 0 := by
    unfold z
    have hm : Integrable (fun ω => 2 * B c.m ω - B c.a ω) P := ((hi c.m).const_mul 2).sub (hi c.a)
    rw [integral_const_mul, integral_sub hm (hi c.b),
      integral_sub ((hi c.m).const_mul 2) (hi c.a), integral_const_mul,
      h.integral_eval, h.integral_eval, h.integral_eval]
    ring
  have hv : Var[z B c; P] = 1 := by
    rw [← covariance_self hn.aemeasurable, expand h hn.memLp_two,
      outside h (c := c) (t := c.a) (.inl le_rfl), outside h (c := c) (t := c.b) (.inr le_rfl),
      eval_cov h, min_self, min_eq_right ha, min_eq_left hb]
    have hp : (0:ℝ) < c.h := c.pos
    simp only [Cell.m, NNReal.coe_add]
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * (c.h : ℝ))]
  exact ⟨hn.aemeasurable, by rw [hn.map_eq_gaussianReal, he, hv, Real.toNNReal_one]⟩

theorem independent (h : IsPreBrownianReal B P) (c : ι → Cell)
    (hc : Pairwise fun i j => (c i).Avoids (c j) ∨ (c j).Avoids (c i)) :
    iIndepFun (fun i => z B (c i)) P := by
  have hh (a b : Cell) (hab : a.Avoids b) : cov[z B a, z B b; P] = 0 := by
    rw [expand h (normal h a).memLp_two, outside h hab.1, outside h hab.2.1, outside h hab.2.2]
    ring
  have hi : iIndepFun (fun i ω (_ : Unit) => z B (c i) ω) P := by
    apply IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    · exact (joint h c id).comp_right (fun x : Σ _i : ι, Unit => Sum.inl x.1)
    · exact fun i _ => (normal h _).aemeasurable
    intro i j hij _ _
    rcases hc hij with h'|h'
    · exact hh _ _ h'
    rw [covariance_comm]
    exact hh _ _ h'
  exact hi.comp (fun _ x => x ()) (fun _ => measurable_pi_apply _)

theorem skeleton_independent (h : IsPreBrownianReal B P) (c : ι → Cell) (t : κ → ℝ≥0)
    (ht : ∀ i k, (c i).Outside (t k)) :
    IndepFun (fun ω i => z B (c i) ω) (fun ω k => B (t k) ω) P := by
  exact IsGaussianProcess.indepFun_of_covariance_eq_zero (joint h c t)
    (fun i => (normal h _).aemeasurable) (fun k => h.aemeasurable _)
    (fun i k => outside h (ht i k))

/-- Joint law of the revealed skeleton and all standardised bridge residuals.
The geometric condition allows nested cells in either orientation, as long as
no coarser midpoint lies strictly inside a finer cell. -/
theorem skeleton_product [Fintype ι] [Countable κ] (h : IsPreBrownianReal B P)
    (c : ι → Cell) (t : κ → ℝ≥0)
    (hc : Pairwise fun i j => (c i).Avoids (c j) ∨ (c j).Avoids (c i))
    (ht : ∀ i k, (c i).Outside (t k)) :
    HasLaw (fun ω => ((fun k => B (t k) ω), fun i => z B (c i) ω))
      ((P.map (fun ω k => B (t k) ω)).prod
        (Measure.pi (fun _ : ι => gaussianReal 0 1))) P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  exact IndepFun.hasLaw_prod (hasLaw_map (AEMeasurable.of_eval fun k => h.aemeasurable (t k)))
    ((independent h c hc).hasLaw_pi (fun _ => law h _)) (skeleton_independent h c t ht).symm

omit [MeasurableSpace Ω] in
/-- Recover the next grid value from the parent endpoints and innovation. -/
theorem midpoint (B : ℝ≥0 → Ω → ℝ) (c : Cell) (ω : Ω) :
    B c.m ω = (B c.a ω + B c.b ω + √(2 * (c.h : ℝ)) * z B c ω) / 2 := by
  have hp : (0:ℝ) < c.h := c.pos
  unfold z
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity)]
  ring

omit [MeasurableSpace Ω] in
/-- A bisection splits the Gaussian scale score into the old coarse
score and one centred innovation square. -/
theorem score_split (B : ℝ≥0 → Ω → ℝ) (c : Cell) (ω : Ω) :
    ((B c.m ω - B c.a ω)^2 / c.h - 1) + ((B c.b ω - B c.m ω)^2 / c.h - 1) =
      ((B c.b ω - B c.a ω)^2 / (2 * c.h) - 1) + (z B c ω ^ 2 - 1) := by
  have hp : (0:ℝ) < c.h := c.pos
  unfold z
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

end OracleCount.Penalised.Extreme.Fast.LongResponse.Innovations
