module

public import HaarRisk.GaussianClock
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! # A Gaussian path plus a fixed path

Let f be the covariance of a Gaussian path X with one of its linear functionals ξ, and v the
variance of ξ. Then P(X+f ∈ E) ≤ r P(X ∈ E) + e^v/r for all r > 0 (`shift_le`). So an event that is
likely for the shifted path is not unlikely for the path itself. Only the direction of ξ is moved,
and the rest of the path is independent of it. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk

theorem pdf_shift {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    gaussianPDFReal v v x ≤ r * gaussianPDFReal 0 v x + Real.exp v/r * gaussianPDFReal (2*v) v x := by
  have hv0 : (0:ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  simp only [gaussianPDFReal]
  set c := (√(2 * Real.pi * v))⁻¹
  have hc : 0 ≤ c := by positivity
  set a := Real.exp (-(x-v)^2/(2*v)) with ha
  have h1 : Real.exp (-(x-0)^2/(2*v)) * (Real.exp v * Real.exp (-(x-2*v)^2/(2*v))) = a^2 := by
    rw [ha, ← Real.exp_add, ← Real.exp_add, pow_two (Real.exp _), ← Real.exp_add]
    congr 1; field_simp; ring
  set a0 := Real.exp (-(x-0)^2/(2*v))
  set a2 := Real.exp v * Real.exp (-(x-2*v)^2/(2*v)) with ha2
  have key : a ≤ r*a0 + a2/r := by
    have h2 : r*a0*(a2/r) = a^2 := by rw [← h1]; field_simp
    have p1 : 0 < r*a0 := by positivity
    have p2 : 0 < a2/r := by positivity
    have p3 : 0 < a := Real.exp_pos _
    nlinarith [sq_nonneg (r*a0 - a2/r)]
  calc _ ≤ c*(r*a0 + a2/r) := mul_le_mul_of_nonneg_left key hc
    _ = _ := by rw [ha2]; ring

theorem real_shift {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) (s : Set ℝ) :
    gaussianReal v v s ≤ ENNReal.ofReal r * gaussianReal 0 v s + ENNReal.ofReal (Real.exp v/r) := by
  rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv]
  calc _ ≤ ∫⁻ x in s, (ENNReal.ofReal r * gaussianPDF 0 v x +
        ENNReal.ofReal (Real.exp v/r) * gaussianPDF (2*v) v x) := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg hr.le (gaussianPDFReal_nonneg _ _ _))
            (mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))]
        exact ENNReal.ofReal_le_ofReal (pdf_shift hv hr x)
    _ = ENNReal.ofReal r * (∫⁻ x in s, gaussianPDF 0 v x) +
        ENNReal.ofReal (Real.exp v/r) * ∫⁻ x in s, gaussianPDF (2*v) v x := by
        rw [lintegral_add_left ((measurable_gaussianPDF _ _).const_mul _),
          lintegral_const_mul _ (measurable_gaussianPDF _ _),
          lintegral_const_mul _ (measurable_gaussianPDF _ _)]
    _ ≤ _ := by
        rw [← gaussianReal_apply _ hv, ← gaussianReal_apply _ hv]
        gcongr
        exact mul_le_of_le_one_right' prob_le_one

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ}

/-- **The shift.** -/
theorem shift_le (h : GaussianClock μ X A) (I : Finset ι) (α t : ι → ℝ) {f : ℝ → ℝ}
    (hf : ∀ x, f x = ∑ i ∈ I, α i * A (min (t i) x)) {r : ℝ} (hr : 0 < r)
    {E : Set (ℝ → ℝ)} (hE : MeasurableSet E) :
    μ {ω | (fun x => X x ω + f x) ∈ E} ≤ ENNReal.ofReal r * μ {ω | (fun x => X x ω) ∈ E} +
      ENNReal.ofReal (Real.exp (∑ i ∈ I, α i * f (t i))/r) := by
  classical
  have := h.gaussian.isProbabilityMeasure
  let ξ : Ω → ℝ := fun ω => ∑ i ∈ I, α i * X (t i) ω
  have hξm : Measurable ξ := Finset.measurable_fun_sum _ fun i _ => (h.measurable _).const_mul _
  have m2 (x : ℝ) : MemLp (X x) 2 μ := (h.gaussian.hasGaussianLaw_eval x).memLp_two
  have mξ : MemLp ξ 2 μ := memLp_finsetSum _ fun i _ => (m2 _).const_mul _
  have c1 (x : ℝ) : cov[ξ, X x; μ] = f x := by
    rw [hf, covariance_fun_sum_left' (fun i _ => (m2 _).const_mul _) (m2 x)]
    exact Finset.sum_congr rfl fun i _ => by rw [covariance_const_mul_left, h.cov]
  set v := ∑ i ∈ I, α i * f (t i) with hv
  have c2 : Var[ξ; μ] = v := by
    rw [← covariance_self hξm.aemeasurable,
      covariance_fun_sum_right' (fun i _ => (m2 _).const_mul _) mξ]
    exact Finset.sum_congr rfl fun i _ => by rw [covariance_const_mul_right, c1]
  have hv0 : 0 ≤ v := c2 ▸ variance_nonneg _ _
  have hξ0 : ∫ ω, ξ ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => ((m2 _).integrable (by norm_num)).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, h.centered, mul_zero]
  rcases hv0.eq_or_lt with hz | hvp
  · -- no shift at all
    have h1 : ξ =ᵐ[μ] fun _ => 0 := by
      have := ae_eq_integral_of_variance_eq_zero mξ (c2.trans hz.symm)
      rwa [hξ0] at this
    have h2 : f = 0 := by
      funext x
      rw [← c1, covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1] with ω hω
      simp [hω, hξ0]
    rw [h2, ← hz, Real.exp_zero]
    simp only [Pi.zero_apply, add_zero]
    rcases le_total 1 r with h3 | h3
    · refine le_add_right ?_
      calc _ = 1 * μ _ := (one_mul _).symm
        _ ≤ _ := by gcongr; exact ENNReal.one_le_ofReal.2 h3
    · refine le_add_left (prob_le_one.trans ?_)
      exact ENNReal.one_le_ofReal.2 ((one_le_div hr).2 h3)
  let Y : ℝ → Ω → ℝ := fun x ω => 1 * X x ω + (-(f x/v)) * ξ ω
  have hYm (x : ℝ) : Measurable (Y x) := ((h.measurable x).const_mul _).add (hξm.const_mul _)
  have hj : IsGaussianProcess (Sum.elim Y fun _ : Unit => ξ) μ := by
    apply h.gaussian.of_isGaussianProcess
    intro s
    obtain ⟨x, a, b, he⟩ : ∃ (x a b : ℝ), ∀ ω, Sum.elim Y (fun _ : Unit => ξ) s ω =
        a * X x ω + b * ξ ω := by
      cases s with
      | inl x => exact ⟨x, 1, -(f x/v), fun ω => rfl⟩
      | inr _ => exact ⟨0, 0, 1, fun ω => by simp⟩
    refine ⟨insert x (I.image t),
      { toFun u := a * u ⟨x, by simp⟩ + b * ∑ i ∈ I.attach, α i.1 * u ⟨t i.1, by
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩
        map_add' u w := by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' c u := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun i _ => by ring }, fun ω => ?_⟩
    rw [he]
    change _ = a * X x ω + b * ∑ i ∈ I.attach, α i.1 * X (t i.1) ω
    rw [Finset.sum_attach I fun i => α i * X (t i) ω]
  have hind : IndepFun (fun ω x => Y x ω) ξ μ := by
    refine (hj.indepFun_of_covariance_eq_zero (fun x => (hYm x).aemeasurable)
      (fun _ => hξm.aemeasurable) fun x _ => ?_).comp measurable_id (measurable_pi_apply ())
    change cov[(fun ω => 1 * X x ω) + (fun ω => (-(f x/v)) * ξ ω), ξ; μ] = 0
    rw [covariance_add_left ((m2 x).const_mul _) (mξ.const_mul _) mξ, covariance_const_mul_left,
      covariance_const_mul_left, covariance_comm, c1, covariance_self hξm.aemeasurable, c2]
    field_simp; ring
  have gξ : HasGaussianLaw ξ μ := hj.hasGaussianLaw_eval (Sum.inr ())
  have hlaw : μ.map ξ = gaussianReal 0 v.toNNReal := by
    rw [gξ.map_eq_gaussianReal, hξ0, c2]
  have hYm' : Measurable (fun ω x => Y x ω) := Measurable.of_eval hYm
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hYm'.aemeasurable hξm.aemeasurable).1 hind
  rw [hlaw] at hprod
  have hvn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hvp).ne'
  let Φ : (ℝ → ℝ) × ℝ → ℝ → ℝ := fun q x => q.1 x + f x/v * q.2
  have hΦ : Measurable Φ := Measurable.of_eval fun x =>
    ((measurable_pi_apply x).comp measurable_fst).add (measurable_snd.const_mul _)
  have hΦ' : Measurable fun q : (ℝ → ℝ) × ℝ => Φ (q.1, q.2+v) :=
    hΦ.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  have hpair : Measurable fun ω => ((fun x => Y x ω), ξ ω) := hYm'.prodMk hξm
  have e1 : {ω | (fun x => X x ω + f x) ∈ E} =
      (fun ω => ((fun x => Y x ω), ξ ω)) ⁻¹' ((fun q : (ℝ → ℝ) × ℝ => Φ (q.1, q.2+v)) ⁻¹' E) := by
    ext ω
    have : Φ ((fun x => Y x ω), ξ ω + v) = fun x => X x ω + f x := by
      funext x
      change (1 * X x ω + (-(f x/v)) * ξ ω) + f x/v * (ξ ω + v) = _
      field_simp; ring
    simp only [mem_preimage, mem_ofPred_eq, this]
  have e2 : {ω | (fun x => X x ω) ∈ E} =
      (fun ω => ((fun x => Y x ω), ξ ω)) ⁻¹' (Φ ⁻¹' E) := by
    ext ω
    have : Φ ((fun x => Y x ω), ξ ω) = fun x => X x ω := by
      funext x
      change (1 * X x ω + (-(f x/v)) * ξ ω) + f x/v * ξ ω = _
      ring
    simp only [mem_preimage, mem_ofPred_eq, this]
  rw [e1, e2, ← Measure.map_apply hpair (hΦ' hE), ← Measure.map_apply hpair (hΦ hE), hprod,
    Measure.prod_apply (hΦ' hE), Measure.prod_apply (hΦ hE)]
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hYm'.aemeasurable).2 ‹_›
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal r * gaussianReal 0 v.toNNReal (Prod.mk y ⁻¹' (Φ ⁻¹' E)) +
        ENNReal.ofReal (Real.exp v/r)) ∂(μ.map fun ω x => Y x ω) := by
        refine lintegral_mono fun y => ?_
        have h1 := real_shift hvn hr (Prod.mk y ⁻¹' (Φ ⁻¹' E))
        rw [Real.coe_toNNReal _ hv0] at h1
        refine le_trans (le_of_eq ?_) h1
        have h2 := gaussianReal_map_add_const (μ := 0) (v := v.toNNReal) v
        rw [zero_add] at h2
        rw [← h2, Measure.map_apply (measurable_add_const _) (measurable_prodMk_left (hΦ hE))]
        rfl
    _ = _ := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ (measurable_measure_prodMk_left (hΦ hE)), lintegral_const,
          measure_univ, mul_one]

end OracleCount.MenuStrict
