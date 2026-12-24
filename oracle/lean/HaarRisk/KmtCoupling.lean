module
public import HaarRisk.CountComparison
public import HaarRisk.UniformQuantile
public import HaarRisk.BridgeLaw
public import HaarRisk.KmtRate

/-! Transfer a uniform empirical-process KMT bound to every density, respecting strict-left
counts and completing the bridge with an independent Gaussian endpoint. -/
open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information

/-- The uniform strong approximation needed here is a one-sample-size coupling. -/
def UniformKMT (C c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (U : Ω → Fin n → ℝ) (B : ℝ → Ω → ℝ) (D : Ω → ℝ),
    MeasurePreserving U μ (iidLaw uniformTime n) ∧ StandardBridge μ B ∧
    Measurable D ∧ (∀ ω, 0 ≤ D ω) ∧
    (∀ᵐ ω ∂μ, ∀ t ∈ Icc (0:ℝ) 1,
      |(n:ℝ)*(leftCDF (U ω) t - t) - √(n:ℝ)*B t ω| ≤ D ω) ∧
    (∀ x : ℝ, 0 ≤ x → μ.real {ω | C * log n + x < D ω} ≤ C * exp (-c*x))

private theorem normalize_count {m n a b t z d : ℝ} (hm : 0 < m) (hn : 0 < n)
    (he : m^3 = n) (hd : |n*(a-t) - √n*b| ≤ d) :
    |m*(a-t) - ((b+t*z)/√m - z/√m*t)| ≤ m/n*d := by
  have hs : √n = m*√m := by
    rw [← he,show m^3 = m^2*m by ring,sqrt_mul (sq_nonneg _),sqrt_sq hm.le]
  have h : m/n*√n = 1/√m := by
    rw [hs]
    field_simp
    nlinarith [show m^2 * (√m)^2 = n by rw [sq_sqrt hm.le, ← he]; ring]
  have he' : m*(a-t) - ((b+t*z)/√m - z/√m*t) = m/n*(n*(a-t)-√n*b) := by
    rw [mul_sub (m/n), ← mul_assoc, div_mul_cancel₀ _ hn.ne', ← mul_assoc, h]
    ring
  rw [he',abs_mul,abs_of_pos (div_pos hm hn)]
  exact mul_le_mul_of_nonneg_left hd (div_pos hm hn).le

private theorem normal_second : (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] using h

variable {C c : ℝ} {f : ℝ → ℝ}

theorem UniformKMT.compare (h : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c)
    (hf : H1Density f) {n : ℕ} (hn : 0 < n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → Fin n → ℝ) (Y : Ω → ℝ → ℝ) (D Z : Ω → ℝ), CountComparison μ f n (kmtRate C c n) X Y D Z := by
  obtain ⟨Ω,_,μ,_,U,B,D,hU,hB,hD,hpos,hdiff,ht⟩ := h n hn
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  let ν := gaussianReal 0 1
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hz : MemLp (id : ℝ → ℝ) 2 ν := IsGaussian.memLp_two_id
  obtain ⟨hi,hb⟩ := kmt_rate hn hC hc hD hpos ht
  refine ⟨Ω × ℝ, inferInstance, μ.prod ν, inferInstance, fun p => quantSample f (U p.1),
    fun p t => bridgeProcess B f (widthScale n) t p, fun p => D p.1, Prod.snd,
    ((quantSample_law hf n).comp hU).comp hfst,
    ⟨measurable_bridgeProcess hB f _, (hB.law hf hm).map_eq⟩, ?_, ?_, ?_,
    hz.integrable_sq.comp_snd μ, ?_⟩
  · filter_upwards [hfst.quasiMeasurePreserving.ae hdiff,
      (hU.comp hfst).quasiMeasurePreserving.ae (uniformTime_mem n)] with p hd hu
    intro x hx
    have htime := bridgeTime_mem hf x
    rw [bridgeTime,whiteEnd_eq hx] at htime
    simp only [quantSample_left hf (U := U p.1) hu hx, bridgeProcess, bridgeTime, whiteEnd_eq hx]
    exact normalize_count hm (by positivity) (scale_cube n) (hd _ htime)
  · simp only [mul_pow]
    exact (hi.comp_fst ν).const_mul _
  · rw [integral_fun_fst (fun ω => (widthScale n * widthScale n / n * D ω)^2),
        probReal_univ, one_smul]
    exact hb
  · rw [integral_fun_snd (fun z : ℝ => z^2), probReal_univ, one_smul]
    exact normal_second

end OracleCount.HaarRisk
