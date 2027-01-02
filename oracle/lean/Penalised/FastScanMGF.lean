module
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-! Distributional uniqueness from a real moment-generating function on
an open interval containing zero. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMGF
open MeasureTheory ProbabilityTheory Filter Topology Set
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {X : Ω → ℝ} {Y : Ξ → ℝ} {d : ℝ}

omit [IsFiniteMeasure μ] in
theorem analytic (h : ∀ t < d, mgf X μ t ≠ 0) :
    AnalyticOnNhd ℂ (complexMGF X μ) {z : ℂ | z.re < d} := by
  have hsub : Iio d ⊆ integrableExpSet X μ := by
    intro t ht
    by_contra hn
    exact h t ht (integral_undef hn)
  exact analyticOnNhd_complexMGF.mono (fun _ hz =>
    (interior_maximal hsub isOpen_Iio) hz)

theorem unique (hx : AEMeasurable X μ) (hy : AEMeasurable Y ν) (hd : 0 < d)
    (hn : ∀ t < d, mgf X μ t ≠ 0)
    (he : ∀ t < d, mgf X μ t = mgf Y ν t) :
    μ.map X = ν.map Y := by
  have hn' (t : ℝ) (ht : t < d) : mgf Y ν t ≠ 0 := (he t ht).symm ▸ hn t ht
  have hreal : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF X μ x = complexMGF Y ν x := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with t ht
    rw [complexMGF_ofReal,complexMGF_ofReal,he t ht]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), complexMGF X μ z = complexMGF Y ν z := by
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨xs,hs,h⟩ := hreal
    refine ⟨fun n => xs n,?_,h⟩
    rw [tendsto_nhdsWithin_iff] at hs ⊢
    exact ⟨by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hs.1,
      by simpa using hs.2⟩
  have h := (analytic hn).eqOn_of_preconnected_of_frequently_eq (analytic hn')
    ((convex_Iio d).linear_preimage Complex.reLm).isPreconnected
    (z₀ := 0) (by simpa) hfreq
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hx,← complexMGF_mul_I hy]
  exact h (by simp [hd])

theorem squares (hx : Measurable X) (hy : Measurable Y) (hd : 0 < d)
    (hn : ∀ t < d, mgf (fun x => X x ^ 2) μ t ≠ 0)
    (he : ∀ t < d, mgf (fun x => X x ^ 2) μ t = mgf (fun y => Y y ^ 2) ν t)
    (hp : ∀ᵐ x ∂μ, 0 ≤ X x) (hq : ∀ᵐ y ∂ν, 0 ≤ Y y) :
    μ.map X = ν.map Y := by
  have h := congrArg (fun m : Measure ℝ => m.map Real.sqrt)
    (unique (by fun_prop) (by fun_prop) hd hn he)
  simp only [Measure.map_map Real.continuous_sqrt.measurable (by fun_prop :
    Measurable (fun x => X x ^ 2)),Measure.map_map Real.continuous_sqrt.measurable
    (by fun_prop : Measurable (fun y => Y y ^ 2))] at h
  exact (Measure.map_congr (hp.mono fun _ h => (Real.sqrt_sq h).symm)).trans
    (h.trans (Measure.map_congr (hq.mono fun _ h => Real.sqrt_sq h)))

end OracleCount.Penalised.Extreme.Fast.ScanMGF
