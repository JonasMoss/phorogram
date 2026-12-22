module

public import H1Counts.Main
public import H1Counts.Public

/-! The lower bound for H¹ densities, in probability and in expectation, and
the special case of a density whose derivative is nonzero on some interval. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ}

theorem H1Density.lower_event (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      1-δ ≤ (iidLaw (densLaw f) n).real {X | c*(n:ℝ)^(2/3:ℝ) ≤ loCount f X} := by
  have hp := h.prob
  obtain ⟨c, hc, hE⟩ := h.dens.lower (by
    obtain ⟨x, hx, hx'⟩ := hne; exact ⟨x, hx, by rwa [ext_eq hx]⟩)
  refine ⟨c, hc, fun δ hδ => ?_⟩
  filter_upwards [hE δ hδ] with n hn
  obtain ⟨E, hEm, hEp, hEc⟩ := hn
  rw [h.law_ext] at hEp
  have h1 : (iidLaw (densLaw f) n).real E = 1 - (iidLaw (densLaw f) n).real Eᶜ := by
    rw [probReal_compl_eq_one_sub hEm]; ring
  have h2 : E ⊆ {X | c*(n:ℝ)^(2/3:ℝ) ≤ loCount f X} := by
    intro X hX
    obtain ⟨ε, hε, hP⟩ := hEc X hX
    rw [mem_ofPred_eq, ← counts_ext.1]
    obtain ⟨k, hk, hk'⟩ := loCount_least (ext f) X
    obtain ⟨B, hB, hb, rfl⟩ := hk.1 ε hε
    rw [hk']
    refine hP B ⟨hB, fun C hC => ?_⟩
    have := hb C hC
    rwa [hB.histLoss_cont X h.dens.cont, hC.histLoss_cont X h.dens.cont] at this
  have h3 := measureReal_mono (μ := iidLaw (densLaw f) n) h2
  linarith

/-- With probability tending to one the smallest optimal count is at least c n^{2/3}. -/
theorem h1_lower_probability (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c > 0, Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | c*(n:ℝ)^(2/3:ℝ) ≤ loCount f X}) atTop (𝓝 1) := by
  have hp := h.prob
  obtain ⟨c, hc, hE⟩ := h.lower_event hne
  refine ⟨c, hc, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hE (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
  linarith

/-- The smallest optimal count has expectation at least c n^{2/3}. -/
theorem h1_lower_expectation (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(2/3:ℝ) ≤ ∫ X, loCount f X ∂iidLaw (densLaw f) n := by
  have hp := h.prob
  obtain ⟨c, hc, hE⟩ := h.lower_event hne
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [hE (1/2) (by norm_num)] with n hn
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n)
    (Eventually.of_forall fun X => (counts_range f X).1) (h.counts_integrable n).1
    (c*(n:ℝ)^(2/3:ℝ))
  refine le_trans ?_ hm
  have h0 : 0 ≤ c*(n:ℝ)^(2/3:ℝ) := by positivity
  change _ ≤ _ * (iidLaw (densLaw f) n).real _
  nlinarith

/-- Special case: f' does not vanish on some interval. Continuity of f' is not needed. -/
theorem h1_lower_of_slope (h : H1Density f) {u v : ℝ} (huv : u < v) (hs : Ioo u v ⊆ Icc 0 1)
    (hf : ∀ x ∈ Ioo u v, deriv f x ≠ 0) :
    ∃ c > 0, Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | c*(n:ℝ)^(2/3:ℝ) ≤ loCount f X}) atTop (𝓝 1) := by
  refine h1_lower_probability h ?_
  by_contra! hall
  have hx : (u+v)/2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  apply hf _ hx
  have h1 : f =ᶠ[𝓝 ((u+v)/2)] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hall y (hs hy)
  rw [h1.deriv_eq, deriv_const]

end OracleCount
