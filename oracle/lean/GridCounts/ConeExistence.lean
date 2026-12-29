module
public import GridCounts.ConeMany
public import GridCounts.ConeTwoSided
import Mathlib.Tactic

/-! # Almost sure attainment on the Gaussian line

For oracle/notes/ratio-one-general.md, §3, Lemma 1. For each fixed mesh
and offset the same full-probability event works for every bounded tilt.
No ergodic theorem or uniqueness of finite minimizers is needed.
-/

open Set Filter MeasureTheory ProbabilityTheory Real OracleCount.Penalised.Local
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem manySites_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ → ℝ} {a u C c : ℝ} (hc : 0 < c)
    (h : ∀ L d : ℝ, 1 ≤ d → P.real {ω | ¬ lineSite (Y ω) a u L d} ≤ C * exp (-c*√d)) :
    ∀ᵐ ω ∂P, manySites (Y ω) a u := by
  unfold manySites
  refine ae_all_iff.mpr fun m => ?_
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have hlim : Tendsto (fun x : ℝ => C * exp (-c*x) + C * exp (-c*x)) atTop (𝓝 0) := by
    have h1 := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero, add_zero] using
      (h1.const_mul C).add (h1.const_mul C)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hd : 1 ≤ x^2 := one_le_pow₀ hx
  have h1 := h m _ hd
  have h2 := h (-m-x^2) _ hd
  rw [sqrt_sq (by linarith : 0 ≤ x)] at h1 h2
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  intro ω hw
  by_cases hω : lineSite (Y ω) a u m (x^2)
  · exact Or.inr fun hh => hw ⟨x^2,hd,hω,hh⟩
  · exact Or.inl hω

/-- For each sufficiently fine lattice the optimal set exists a.s.,
simultaneously for every price β θ^(2/5) in a fixed bounded tilt range. -/
theorem wiener_line_exists (β₀ : ℝ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ a u : ℝ, 0 < u → u ≤ u₀ →
      ∀ᵐ p ∂wiener.prod wiener, ∀ β : ℝ, |β| ≤ β₀ →
        ∃ K, optimalLine (latticeSites a u) (fee (linePath p) id (β * (u^3) ^ ((2:ℝ)/5))) K := by
  obtain ⟨C,c,u₀,_,hc,hu₀,h⟩ := wiener_line_rate
  obtain ⟨v,hv,hp⟩ := lattice_prices β₀
  refine ⟨min u₀ v,lt_min hu₀ hv,?_⟩
  intro a u hu hf
  obtain ⟨hf,hv'⟩ := le_min_iff.mp hf
  have hm := manySites_ae (Y := linePath) (a := a) (u := u) hc
    (fun L d => h a u L d hu hf)
  filter_upwards [hm] with p hs β hβ
  exact hs.exists_optimal hu (hp hu hv' hβ).1 (hp hu hv' hβ).2

end OracleCount.GridCone
