module
public import GridCounts.PriceMeanBound
public import GridCounts.PriceUnit
import Mathlib.Tactic

/-! # The finite-window Gaussian comparison (3.2)

For oracle/notes/ratio-one-general.md §3, Corollary 3. The error
constant is independent of the number of edges k, the mesh u and
the signed tilt in [-1,1]. The intensity is evaluated at θ = u³.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem line_mean :
    ∃ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ k : ℕ, 0 < k →
      |(∫ p, (lineBins k u β p : ℝ) ∂lineLaw) - (k:ℝ)*latticePsi (u^3) β| ≤
        B * (1/u)^((1:ℝ)/5) := by
  obtain ⟨C,c,u₀,_,hc,hu₀,h⟩ := wiener_line_rate
  obtain ⟨v,hv,hp⟩ := lattice_prices 1
  obtain ⟨B,hB,hm⟩ := price_unit
  let K := windowConstant (max 1 (2*C)) c 4
  have hK : 0 ≤ K := windowConstant_nonneg ..
  refine ⟨K*√B+1,by positivity,?_⟩
  filter_upwards [hm,priceKnots_optimal 1,Ioo_mem_nhdsGT (lt_min one_pos (lt_min hu₀ hv))]
    with u hunit hopt hsmall β hβ k hk
  obtain ⟨hu,h₁⟩ := hsmall
  obtain ⟨hu1,hu',hv'⟩ := (show u ≤ 1 ∧ u ≤ u₀ ∧ u ≤ v by simpa only [le_min_iff] using h₁.le)
  let s := (1/u)^((1:ℝ)/5)
  have hs : 1 ≤ s := one_le_rpow ((one_le_div hu).mpr hu1) (by norm_num)
  have hs' := zero_lt_one.trans_le hs
  have hen (L : ℝ) : ∃ V : Path × Path → ℝ, MemLp V 2 lineLaw ∧
      (∫ p, V p ^ 2 ∂lineLaw) ≤ (s*√B)^2 ∧ ∀ᵐ p ∂lineLaw, LineEnvelope u β L (V p) p := by
    obtain ⟨V,hme,hi,hv,hg⟩ := hunit 0 L β hβ
    have hmem := (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mpr hi
    refine ⟨fun p => s * V p,hmem.const_mul s,?_,?_⟩
    · simp only [mul_pow,integral_const_mul,sq_sqrt hB.le]
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    · filter_upwards [hg] with p hp'
      exact ⟨mul_nonneg hs'.le hp'.1,hp'.2⟩
  have he := line_boundary hu hk hc (show 0 ≤ s*√B by positivity) (hp hu hv' hβ)
    (fun L d => h 0 u L d hu hu') (hopt 0 β hβ) hen
  exact (line_expectation hu hk he).trans (show K*(s*√B)+1 ≤ (K*√B+1)*s by
    linarith only [hs])

end OracleCount.GridCone
