module
public import GridCounts.VisitBudget
import Mathlib.Tactic

/-! # A uniform budget for visits on nearly flat intervals

For oracle/notes/ratio-one-general.md, §3, Lemma 2(ii). Use blocks of
natural length R with δ R √R = 1. The derivative contribution to the
energy is 36 δ² R³ = 36, independently of the slope scale δ.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem flat_budget {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {R δ : ℝ}, 1 ≤ R → 0 < δ → δ*R*√R = 1 →
      ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n : ℕ} {a T G A B w : ℝ}, VisitData f n T G A B m M (3*δ) R →
      M*R/T ≤ 1/2 → 0 < w → (∀ {u : ℝ}, w ≤ u → 2 ≤ (n:ℝ)*(m*u/T)) →
      ∃ (K : ℕ) (V : (Fin n → ℝ) → ℝ), T*(B-A) ≤ (2:ℝ)^K*w ∧
        Measurable V ∧ (∀ z, 0 ≤ V z) ∧ Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ 16*(H*R)/w ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ x j, VisitFit z T G a A B (3*δ) 0 x j →
          ((∑ r ∈ Finset.range K, knotVisits x j A B T ((2:ℝ)^r*w) : ℕ) : ℝ) ≤ V z := by
  obtain ⟨H,hH,h⟩ := visit_budget_uniform hm hM (1 + (36*M + 36)/m)
  refine ⟨H,hH,?_⟩
  intro R δ hR _ hδ
  refine h hR le_rfl ?_
  have he : δ^2*R^3 = 1 := by
    calc
      δ^2*R^3 = (δ*R*√R)^2 := by
        rw [mul_pow,sq_sqrt (zero_le_one.trans hR)]
        ring
      _ = 1 := by rw [hδ,one_pow]
  unfold visitFactor
  rw [show (2*(3*δ)^2+2*(3*δ)^2)*R^3 = 36*(δ^2*R^3) by ring,he]
  ring

end OracleCount.GridCone
