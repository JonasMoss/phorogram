module

public import PriceLaw
public import PriceLimit.Law

/-! # Exact constants for few bins, without hypotheses

One constant c > 0 serves all densities. It is the limit in `exists_priceLaw`. Together with
`few_limit`, `few_shape_all` and `needed_limit` of the library `PriceLaw` this gives `few_bins`. -/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open Budget Tolerance

/-- **Few bins.** There is one c > 0 such that for every density f in H¹[0,1] that is not uniform,
with Q = ∫ |f'|^{2/3} f^{-1/6} finite:
the excess of the best loss with l n^{1/3} bins is 5^5/6^6 c^6 Q^6 l^{-5} as l → ∞,
the density of these bins tends to |f'|^{2/3} f^{-1/6} / Q in L¹,
and the number of bins needed for a loss within δ n^{-2/3} of the oracle, divided by n^{1/3}, is
5 · 6^{-6/5} (c Q)^{6/5} δ^{-1/5} as δ → 0. -/
theorem few_bins : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) →
    budgetQ f ≠ ⊤ →
    Tendsto (fun l : ℝ => l^5 * (budgetG f l - oracleC f)) atTop
      (𝓝 (5^5/6^6 * c^6 * (budgetQ f).toReal^6)) ∧
    (∀ T : ℝ → ℝ, (∀ l, 0 < l → 0 ≤ T l ∧
        ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f (T l) - l*T l) →
      Tendsto (fun l : ℝ => ∫ x in (0:ℝ)..1, |binDens f (T l) x / l -
        |deriv f x|^(2/3:ℝ) * f x^(-(1/6):ℝ) / (budgetQ f).toReal|) atTop (𝓝 0)) ∧
    Tendsto (fun δ : ℝ => δ^(1/5:ℝ) * needL f δ) (𝓝[>] 0)
      (𝓝 (5/6^(6/5:ℝ) * (c * (budgetQ f).toReal)^(6/5:ℝ))) := by
  obtain ⟨c, hc, hP⟩ := exists_priceLaw
  exact ⟨c, hc, fun f h hne hQ => ⟨few_limit hP h hne hQ, fun T hT => few_shape hP h hne hQ hT,
    needed_limit hP h hne hQ⟩⟩

end OracleCount.PriceLimit
