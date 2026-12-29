module
public import GridCounts.VisitPhysical
public import GridCounts.VisitScaleSum
public import GridCounts.VisitRate
import Mathlib.Tactic

/-! # Visits summed over the scales used by the chain bound

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i).
Stop at the first width covering the interval. Each earlier scale
fits inside the fixed length bound, even when the last width exceeds it.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The same moment constant works on all intervals with a common
energy factor, with length measured by R. -/
theorem visit_budget_uniform {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (F : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {E D R β₀ : ℝ}, 1 ≤ R → 0 ≤ β₀ →
      visitFactor m M D E R β₀ = F →
      ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n : ℕ} {a T G A B w : ℝ}, VisitData f n T G A B m M E R →
      M*R/T ≤ 1/2 → 0 < w → (∀ {u : ℝ}, w ≤ u → 2 ≤ (n:ℝ)*(m*u/T)) →
      ∃ (K : ℕ) (V : (Fin n → ℝ) → ℝ), T*(B-A) ≤ (2:ℝ)^K*w ∧
        Measurable V ∧ (∀ z, 0 ≤ V z) ∧ Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ 16*(H*R)/w ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ x j, VisitFit z T G a A B D β₀ x j →
          ((∑ r ∈ Finset.range K, knotVisits x j A B T ((2:ℝ)^r*w) : ℕ) : ℝ) ≤ V z := by
  obtain ⟨H,hH,hp⟩ := visit_physical_uniform hm hM F
  refine ⟨H,hH,?_⟩
  intro E D R β₀ hR hb hF f _ n a T G A B w h hbig hw hc
  have hHR := mul_nonneg hH (zero_le_one.trans hR)
  obtain ⟨K,hK,hlt⟩ := visit_last_scale hw (T*(B-A))
  let I := fun (z : Fin n → ℝ) (p : (ℕ → ℝ) × ℕ) => VisitFit z T G a A B D β₀ p.1 p.2
  let visits := fun (r : ℕ) (_z : Fin n → ℝ) (p : (ℕ → ℝ) × ℕ) =>
    knotVisits p.1 p.2 A B T ((2:ℝ)^r*w)
  have hh : ∀ r < K, ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ z, 0 ≤ U z) ∧
      Integrable (fun z => U z ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ z, U z ^ 2 ∂iidLaw (densLaw f) n) ≤ H*R / ((2:ℝ)^r*w) ∧
      ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ p, I z p → (visits r z p:ℝ) ≤ U z := by
    intro r hr
    obtain ⟨U,hu,h0,hi,hb,ha⟩ := hp hR hb hF h hbig (by positivity) ((hlt r hr).le.trans h.size)
      (hc (le_mul_of_one_le_left hw.le (one_le_pow₀ (by norm_num))))
    refine ⟨U,hu,h0,hi,hb,?_⟩
    filter_upwards [ha] with z hz
    exact fun p hp => hz hp
  obtain ⟨V,hv,h0,hi,hb,ha⟩ := visit_scale_sum I visits hw hHR hh
  refine ⟨K,V,hK,hv,h0,hi,hb,?_⟩
  filter_upwards [ha] with z hz
  exact fun x j => hz (x,j)

theorem visit_budget {m M E D R β₀ : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hR : 1 ≤ R) (hb : 0 ≤ β₀) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n : ℕ} {a T G A B w : ℝ}, VisitData f n T G A B m M E R →
      M*R/T ≤ 1/2 → 0 < w → (∀ {u : ℝ}, w ≤ u → 2 ≤ (n:ℝ)*(m*u/T)) →
      ∃ (K : ℕ) (V : (Fin n → ℝ) → ℝ), T*(B-A) ≤ (2:ℝ)^K*w ∧
        Measurable V ∧ (∀ z, 0 ≤ V z) ∧ Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ 16*H/w ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ x j, VisitFit z T G a A B D β₀ x j →
          ((∑ r ∈ Finset.range K, knotVisits x j A B T ((2:ℝ)^r*w) : ℕ) : ℝ) ≤ V z := by
  obtain ⟨H,hH,h⟩ := visit_budget_uniform hm hM (visitFactor m M D E R β₀)
  exact ⟨H*R,mul_nonneg hH (zero_le_one.trans hR),h hR hb rfl⟩

end OracleCount.GridCone
