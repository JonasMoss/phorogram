module
public import GridCounts.WindowWeightPoissonRow
public import Count.Splitting
import Mathlib.Tactic

/-! # Weighted transitions for the Poisson sample

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The candidate
sets A k may be the successive rightward bins from a fixed endpoint.
Their masses need only have the stated lower bound.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal

/-- The one-step row for the actual counts in a Poisson sample, for
arbitrary fixed first slope and all admissible candidate lengths. -/
theorem weighted_sample_eventually {ι : Type*} {F : Filter ι} {L T : ι → ℝ}
    (hL : Tendsto L F atTop) (hT : ∀ᶠ i in F, 0 < T i)
    (hsmall : (fun i => (L i)^((4:ℝ)/5)*log (L i)) =o[F] T)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in F,
      let w := (L i)^(-(2:ℝ)/5)
      ∀ {β Y a s : ℝ} {q : ℕ}, |β| ≤ B → 1 ≤ Y → 0 < a → a ≤ c*Y*w →
        q ≤ ⌊L i*(c*Y*w)⌋₊ →
        ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {A : ℕ → Set ℝ},
          (∀ j ∈ range q, MeasurableSet (A (j+1)) ∧
            m*(T i)^2*(((j+1:ℕ):ℝ)/L i) ≤ (n:ℝ)*μ.real (A (j+1))) →
          (∑ j ∈ range q, let b := ((j+1:ℕ):ℝ)/L i
            let r := (n:ℝ≥0)*(μ (A (j+1))).toNNReal
            (poissonSample μ n).real {ω |
              slopePass M β (L i) (T i) a b s r (countIn (A (j+1)) ω)} / √b)
              ≤ Y^2*√Y/16 / √a := by
  obtain ⟨c,hc,hc1,he⟩ := weighted_poisson_eventually hL hT hsmall hm hM B
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [he] with i h
  intro w β Y a s q hβ hY ha hax hq μ _ n A hA
  refine h (s := s) hβ hY ha hax hq (μ := poissonSample μ n)
    (N := fun k => countIn (A k)) (r := fun k => (n:ℝ≥0)*(μ (A k)).toNNReal) ?_
  intro j hj
  obtain ⟨hs,hr⟩ := hA j hj
  refine ⟨⟨(measurable_countIn hs).aemeasurable,countIn_law μ n hs⟩,?_⟩
  simpa only [NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
    measureReal_def] using hr

end OracleCount.GridCone
