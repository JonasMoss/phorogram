module
public import GridCounts.WindowWeightPoisson
import Mathlib.Tactic

/-! # Weighted slope tests for Poisson counts

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The first
slope is fixed. Candidates for the second bin may overlap. The
integer cutoff q can be truncated at the boundary of the interval.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal

variable {ι : Type*} {F : Filter ι} {L T : ι → ℝ} {m M : ℝ}

/-- At every sufficiently large index and every level, the Poisson
slope-test probabilities contract at the weighted one-step rate.
Only the marginal laws of the candidate second counts are needed. -/
theorem weighted_poisson_eventually
    (hL : Tendsto L F atTop) (hT : ∀ᶠ i in F, 0 < T i)
    (hsmall : (fun i => (L i)^((4:ℝ)/5)*log (L i)) =o[F] T)
    (hm : 0 < m) (hM : 0 ≤ M) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in F,
      let w := (L i)^(-(2:ℝ)/5)
      ∀ {β Y a s : ℝ} {q : ℕ}, |β| ≤ B → 1 ≤ Y → 0 < a → a ≤ c*Y*w →
        q ≤ ⌊L i*(c*Y*w)⌋₊ →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ → Ω → ℕ} {r : ℕ → ℝ≥0},
          (∀ j ∈ range q, HasLaw (N (j+1)) (poissonMeasure (r (j+1))) μ ∧
            m*(T i)^2*(((j+1:ℕ):ℝ)/L i) ≤ (r (j+1):ℝ)) →
          (∑ j ∈ range q, let b := ((j+1:ℕ):ℝ)/L i
            μ.real {ω | slopePass M β (L i) (T i) a b s (r (j+1)) (N (j+1) ω)} / √b)
              ≤ Y^2*√Y/16 / √a := by
  obtain ⟨C,hC,hprob⟩ := poisson_transition_bound hm
  obtain ⟨c,hc,hc1,he⟩ := weighted_natural_eventually hL hT hsmall hC.le M B
  refine ⟨c,hc,hc1,?_⟩
  filter_upwards [he,hT,hL.eventually_gt_atTop 0] with i h hti hli
  intro w β Y a s q hβ hY ha hax hq Ω _ μ N r hN
  let P (k : ℕ) := if k ≤ q then
    μ.real {ω | slopePass M β (L i) (T i) a ((k:ℝ)/L i) s (r k) (N k ω)} else 0
  have hp (j : ℕ) : P (j+1) ≤
      C*(2*transitionRadius M β (L i) a (((j+1:ℕ):ℝ)/L i)+1/T i)/√(((j+1:ℕ):ℝ)/L i) := by
    unfold P
    split_ifs with hj
    · obtain ⟨hn,hr⟩ := hN j (mem_range.mpr hj)
      exact hprob hn hM hti ha (by positivity) hr
    · unfold transitionRadius
      positivity
  have heq := h hβ (by positivity : 0 ≤ 1/T i) le_rfl hY ha hax (P := P) (fun j _ => hp j)
  rw [← sum_subset (range_mono hq) (fun j _ hj => by
    simp only [mem_range,not_lt] at hj
    simp [P,show ¬j+1 ≤ q by omega])] at heq
  refine le_trans (le_of_eq ?_) heq
  exact sum_congr rfl (fun j hj => by simp [P,mem_range.mp hj])

end OracleCount.GridCone
