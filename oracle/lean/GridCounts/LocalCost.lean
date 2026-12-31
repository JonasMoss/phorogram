module
public import GridCounts.LocalConditional
public import GridCounts.LocalCostCount
public import GridCounts.LocalError
import Mathlib.Tactic

/-! # The mean cost of replacing both scores

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Center each
coordinate by the mean change from the outside sample. Integrate
the conditional bound using the two absolute deviations and the
expected number of observations in the windows.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem shiftCost_bound {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} {Y : ℝ → ScorePair} {B M m d : ℝ}
    (ha : MeasurableSet A) (hy : Measurable Y) (hd : 0 < d)
    (h1 : ∀ t ∈ A, |(Y t).1| ≤ B) (h2 : ∀ t ∈ A, |(Y t).2| ≤ B)
    (h1m : MemLp (fun t => (Y t).1) 2 Q) (h2m : MemLp (fun t => (Y t).2) 2 Q)
    (h1e : (∫ t, (Y t).1 ^ 2 ∂Q) ≤ M) (h2e : (∫ t, (Y t).2 ^ 2 ∂Q) ≤ M) (n : ℕ) :
    ∃ c : ScorePair, Integrable (fun z => shiftCost A Y m d c z.1 z.2)
        ((iidLaw P n).prod (iidLaw Q n)) ∧
      2 * (∫ z, shiftCost A Y m d c z.1 z.2 ∂(iidLaw P n).prod (iidLaw Q n)) +
        P.real A ≤ localError n (P.real A) m d B M := by
  obtain ⟨c₁,hi₁,he₁⟩ := fill_change_bound (P := P) ha hy.fst h1 h1m h1e n
  obtain ⟨c₂,hi₂,he₂⟩ := fill_change_bound (P := P) ha hy.snd h2 h2m h2e n
  obtain ⟨hi,he⟩ := countIn_iid (P := P) ha n
  let μ := (iidLaw P n).prod (iidLaw Q n)
  have hc : Integrable (fun z => (countIn A (draw n z.1) : ℝ)) μ :=
    measurePreserving_fst.integrable_comp_of_integrable hi
  have hc' := hc.const_mul (2 / (n:ℝ))
  have hs := (hi₁.add hi₂).div_const d
  have hs' := ((integrable_const (2:ℝ)).add hs).const_mul (2 / √((n:ℝ)/2*m))
  refine ⟨(c₁,c₂),hc'.add hs',?_⟩
  simp only [Pi.add_apply] at hs hs'
  simp only [shiftCost,localError]
  rw [integral_add hc' hs',integral_const_mul,integral_const_mul,
    integral_fun_fst (fun X => (countIn A (draw n X) : ℝ)),probReal_univ,one_smul,he,
    integral_add (integrable_const (2:ℝ)) hs,integral_const,probReal_univ,one_smul,
    integral_div,integral_add hi₁ hi₂]
  gcongr

end OracleCount.GridCone
