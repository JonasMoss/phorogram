module
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Finite selection checks for the fixed-offset argument. The shift law and
conditional probability estimates are hypotheses, not assertions about Brownian paths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CurveAudit
open MeasureTheory Set
open scoped Function

variable {ι Ω I : Type*}

/-- On translating a tuple, an unshared coordinate gives the main gain.
The discrepancies of the remaining coefficients are charged separately. -/
theorem gain_gap [Fintype I] {a b : I → ℝ} {c ε : ℝ}
    (j : I) (ha : ∀ i, c-ε ≤ a i) (hb : ∀ i, b i ≤ c+ε)
    (hj : b j = 0) :
    c+ε - (Fintype.card I : ℝ)*(2*ε) ≤ (∑ i, a i) - ∑ i, b i := by
  classical
  have h (i : I) : (if i = j then c+ε else 0) - 2*ε ≤ a i - b i := by
    split
    · subst i
      linarith only [ha j,hj]
    · linarith only [ha i,hb i]
  simpa [Finset.sum_sub_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The two Gaussian ramps on one cell. This compares the exponents
of the shifted and original densities, for both signs of the increments. -/
theorem ramp_cost {x y δ b K : ℝ} (hb : 0 < b) (hd : 0 ≤ δ)
    (hx : |x| ≤ K) (hy : |y| ≤ K) :
    ((x-δ)^2+(y+δ)^2)/(2*b) - (x^2+y^2)/(2*b) ≤ (2*K*δ+δ^2)/b := by
  rw [← sub_div,div_le_div_iff₀ (by positivity) hb]
  have h := mul_le_mul_of_nonneg_right
    (show y-x ≤ 2*K by linarith only [(abs_le.mp hx).1,(abs_le.mp hy).2]) hd
  linarith only [mul_le_mul_of_nonneg_right h hb.le]

variable [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- A near winner becomes a strict winner on its shifted event. Translated
events are disjoint even though the original events may overlap. -/
theorem near_tie_mass [IsProbabilityMeasure μ] {E : ι → Set Ω} (P : ι → Ω → ℝ) (T : ι → Ω → Ω)
    {slack r : ℝ} (hr : 0 < r)
    (hmeas : ∀ i, MeasurableSet (T i '' E i))
    (hmass : ∀ i, r * μ.real (E i) ≤ μ.real (T i '' E i))
    (hnear : ∀ i, ∀ ω ∈ E i, ∀ j, P j ω ≤ P i ω + slack)
    (hgap : ∀ i, ∀ ω ∈ E i, ∀ j, i ≠ j →
      slack < (P i (T i ω) - P i ω) - (P j (T i ω) - P j ω)) :
    ∑ i, μ.real (E i) ≤ 1/r := by
  let A := fun i => T i '' E i
  have win (i) {x} (hx : x ∈ A i) (j) (hne : i ≠ j) : P j x < P i x := by
    obtain ⟨ω,hω,rfl⟩ := hx
    linarith only [hnear i ω hω j,hgap i ω hω j hne]
  have disj : Pairwise (Disjoint on A) := by
    intro i j hne
    exact Set.disjoint_left.mpr fun _ hi hj =>
      (win i hi j hne).not_ge (win j hj i hne.symm).le
  rw [le_div_iff₀ hr, mul_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun i _ => hmass i)) ?_
  rw [← measureReal_iUnion_fintype (μ := μ) disj hmeas]
  exact measureReal_le_one

/-- The union of deviations costs only their conditional error times
the near-tie mass. No independence across candidates is needed. -/
theorem selected_error [IsFiniteMeasure μ] {E D : ι → Set Ω} {p r : ℝ} (hp : 0 ≤ p)
    (hmass : ∑ i, μ.real (E i) ≤ 1/r)
    (hdev : ∀ i, μ.real (D i) ≤ p * μ.real (E i)) :
    μ.real (⋃ i, D i) ≤ p/r := by
  refine (measureReal_iUnion_fintype_le D).trans
    ((Finset.sum_le_sum (fun i _ => hdev i)).trans ?_)
  rw [← Finset.mul_sum]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hmass hp

end OracleCount.Penalised.Extreme.Fast.CurveAudit
