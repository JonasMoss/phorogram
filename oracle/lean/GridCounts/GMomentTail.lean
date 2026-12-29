module
public import GridCounts.PathEmpirical
import GridCounts.GMomentBox
import Mathlib.Tactic

/-! # The KMT bridge and Brownian endpoint outside one exceptional set

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). The cost of
discarding a sample is quadratic in the number of cells. Keep it small
by making both failure probabilities of order n⁻².
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem exp_tail {n : ℕ} (hn : 1 ≤ n) :
    exp (-(2*log (n:ℝ))) = ((n:ℝ)^2)⁻¹ := by
  rw [exp_neg, two_mul, exp_add, exp_log (by positivity), sq]

theorem moment_tail {f : ℝ → ℝ} (hf : H1Density f) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ n : ℕ, 1 ≤ n →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (W : ℝ≥0 → Ω → ℝ) (E : Set Ω),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧ IsBrownianReal W μ ∧
        MeasurableSet E ∧ μ.real E ≤ K/(n:ℝ)^2 ∧ ∀ ω ∉ E,
          |W 1 ω| ≤ 2*log (n:ℝ) ∧ ∀ t ∈ Icc (0:ℝ) 1,
            |bridgeError f (X ω) (fun s => W s ω) t| ≤ C * log (n:ℝ) := by
  obtain ⟨C,hC,K,hK,c,hc,h⟩ := Penalised.exists_density_kmt hf
  refine ⟨C+2/c,by positivity,K+4,by positivity,?_⟩
  intro n hn
  obtain ⟨Ω,mΩ,μ,hμ,X,W,hX,hw,hk⟩ := h n hn
  let A := {ω | ∃ t ∈ Icc (0:ℝ) 1,
    (C+2/c)*log (n:ℝ) < |bridgeError f (X ω) (fun s => W s ω) t|}
  let B := {ω | 2*log (n:ℝ) < |W 1 ω|}
  have ha : μ.real A ≤ K/(n:ℝ)^2 := by
    have h' := hk (2/c*log (n:ℝ)) (by positivity)
    rw [← add_mul,show -c * (2/c*log (n:ℝ)) = -(2*log (n:ℝ)) by field_simp,
      exp_tail hn,← div_eq_mul_inv] at h'
    exact h'
  have hb : μ.real B ≤ 4/(n:ℝ)^2 := by
    have h' := normal_abs_tail (hw.toIsPreBrownianReal.hasLaw_eval 1) zero_lt_one (2*log (n:ℝ))
    simpa only [NNReal.coe_one,sqrt_one,mul_one,exp_tail hn,div_eq_mul_inv] using h'
  refine ⟨Ω,mΩ,μ,hμ,X,W,toMeasurable μ (A ∪ B),hX,hw,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [show μ.real (toMeasurable μ (A ∪ B)) = μ.real (A ∪ B) by simp [measureReal_def],
      add_div]
    exact (measureReal_union_le A B).trans (add_le_add ha hb)
  intro ω hω
  have hgood : ω ∉ A ∪ B := fun he => hω (subset_toMeasurable μ _ he)
  exact ⟨le_of_not_gt (fun he => hgood (.inr he)),fun t ht =>
    le_of_not_gt (fun he => hgood (.inl ⟨t,ht,he⟩))⟩

end OracleCount.GridCone
