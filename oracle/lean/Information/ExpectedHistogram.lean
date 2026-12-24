module

public import Information.Clip
public import Information.Expectation
public import GeneralPilot.Excess

@[expose] public section

/-! # Finite-sample expected loss of a selected empirical histogram -/

namespace OracleCount.Information
open MeasureTheory GeneralPilot

/-- A fixed-partition bound on expected clipped scores transfers to any data-dependent
histogram, allowing an arbitrary measurable code Y for the reported partition.
The information charge is the KL divergence of the joint law against its marginals. -/
theorem expected_histogram {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    {f : ℝ → ℝ} (hf : H1Density f)
    {ρ : Measure ((Fin n → ℝ) × Y)} [IsProbabilityMeasure ρ]
    {a M m : ℝ} (hM : 0 < M) (hm : 0 < m) (hcube : m^3 = n)
    (hx : ρ.fst = sampleLaw f n) (hkl : mutualInfo ρ ≠ ⊤)
    {bins : Y → Bins} (hb : ∀ y, PartitionOn (fun _ => True) (bins y))
    (hs : Measurable (fun z : (Fin n → ℝ) × Y => score f m M z.1 (bins z.2)))
    (hint : Integrable (fun z : (Fin n → ℝ) × Y => m^2 * lossOf f z.1 (bins z.2)) ρ)
    (ha : ∀ y, a ≤ ∫ x, score f m M x (bins y) ∂sampleLaw f n) :
    a - 4 * Real.sqrt M * Real.sqrt ((mutualInfo ρ).toReal / (2*m)) ≤
      ∫ z, m^2 * lossOf f z.1 (bins z.2) ∂ρ := by
  have hcn : ContinuousOn f (Set.Icc 0 1) := by
    have := hf.ac.continuousOn
    rwa [Set.uIcc_of_le zero_le_one] at this
  have := hf.prob
  let S := fun z : (Fin n → ℝ) × Y => score f m M z.1 (bins z.2)
  have hbound (z) : |S z| ≤ M := by
    unfold S
    rw [abs_of_nonneg (score_nonneg (hb _) hM.le)]
    exact score_le_cap (hb _)
  have hi : Integrable S ρ :=
    Integrable.of_mem_Icc (-M) M hs.aemeasurable
      (Filter.Eventually.of_forall fun z => abs_le.mp (hbound z))
  have low := iid_selection_expectation (μ := densLaw f) hx hkl hs hbound
    (c := 4 * Real.sqrt M) (by positivity) hm hcube
    (fun y i _ _ h => score_change hcn (hb y) hm.le hM.le i h) ha
  exact low.trans (integral_mono hi hint fun z => score_le_loss _ _ _ _ _)

/-- Rearrangement of the expected loss inequality into the necessary information
budget for any given strict improvement. -/
theorem information_cost {a L M m I ε : ℝ} (hM : 0 < M) (hm : 0 < m) (hI : 0 ≤ I)
    (hε : 0 < ε) (hl : a - 4 * Real.sqrt M * Real.sqrt (I / (2*m)) ≤ L)
    (hgap : L ≤ a - ε) : ε^2 / (8*M) * m ≤ I := by
  have hle : ε ≤ 4 * Real.sqrt M * Real.sqrt (I / (2*m)) := by linarith
  have hs := pow_le_pow_left₀ hε.le hle 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt (by positivity)] at hs
  field_simp at hs ⊢
  nlinarith

end OracleCount.Information
