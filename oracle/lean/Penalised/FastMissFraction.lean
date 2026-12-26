module
public import Penalised.FastScale
import Mathlib.Tactic

/-! Outer probability control of the fraction of missed windows. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open MeasureTheory Set
open scoped Classical

/-- No independence or measurability of the events is required. -/
theorem miss_fraction {ι Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {K : Finset ι} {A : ι → Set Ω} {ε r : ℝ}
    (hk : K.Nonempty) (he : 0 < ε) (ha : ∀ i ∈ K, ν.real (A i) ≤ r) :
    ν.real {X | ε * K.card ≤ ((K.filter fun i => X ∈ A i).card:ℝ)} ≤ r/ε := by
  let B := fun i => toMeasurable ν (A i)
  let Z := fun i => (B i).indicator (fun _ => (1:ℝ))
  let S := fun X => ∑ i ∈ K, Z i X
  have hm (i) : MeasurableSet (B i) := measurableSet_toMeasurable _ _
  have hi (i) (_ : i ∈ K) : Integrable (Z i) ν := (integrable_const _).indicator (hm i)
  have hs : Integrable S ν := integrable_finsetSum _ hi
  have hn (i) (X) : 0 ≤ Z i X := indicator_nonneg (fun _ _ => zero_le_one) _
  have hpos : 0 ≤ᵐ[ν] S := Filter.Eventually.of_forall fun X =>
    Finset.sum_nonneg fun i _ => hn i X
  have hub : (∫ X, S X ∂ν) ≤ (K.card:ℝ)*r := by
    unfold S
    rw [integral_finsetSum _ hi,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i h
    unfold Z
    rw [integral_indicator_const _ (hm i),smul_eq_mul,mul_one]
    simpa [B,Measure.real] using ha i h
  have hle (X) : ((K.filter fun i => X ∈ A i).card:ℝ) ≤ S X := by
    calc
      _ = ∑ i ∈ K.filter (fun i => X ∈ A i), Z i X := by
        have hh : ∀ i ∈ K.filter (fun i => X ∈ A i), Z i X = 1 := by
          intro i h
          exact indicator_of_mem (show X ∈ B i from
            subset_toMeasurable _ _ (Finset.mem_filter.mp h).2) _
        rw [Finset.sum_congr rfl hh]
        simp
      _ ≤ S X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => hn i X)
  refine (measureReal_mono (μ := ν) (s₂ := {X | ε * K.card ≤ S X})
    (fun X h => le_trans h (hle X))).trans ?_
  have hk' : 0 < (K.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hk
  have hh := (mul_meas_ge_le_integral_of_nonneg hpos hs (ε*K.card)).trans hub
  apply (le_div_iff₀ he).mpr
  apply le_of_mul_le_mul_left _ hk'
  linarith only [hh]

end OracleCount.Penalised.Extreme.Fast
