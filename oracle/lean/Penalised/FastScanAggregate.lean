module
public import Penalised.FastScanCount
import Mathlib.Tactic

/-! Sum local upper and lower bounds over the label slices. A coupling
error proportional to the slice mass contributes its probability budget
once. A rejected slice contributes only its mass on the rejected event. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanAggregate
open MeasureTheory Set ScanSlice ScanCount

variable {Ω Ξ Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Z]
  {ν : Measure Ω} {π : Measure Ξ} {ρ : Measure Z}
  {a b ε δ : ℝ}

/-- Lifting an error event in the random input under an arbitrary finite
exterior law. No normalization by the exterior mass is needed. -/
theorem prod_error [IsFiniteMeasure ν] [IsProbabilityMeasure π] {E : Set Ξ}
    (hE : π.real E ≤ ε) :
    (ν.prod π).real (Prod.snd ⁻¹' E) ≤ ε * (ν.prod π).real univ := by
  have h : (ν.prod π).real univ = ν.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod]
    simp [measureReal_def]
  rw [← univ_prod, measureReal_prod_prod, h, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hE measureReal_nonneg

theorem slice_mass {Y : Ω → Z} {s : Set Z} (hY : MeasurePreserving Y ν (ρ.restrict s)) :
    ν.real univ = ρ.real s := by
  simpa only [preimage_univ, measureReal_restrict_apply_univ] using
    hY.measureReal_preimage MeasurableSet.univ.nullMeasurableSet

theorem prod_slice_error [IsFiniteMeasure ν] [IsProbabilityMeasure π] {E : Set Ξ}
    {Y : Ω × Ξ → Z} {s : Set Z} (hY : MeasurePreserving Y (ν.prod π) (ρ.restrict s))
    (hE : π.real E ≤ ε) :
    (ν.prod π).real (Prod.snd ⁻¹' E) ≤ ε * ρ.real s :=
  (prod_error hE).trans_eq (congrArg (ε * ·) (slice_mass hY))

section Transfer
variable {s M N : Set Z} {F G : Set Ω} {Y : Ω → Z}

/-- Move a coupling bound back to the sample event on one slice, keeping
separate budgets for the direct error F and the selection error G. -/
theorem transfer_upper (hY : MeasurePreserving Y ν (ρ.restrict s))
    (hM : NullMeasurableSet M (ρ.restrict s)) (hN : NullMeasurableSet N (ρ.restrict s))
    (hb : 0 ≤ b) (hF : ν.real F ≤ ε * ν.real univ) (hG : ν.real G ≤ δ * ν.real univ)
    (h : ν.real (Y ⁻¹' M) ≤ b * (ν.real (Y ⁻¹' N) + ν.real G) + ν.real F) :
    (ρ.restrict s).real M ≤ b * ((ρ.restrict s).real N + δ * ρ.real s) + ε * ρ.real s := by
  rw [← hY.measureReal_preimage hM, ← hY.measureReal_preimage hN, ← slice_mass hY]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hG) hb) hF)

theorem transfer_lower (hY : MeasurePreserving Y ν (ρ.restrict s))
    (hM : NullMeasurableSet M (ρ.restrict s)) (hN : NullMeasurableSet N (ρ.restrict s))
    (ha : 0 ≤ a) (hF : ν.real F ≤ ε * ν.real univ) (hG : ν.real G ≤ δ * ν.real univ)
    (h : a * (ν.real (Y ⁻¹' N) - ν.real G) - ν.real F ≤ ν.real (Y ⁻¹' M)) :
    a * ((ρ.restrict s).real N - δ * ρ.real s) - ε * ρ.real s ≤ (ρ.restrict s).real M := by
  rw [← hY.measureReal_preimage hM, ← hY.measureReal_preimage hN, ← slice_mass hY]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hG) ha) hF).trans h

end Transfer

variable {n : ℕ} {P : Measure (Fin n → ℝ)} {S : Set ℝ}
  {M N bad : Set (Fin n → ℝ)} {good : Finset (Fin n) → Prop}

theorem sum_real [IsFiniteMeasure P] (hS : MeasurableSet S) (E : Set (Fin n → ℝ)) :
    (∑ A, (P.restrict (slice S A)).real E) = P.real E := by
  have h := congrArg (fun μ : Measure (Fin n → ℝ) => μ.real E) (sum_restrict P hS)
  simpa only [measureReal_def, sum_apply, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    using h

theorem sum_mass [IsProbabilityMeasure P] (hS : MeasurableSet S) :
    (∑ A, P.real (slice S A)) = 1 := by
  have h := sum_real (P := P) hS univ
  simp only [measureReal_restrict_apply_univ] at h
  exact h.trans (by simp [measureReal_def])

private theorem charge [IsProbabilityMeasure P] (hS : MeasurableSet S)
    {A : Finset (Fin n)} (h : slice S A ⊆ bad) (E : Set (Fin n → ℝ)) :
    (P.restrict (slice S A)).real E ≤ (P.restrict (slice S A)).real bad := by
  rw [measureReal_restrict_apply' (slice_meas hS A),
    measureReal_restrict_apply' (slice_meas hS A)]
  exact measureReal_mono fun _ hx => ⟨h hx.2,hx.2⟩


/-- The exceptional slices are covered by one event, for instance an
atypical count. The two local error budgets can be chosen equal. -/
theorem upper [IsProbabilityMeasure P] (hS : MeasurableSet S)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hbad : ∀ A, ¬ good A → slice S A ⊆ bad)
    (h : ∀ A, good A → (P.restrict (slice S A)).real M ≤
      b * ((P.restrict (slice S A)).real N + δ * P.real (slice S A)) + ε * P.real (slice S A)) :
    P.real M ≤ b * (P.real N + δ) + ε + P.real bad := by
  have hs (A : Finset (Fin n)) :
      (P.restrict (slice S A)).real M ≤
        b * ((P.restrict (slice S A)).real N + δ * P.real (slice S A)) +
          ε * P.real (slice S A) + (P.restrict (slice S A)).real bad := by
    by_cases hg : good A
    · exact (h A hg).trans (le_add_of_nonneg_right measureReal_nonneg)
    · exact (charge hS (hbad A hg) M).trans (le_add_of_nonneg_left (by positivity))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun A _ => hs A)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_real hS, sum_mass hS, mul_one] using ht

/-- In the lower bound only the reference probability loses the rejected
slices, so their mass also receives the coefficient a. -/
theorem lower [IsProbabilityMeasure P] (hS : MeasurableSet S)
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hbad : ∀ A, ¬ good A → slice S A ⊆ bad)
    (h : ∀ A, good A → a * ((P.restrict (slice S A)).real N - δ * P.real (slice S A)) -
      ε * P.real (slice S A) ≤ (P.restrict (slice S A)).real M) :
    a * (P.real N - δ - P.real bad) - ε ≤ P.real M := by
  have hs (A : Finset (Fin n)) :
      a * ((P.restrict (slice S A)).real N - δ * P.real (slice S A) -
        (P.restrict (slice S A)).real bad) - ε * P.real (slice S A) ≤
        (P.restrict (slice S A)).real M := by
    by_cases hg : good A
    · exact (sub_le_sub (mul_le_mul_of_nonneg_left
        (sub_le_self _ measureReal_nonneg) ha) le_rfl).trans (h A hg)
    · have hh := (sub_le_self _ (mul_nonneg hδ (measureReal_nonneg (μ := P)
        (s := slice S A)))).trans (charge (P := P) hS (hbad A hg) N)
      exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos ha
        (sub_nonpos.mpr hh)).trans (mul_nonneg hε measureReal_nonneg))).trans measureReal_nonneg
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun A _ => hs A)
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_real hS, sum_mass hS, mul_one] using ht

/-- Counts in a half-open window can be tested on the label set itself. -/
theorem slice_count {x : Fin n → ℝ} {A : Finset (Fin n)} {y z : ℝ}
    (hyz : y ≤ z) (hx : x ∈ slice (Ico y z) A) :
    (n : ℝ) * (leftCDF x z - leftCDF x y) = (A.card : ℝ) := by
  have he : Finset.univ.filter (fun i => x i ∈ Ico y z) = A := by
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using mem_slice.mp hx i
  rw [← sampleMass_eq x hyz, sampleMass_card, he]
  by_cases h : n = 0
  · have hA : A.card = 0 := by
      have hc := A.card_le_univ
      simpa [h] using hc
    simp [h,hA]
  · exact mul_div_cancel₀ _ (by exact_mod_cast h)

/-- A single deviation event for the empirical increment covers every
slice rejected by any predicate on the number of points. -/
theorem count_bad {y z : ℝ} (hyz : y ≤ z) (ok : ℝ → Prop) (A : Finset (Fin n))
    (h : ¬ ok (A.card : ℝ)) :
    slice (Ico y z) A ⊆ {x | ¬ ok ((n : ℝ) * (leftCDF x z - leftCDF x y))} := by
  intro x hx
  simpa only [mem_ofPred_eq,slice_count hyz hx] using h

end OracleCount.Penalised.Extreme.Fast.ScanAggregate
