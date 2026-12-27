module

public import LinearZero.RampCodeRetry

/-! # Cost of the generated sequence

The stopped sum is the actual per-call bit-list charge. A polynomial
expectation would follow from two deterministic bounds on finite inputs.
The latter are explicit hypotheses, not consequences of trace correctness.
-/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace LinearZero.GridPath.Meter.Serial.Code
open Adaptive GapIntegral FreeCuts

variable {n j C K : ℕ}

def fitsBudget (hn : 0 < n) (C K j : ℕ) (w : Fin n → ℕ) : Bool :=
  let t := tape (program hn j w)
  decide (t.count ≤ roundLimit n*C*(span n j)^4 ∧ t.width ≤ K*(span n j)^2)

theorem checked_work (hn : 0 < n) (w : Fin n → ℕ)
    (h : fitsBudget hn C K j w = true) :
    (tape (program hn j w)).work ≤ factorBits C K * allowance n j := by
  simp only [fitsBudget,decide_eq_true_eq] at h
  have hs : span n j ≤ 3*(base n+j) := by unfold span base bits; omega
  apply ((tape (program hn j w)).work_le h.2).trans
  apply (Nat.mul_le_mul_right _ h.1).trans
  calc
    _ = factorBits C K * (roundLimit n * (span n j)^10) := by unfold factorBits; ring
    _ ≤ factorBits C K * (roundLimit n * (3*(base n+j))^10) := by gcongr
    _ = _ := by rw [mul_pow,← mul_assoc (roundLimit n)]; rfl

noncomputable section

def arithmetic (hn : 0 < n) (X : Fin n → ℝ) :=
  spent (solver (generate hn))
    (fun j => ↑(tape (program hn j (prefixes X j))).work) X

theorem prior_work (hn : 0 < n) (w : ℕ → Fin n → ℕ)
    (h : ∀ k < j, GridPath.round hn k (w k) = none) :
    (tape (retry hn w (j+1))).work =
      (tape (program hn 0 (w 0))).work +
        ∑ i ∈ Finset.range j, (tape (program hn (i+1) (w (i+1)))).work := by
  induction j with
  | zero =>
    have empty (x : Option (List ℕ)) : tape (pure x) = .empty := rfl
    simp -implicitDefEqProofs only [retry,tape_bind,out_pure,empty,Tape.work,Finset.range_zero,Finset.sum_empty,zero_add,add_zero]
  | succ j ih =>
    have hp := (retry_prior hn w h).1
    rw [retry,tape_bind,hp,Tape.work,ih (fun k hk => h k (by omega)),
      Finset.sum_range_succ,add_assoc]

theorem arithmetic_stop (hn : 0 < n) {X : Fin n → ℝ} {c : List ℕ}
    (hr : X ∈ reached (solver (generate hn)) j)
    (hs : GridPath.round hn j (prefixes X j) = some c) :
    arithmetic hn X = ((tape (retry hn (prefixes X) (j+1))).work : ℝ≥0∞) := by
  have he : result (solver (generate hn)) X j = some c := by
    rw [GridPath.round,LossBits.checkInt_eq hn] at hs
    exact hs
  have hh (k : ℕ) (hk : k < j) : GridPath.round hn k (prefixes X k) = none := by
    rw [GridPath.round,LossBits.checkInt_eq hn]
    exact hr k hk
  rw [arithmetic,spent_eq hr he,prior_work hn _ hh,Nat.cast_add,Nat.cast_sum]

/-- Only finite binary inputs are subject to the two size hypotheses.
The actual generated instructions and division domains need no assumptions. -/
theorem expected_arithmetic (hn : 0 < n)
    (budget : ∀ j (w : Fin n → ℕ), (∀ i, w i < 2^bits n j) → fitsBudget hn C K j w = true)
    {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, arithmetic hn X ∂sampleLaw p n) ≤
      ↑(factorBits C K) * (↑(allowance n 0) + ENNReal.ofReal
        (((roundLimit n * 3^10:ℕ):ℝ) * ((base n:ℝ)+1+J)^10 * (J+moment 10))) := by
  let S := solver (generate hn)
  let cost := fun j => (allowance n j : ℝ≥0∞)
  have h : ∀ᵐ X ∂sampleLaw p n, arithmetic hn X ≤ ↑(factorBits C K) * spent S cost X := by
    filter_upwards [hp.sample_ae n] with X hx
    have hstep (j : ℕ) :
        ((tape (program hn j (prefixes X j))).work : ℝ≥0∞) ≤ ↑(factorBits C K) * cost j := by
      unfold cost
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (checked_work hn _ (budget _ _ (digits_lt hx.1 _)))
    unfold arithmetic spent charges S
    rw [mul_add,← ENNReal.tsum_mul_left]
    refine add_le_add (hstep 0) (tsum_le_tsum fun i => ?_)
    by_cases hi : X ∈ reached (solver (generate hn)) (i+1)
    · simp only [Set.indicator_of_mem hi]; exact hstep _
    simp [hi]
  apply (lintegral_mono_ae h).trans
  rw [lintegral_const_mul _ (measurable_spent S cost)]
  apply mul_le_mul_right
  apply expected_spent hn (solver_sound hn) hp hM hden hJ (by positivity) (by simp) 10
  intro i
  unfold cost
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  unfold allowance
  push_cast
  rw [show (base n:ℝ) + ((i:ℝ)+1) = base n + 1 + (i:ℝ) by ring]

end
end LinearZero.GridPath.Meter.Serial.Code
