module

public import LinearZero.RampMeterRound

/-!
# Total expected cost of the metered implementation

One local unit has a normalized bit allowance of z^10, where z includes
both the sample size and the round precision. The implementation note
gives the refinement to schoolbook bit operations up to a constant.
Theorems here concern this explicit source-level model.
-/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace LinearZero.GridPath.Meter
open Adaptive GapIntegral FreeCuts

variable {n j : ℕ}

/-- All operands, including the common denominator of shifted samples,
use the same round parameter. -/
def span (n j : ℕ) := n + bits n j + 2*bits n j + 2

/-- Normalized cost for at most z^4 local operations on z^2-bit words,
with cubic bit price. Constant factors are omitted. -/
def unitCost (n j : ℕ) := (span n j)^10

def metered (hn : 0 < n) (j : ℕ) (w : Fin n → ℕ) : Run (Option (List ℕ)) :=
  let a := attempt hn j w
  ⟨a.out,a.units * unitCost n j⟩

noncomputable section

def fee (hn : 0 < n) (X : Fin n → ℝ) (j : ℕ) :=
  (metered hn j (digits X (bits n j))).units

def total (hn : 0 < n) (X : Fin n → ℝ) :=
  spent (solver (generate hn)) (fun j => ↑(fee hn X j)) X

theorem stops (hn : 0 < n) {X : Fin n → ℝ} {c : List ℕ}
    (hr : X ∈ reached (solver (generate hn)) j)
    (h : (metered hn j (digits X (bits n j))).out = some c) :
    total hn X = (fee hn X 0 : ℝ≥0∞) + ∑ i ∈ Finset.range j, (fee hn X (i+1) : ℝ≥0∞) := by
  have he : result (solver (generate hn)) X j = some c := by
    simp only [metered,attempt_eq,GridPath.round,LossBits.checkInt_eq hn] at h
    exact h
  exact spent_eq hr he _

private theorem measurable_stopped (S : Solver n) (f : (Fin n → ℝ) → ℕ → ℕ)
    (hm : ∀ j, Measurable (fun X => (f X j : ℝ≥0∞))) :
    Measurable (fun X => spent S (fun j => ↑(f X j)) X) := by
  have h : Measurable (fun X => (f X 0:ℝ≥0∞) + ∑' j : ℕ,
      (reached S (j+1)).indicator (fun Z => (f Z (j+1):ℝ≥0∞)) X) :=
    (hm 0).add (Measurable.tsum fun j : ℕ =>
      (hm (j+1)).indicator (measurable_reached S (j+1)))
  convert h using 1
  funext X
  unfold spent charges
  congr 1

theorem measurable_total (hn : 0 < n) : Measurable (total hn) := by
  refine measurable_stopped (solver (generate hn)) (fee hn) fun j => ?_
  have hd : Measurable (fun X : Fin n → ℝ => digits X (bits n j)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).mul_const _).nat_floor
  exact (measurable_of_countable (fun w => ((metered hn j w).units:ℝ≥0∞))).comp hd

def allowance (n j : ℕ) := roundLimit n * 3^10 * (base n + j)^10

theorem fee_le (hn : 0 < n) (X : Fin n → ℝ) (j : ℕ) : fee hn X j ≤ allowance n j := by
  have hs : span n j ≤ 3*(base n+j) := by
    unfold span base bits
    omega
  unfold allowance
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (attempt_bound hn j X) (Nat.pow_le_pow_left hs 10)

theorem total_le (hn : 0 < n) (X : Fin n → ℝ) :
    total hn X ≤ spent (solver (generate hn)) (fun j => ↑(allowance n j)) X := by
  unfold total spent charges
  refine add_le_add (Nat.cast_le.mpr (fee_le hn X 0)) (tsum_le_tsum fun j => ?_)
  by_cases h : X ∈ reached (solver (generate hn)) (j+1)
  · simp only [Set.indicator_of_mem h]
    exact Nat.cast_le.mpr (fee_le hn X _)
  simp [h]

/-- The complete metered schedule includes failed rounds, initial input
handling and returning the result. No loss or coverage assumptions. -/
theorem expected_total (hn : 0 < n) {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, total hn X ∂sampleLaw p n) ≤
      ↑(allowance n 0) + ENNReal.ofReal
        (((roundLimit n * 3^10:ℕ):ℝ) * ((base n:ℝ)+1+J)^10 * (J+moment 10)) ∧
    ∀ᵐ X ∂sampleLaw p n, ∃ j c, X ∈ reached (solver (generate hn)) j ∧
      (metered hn j (digits X (bits n j))).out = some c ∧
      (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
      mMin ramp X = c.length ∧ mMax ramp X = c.length := by
  constructor
  · apply (lintegral_mono (total_le hn)).trans
    apply expected_spent hn (solver_sound hn) hp hM hden hJ (by positivity)
      (by simp) 10
    intro j
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    unfold allowance
    push_cast
    rw [show (base n:ℝ) + ((j:ℝ)+1) = base n + 1 + (j:ℝ) by ring]
  simpa only [metered,attempt_eq] using (GridPath.expected hn hp hM hden hJ).2.2.2

end
end LinearZero.GridPath.Meter
