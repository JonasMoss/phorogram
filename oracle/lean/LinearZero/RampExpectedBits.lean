module

public import LinearZero.RampRunJobs
public import LinearZero.RampTestBits

/-!
# Expected bit costs of the adaptive ramp routines

The charges here include the input digits, the shared scan, an anchored
attempt per edge and the integer comparisons at every reached round.
The price of an arbitrary rational loss implementation can instead be
substituted using `expected_price`. No theorem identifies the partial
charge below with the runtime of the full loss solver.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
@[expose] public section
namespace LinearZero.Adaptive
open FreeCuts GapIntegral LossBits

variable {n J : ℕ} {S : Solver n} {p : ℝ → ℝ} {M : ℝ}

def testWord (n j : ℕ) :=
  3 * outputBits n (bits n j) (2*bits n j) + 2*bits n j + 9

/-- Each coordinate uses a fixed number of additions and multiplications.
Charge the square of the magnitude width even on early rejection. -/
def testCost (n j : ℕ) : ℝ≥0∞ := ↑(n * (testWord n j)^2)

theorem testWord_le (n j : ℕ) : testWord n j ≤ 100*(n + bits n j + 1)^2 := by
  let b := bits n j
  let A := n+b+1
  have a : 1 ≤ A := by unfold A; omega
  have b1 : b+1 ≤ A := by unfold A; omega
  have a2 : A ≤ A^2 := le_self_pow₀ a (by decide)
  have h : 3 + n.size * 2 + (12 + Nat.log 2 n + b + 2*b) * 2 ≤ 27*A := by
    have := Nat.log_le_self 2 n
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold A
    omega
  have hs : outputBits n b (2*b) ≤ 28*A^2 := by
    have m := Nat.mul_le_mul h (show n ≤ A by unfold A; omega)
    unfold outputBits
    nlinarith
  change 3*outputBits n b (2*b) + 2*b + 9 ≤ 100*A^2
  omega

private theorem test_le (n j : ℕ) :
    testCost n (j+1) ≤ ENNReal.ofReal (10000*(n:ℝ)*((base n:ℝ)+j)^4) := by
  have he : (n + bits n (j+1) + 1) = base n + j := by unfold bits base; simp [bits]; omega
  have h := testWord_le n (j+1)
  rw [he] at h
  have h' : n*(testWord n (j+1))^2 ≤ 10000*n*(base n+j)^4 := by
    apply (Nat.mul_le_mul_left n (Nat.pow_le_pow_left h 2)).trans_eq
    ring
  apply (Nat.cast_le (α := ℝ≥0∞) |>.mpr h').trans_eq
  rw [← ENNReal.ofReal_natCast]
  push_cast
  rfl

theorem expected_test_cost (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, spent S (testCost n) X ∂sampleLaw p n) ≤
      testCost n 0 + ENNReal.ofReal (10000*n*((base n:ℝ)+J)^4*(J+moment 4)) :=
  expected_spent hn hS hp hM hden hJ (by positivity)
    (show (1:ℝ) ≤ base n by exact_mod_cast (show 1 ≤ base n by unfold base; omega))
    4 (testCost n) (test_le n)

/-- Explicit sum of the three charges. `price` is applied to actual
rational query inputs. -/
def accounted (S : Solver n) (price : ℕ → (Fin n → ℚ) → ℕ) (X : Fin n → ℝ) :=
  spent S (readCost n) X + (spent S (testCost n) X + totalPrice S price X)

def bound (n J C d : ℕ) : ℝ≥0∞ :=
  ↑(n * (bits n 0 + J + 2)) + (testCost n 0 +
    ENNReal.ofReal (10000*n*((base n:ℝ)+J)^4*(J+moment 4)) +
    ENNReal.ofReal ((factor n C d:ℝ) * (base n + 1 + (J:ℝ))^d * (1+J+moment d)))

/-- Reduction from one rational call to the whole stopped sequence.
The per-call price need only be controlled on admissible queries. -/
theorem expected_accounted (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J)
    {price : ℕ → (Fin n → ℚ) → ℕ} {C d : ℕ} (hc : PriceBound price C d) :
    (∫⁻ X, accounted S price X ∂sampleLaw p n) ≤ bound n J C d := by
  unfold accounted
  rw [lintegral_add_left (measurable_spent S _), lintegral_add_left (measurable_spent S _)]
  exact add_le_add (expected_input_bits hn hS hp hM hden hJ)
    (add_le_add (expected_test_cost hn hS hp hM hden hJ)
      (expected_price hn hS hp hM hden hJ hc))

/-- The concrete shared scan and anchored attempts require no assumed
per-call price bound. Quantify the comparison width and the answer of the
first successful integer test in the same statement. -/
theorem expected_bits (hn : 0 < n) (hS : Sound S) (hs : Sized S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, accounted S (work (runJobs hn)) X ∂sampleLaw p n) ≤
      bound n J (70000 * 300^3) 13 ∧
    (∀ (j : ℕ) (w : Fin n → ℕ) (i : Fin n),
      let b := bits n j
      let Y := centre b w
      TestFits (testWord n j) (gapDen n j) (2^b)
        (.ofRat (S b Y).1) (.ofRat (S b (shift Y i (stepQ n j))).1)
        (.ofRat (S b (shift Y i (-stepQ n j))).1)) ∧
    ∀ᵐ X ∂sampleLaw p n, ∃ j c, X ∈ reached S j ∧
      checkInt S j (digits X (bits n j)) = some c ∧
      (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
      mMin ramp X = c.length ∧ mMax ramp X = c.length := by
  refine ⟨expected_accounted hn hS hp hM hden hJ (work_bound hn (runJobs hn)),
    testAt_bits hn hs,?_⟩
  filter_upwards [ae_first_exact hn hS hp hM hden] with X h
  obtain ⟨j,c,hj,hr,hc⟩ := h
  exact ⟨j,c,hj,(checkInt_eq hn S j _).trans hr,hc⟩

end LinearZero.Adaptive
