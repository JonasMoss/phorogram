module

public import StepCounts.Law
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Mean and variance of the largest oracle count under the uniform density. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ}

/-- The largest oracle count. -/
def maxCount (f : ℝ → ℝ) (X : Fin n → ℝ) : ℕ := sSup (oracleCounts f X)

/-- Probability that r birthdays among n days are distinct. -/
def birthdayTail (n r : ℕ) : ℝ := ∏ i ∈ Finset.range r, (1 - (i : ℝ) / n)

/-- Ramanujan's Q function. -/
def ramanujanQ (n : ℕ) : ℝ := ∑ r ∈ Finset.range n, birthdayTail n (r + 1)

theorem birthdayTail_succ (n r : ℕ) :
    birthdayTail n (r + 1) = birthdayTail n r * (1 - (r : ℝ) / n) := Finset.prod_range_succ _ _

theorem birthdayTail_eq (hn : 0 < n) {r : ℕ} (hr : r ≤ n) :
    birthdayTail n r = n.descFactorial r / (n : ℝ) ^ r := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  induction r with
  | zero => simp [birthdayTail]
  | succ r ih =>
    rw [birthdayTail_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega), pow_succ]
    field_simp

theorem birthdayTail_eq_zero (hn : 0 < n) {r : ℕ} (hr : n < r) : birthdayTail n r = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hr) ?_
  rw [div_self (by positivity), sub_self]

/-- The weighted tail sum telescopes. -/
theorem birthdayTail_weighted (hn : 0 < n) :
    ∑ r ∈ Finset.range n, ((r : ℝ) + 1) * birthdayTail n (r + 1) = n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h (r : ℕ) : ((r : ℝ) + 1) * birthdayTail n (r + 1) =
      n * birthdayTail n (r + 1) - n * birthdayTail n (r + 1 + 1) := by
    rw [birthdayTail_succ n (r + 1)]
    push_cast
    field_simp
    ring
  simp_rw [h]
  rw [Finset.sum_range_sub' (fun r => (n : ℝ) * birthdayTail n (r + 1)),
    birthdayTail_eq_zero hn (Nat.lt_succ_self n)]
  simp [birthdayTail]

theorem measurable_cell : Measurable (unitCell : (Fin n → ℝ) → Fin n → ℕ) :=
  Measurable.of_eval fun i =>
    Nat.measurable_floor.comp (by fun_prop : Measurable fun X : Fin n → ℝ => (n : ℝ) * X i)

theorem measurable_meetings :
    Measurable fun X : Fin n → ℝ => (meetTimes (unitCell X) n).card :=
  (measurable_of_countable fun c : Fin n → ℕ => (meetTimes c n).card).comp measurable_cell

theorem maxCount_ae (hn : 0 < n) : ∀ᵐ X ∂iidLaw uniformLaw n,
    maxCount flat X = (meetTimes (unitCell X) n).card := by
  filter_upwards [uniform_ae n] with X hX
  exact (uniform_greatest hn hX.1 hX.2).csSup_eq

/-- P(m⁺ ≥ r) for the actual random variable. -/
theorem meetings_tail (hn : 0 < n) {r : ℕ} (hrn : r < n) :
    (iidLaw uniformLaw n).real {X | r < (meetTimes (unitCell X) n).card} = birthdayTail n (r + 1) := by
  rw [birthdayTail_eq hn hrn, ← uniform_oracle_tail (by omega : 1 ≤ r + 1) hrn]
  refine measureReal_congr ?_
  filter_upwards [uniform_ae n] with X hX
  have h := uniform_greatest hn hX.1 hX.2
  exact ⟨fun h' => ⟨_, h.1, h'⟩, fun ⟨m, hm, hr⟩ => hr.trans (h.2 hm)⟩

/-- Summation by parts for a count bounded by n. -/
theorem meetings_integral (hn : 0 < n) (w : ℕ → ℝ) :
    ∫ X, ∑ r ∈ Finset.range (meetTimes (unitCell X) n).card, w r ∂iidLaw uniformLaw n =
      ∑ r ∈ Finset.range n, w r * birthdayTail n (r + 1) := by
  let S : ℕ → Set (Fin n → ℝ) := fun r => {X | r < (meetTimes (unitCell X) n).card}
  have hS (r : ℕ) : MeasurableSet (S r) := measurableSet_lt measurable_const measurable_meetings
  have he (X : Fin n → ℝ) : ∑ r ∈ Finset.range (meetTimes (unitCell X) n).card, w r =
      ∑ r ∈ Finset.range n, (S r).indicator (fun _ => w r) X := by
    have hsub : Finset.range (meetTimes (unitCell X) n).card ⊆ Finset.range n :=
      Finset.range_subset_range.mpr (meetTimes_card_le n)
    rw [← Finset.sum_subset hsub (f := fun r => (S r).indicator (fun _ => w r) X)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [indicator_of_mem]
      exact Finset.mem_range.mp hr
    · intro r _ hr
      rw [indicator_of_notMem]
      exact fun h => hr (Finset.mem_range.mpr h)
  simp_rw [he]
  rw [integral_finsetSum _ fun r _ => (integrable_const (w r)).indicator (hS r)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [integral_indicator (hS r), setIntegral_const, smul_eq_mul, mul_comm,
    meetings_tail hn (Finset.mem_range.mp hr)]

/-- **Mean.** The expected largest oracle count is Ramanujan's Q(n). -/
theorem uniform_oracle_mean (hn : 0 < n) :
    ∫ X, (maxCount flat X : ℝ) ∂iidLaw uniformLaw n = ramanujanQ n := by
  have h := meetings_integral hn fun _ => 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] at h
  rw [ramanujanQ, ← h]
  refine integral_congr_ae ?_
  filter_upwards [maxCount_ae hn] with X hX
  rw [hX]

/-- **Second moment**, in the form E m(m+1) = 2n. -/
theorem uniform_oracle_second (hn : 0 < n) :
    ∫ X, (maxCount flat X : ℝ) * (maxCount flat X + 1) ∂iidLaw uniformLaw n = 2 * n := by
  have h := meetings_integral hn fun r => 2 * ((r : ℝ) + 1)
  simp_rw [mul_assoc] at h
  rw [← Finset.mul_sum, birthdayTail_weighted hn] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [maxCount_ae hn] with X hX
  rw [hX]
  generalize (meetTimes (unitCell X) n).card = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring

/-- **Variance.** -/
theorem uniform_oracle_variance (hn : 0 < n) :
    Var[fun X => (maxCount flat X : ℝ); iidLaw uniformLaw n] =
      2 * n - ramanujanQ n - ramanujanQ n ^ 2 := by
  let M : (Fin n → ℝ) → ℝ := fun X => ((meetTimes (unitCell X) n).card : ℝ)
  have hM : Measurable M := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp measurable_meetings
  have hae : (fun X => (maxCount flat X : ℝ)) =ᵐ[iidLaw uniformLaw n] M := by
    filter_upwards [maxCount_ae hn] with X hX
    simp only [M, hX]
  have hb (X : Fin n → ℝ) : ‖M X‖ ≤ n := by
    simp only [M, Real.norm_natCast]
    exact_mod_cast meetTimes_card_le (c := unitCell X) n
  have h2 : MemLp M 2 (iidLaw uniformLaw n) :=
    MemLp.of_bound hM.aestronglyMeasurable n (Filter.Eventually.of_forall hb)
  have h1 : Integrable M (iidLaw uniformLaw n) := h2.integrable (by norm_num)
  have hs : Integrable (fun X => M X ^ 2) (iidLaw uniformLaw n) := h2.integrable_sq
  have e1 : ∫ X, M X ∂iidLaw uniformLaw n = ramanujanQ n := by
    rw [← uniform_oracle_mean hn]; exact (integral_congr_ae hae).symm
  have e2 : ∫ X, M X ^ 2 ∂iidLaw uniformLaw n = 2 * n - ramanujanQ n := by
    have h : ∫ X, (M X ^ 2 + M X) ∂iidLaw uniformLaw n = 2 * n := by
      rw [← uniform_oracle_second hn]
      refine integral_congr_ae ?_
      filter_upwards [hae] with X hX
      rw [hX]; ring
    rw [integral_add hs h1, e1] at h
    linarith
  rw [variance_congr hae, variance_eq_sub h2, e1]
  have : ∫ X, (M ^ 2) X ∂iidLaw uniformLaw n = 2 * n - ramanujanQ n := e2
  rw [this]

end OracleCount
