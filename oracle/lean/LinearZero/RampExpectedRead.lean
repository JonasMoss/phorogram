module

public import LinearZero.RampOracleRound

/-!
# Expected input bits for the adaptive ramp algorithm

A round is reached precisely when all earlier rational tests failed.
Its indicator is measurable even for an arbitrary solver on rational
arguments, since only finitely many digits are used. We charge the
initial prefix once, then one bit per observation for each retry.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace LinearZero.Adaptive
open GapIntegral FreeCuts

variable {n : ℕ} {S : Solver n} {X : Fin n → ℝ} {p : ℝ → ℝ} {M : ℝ}

/-- The input on which round `j` runs, including the first success. -/
def reached (S : Solver n) (j : ℕ) : Set (Fin n → ℝ) :=
  {X | ∀ k < j, result S X k = none}

theorem measurable_reached (S : Solver n) (j : ℕ) : MeasurableSet (reached S j) := by
  unfold reached
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable (fun X : Fin n → ℝ => digits X (bits n k)) :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).mul_const _).nat_floor
  exact hm (Set.to_countable {w | check S k w = none}).measurableSet

theorem reached_probability (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (j : ℕ) :
    sampleLaw p n (reached S (j+1)) ≤ ENNReal.ofReal (2*n*M*(1/2:ℝ)^j) := by
  apply le_trans _ (rejection_probability hp hM hden hn (forceScale_pos hn) (forceScale_le_one hn) j)
  apply measure_mono_ae
  filter_upwards [hp.sample_ae n] with X hX h
  exact reject hn hS hX.1 j (h j (Nat.lt_succ_self _))

/-- Almost surely there is a first success. Its answer contains the true
composition of every optimum and determines both extreme counts. -/
theorem ae_first_exact (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) :
    ∀ᵐ X ∂sampleLaw p n, ∃ j c, X ∈ reached S j ∧ result S X j = some c ∧
      (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
      mMin ramp X = c.length ∧ mMax ramp X = c.length := by
  filter_upwards [hp.sample_ae n,ae_eventually_pass hp hM hden hn
    (forceScale_pos hn) (forceScale_le_one hn)] with X hX h
  have hex : ∃ j, result S X j ≠ none := by
    obtain ⟨j,hj⟩ := h.exists
    exact ⟨j,fun r => hj (reject hn hS hX.1 j r)⟩
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec hex)
  exact ⟨Nat.find hex,c,fun _ hk => not_ne_iff.mp (Nat.find_min hex hk),
    hc,exact_result hn hS hX.1 hc⟩

/-- Charge each reached round its own deterministic allowance, with the
first one charged unconditionally. -/
def spent (S : Solver n) (cost : ℕ → ℝ≥0∞) (X : Fin n → ℝ) : ℝ≥0∞ :=
  cost 0 + charges (fun j => reached S (j+1)) (fun j => cost (j+1)) X

theorem measurable_spent (S : Solver n) (cost : ℕ → ℝ≥0∞) :
    Measurable (spent S cost) :=
  measurable_const.add (Measurable.tsum fun j =>
    measurable_const.indicator (measurable_reached S (j+1)))

/-- If round `j` is the first success, the sum charges exactly rounds
zero through `j`, even on a sample where later tests would fail. -/
theorem spent_eq {j : ℕ} {c : List ℕ} (hr : X ∈ reached S j) (hc : result S X j = some c)
    (cost : ℕ → ℝ≥0∞) :
    spent S cost X = cost 0 + ∑ k ∈ Finset.range j, cost (k+1) := by
  unfold spent charges
  congr 1
  rw [tsum_eq_sum (s := Finset.range j)]
  · apply Finset.sum_congr rfl
    intro k hk
    exact indicator_of_mem (show X ∈ reached S (k+1) from
      fun i hi => hr i (by have := Finset.mem_range.mp hk; omega)) _
  intro k hk
  rw [indicator_of_notMem]
  intro h
  have := h j (by simp at hk; omega)
  rw [hc] at this
  contradiction

variable {J : ℕ} {D A : ℝ}

private theorem prob (hp : IsDensity p) (n : ℕ) : IsProbabilityMeasure (sampleLaw p n) := by
  have := hp.isProbabilityMeasure
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => obsLaw p))
  infer_instance

theorem expected_spent (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J)
    (hD : 0 ≤ D) (hA : 1 ≤ A) (d : ℕ) (cost : ℕ → ℝ≥0∞)
    (hcost : ∀ j : ℕ, cost (j+1) ≤ ENNReal.ofReal (D*(A+j)^d)) :
    (∫⁻ X, spent S cost X ∂sampleLaw p n) ≤
      cost 0 + ENNReal.ofReal (D*(A+J)^d*(J+moment d)) := by
  have := prob hp n
  unfold spent
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add le_rfl (expected_charges (fun j => measurable_reached S (j+1))
    (reached_probability hn hS hp hM hden) hJ hD hA d hcost)

theorem moment_zero : moment 0 = 2 := by
  simp only [moment,pow_zero,one_mul]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Initial digit requests plus one fresh bit per coordinate on each retry. -/
def readCost (n : ℕ) : ℕ → ℝ≥0∞
  | 0 => ↑(n * bits n 0)
  | _+1 => n

theorem readCost_eq {j : ℕ} {c : List ℕ} (hr : X ∈ reached S j) (hc : result S X j = some c) :
    spent S (readCost n) X = ↑(n * bits n j) := by
  rw [spent_eq hr hc]
  simp [readCost, bits, Finset.sum_const, nsmul_eq_mul, mul_add, mul_comm]

/-- Expected number of input bits for all observations. The bound has
no assumption about running time, measurability or precision costs of S. -/
theorem expected_input_bits (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, spent S (readCost n) X ∂sampleLaw p n) ≤ ↑(n * (bits n 0 + J + 2)) := by
  have h := expected_spent hn hS hp hM hden hJ (D := n) (by positivity)
    (A := 1) le_rfl 0 (readCost n) (fun _ => by simp [readCost])
  refine h.trans_eq ?_
  rw [moment_zero,pow_zero,mul_one,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [readCost, mul_add, add_assoc]

/-- A uniform ceiling on loss queries, counting even those avoided by
the spacing check and by short-circuiting the comparisons. -/
theorem expected_queries (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, spent S (fun _ => ↑(2*n+1)) X ∂sampleLaw p n) ≤ ↑((2*n+1) * (J+3)) := by
  have h := expected_spent hn hS hp hM hden hJ (D := ((2*n+1:ℕ):ℝ)) (by positivity)
    (A := 1) le_rfl 0 (fun _ => ↑(2*n+1)) (fun _ => by rw [pow_zero, mul_one, ENNReal.ofReal_natCast])
  refine h.trans_eq ?_
  rw [moment_zero,pow_zero,mul_one,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast]
  push_cast
  norm_num
  ring

/-- A canonical logarithmic choice for the transition to the geometric tail. -/
theorem cutoff (n : ℕ) (M : ℝ) : 2*n*M ≤ (2:ℝ)^Nat.clog 2 ⌈2*n*M⌉₊ := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈2*n*M⌉₊

end LinearZero.Adaptive
