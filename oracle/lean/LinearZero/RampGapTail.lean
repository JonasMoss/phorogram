module

public import LinearZero.RampGapLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric tail of the adaptive finite-difference tests

At precision round `j`, the exceptional true samples have probability at most
`2 n M / 2^j`. No independence of successive rounds is needed. An algorithm that
can only continue on these sets has finite expected extra cost, polynomial in
the initial problem size and any `J` with `2 n M ≤ 2^J`, if a round costs polynomial
time. Correctness of a proposed stopping rule is a separate question.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts

variable {n : ℕ} {a M A K : ℝ}

/-- Step size for the adaptive test with force threshold `a`. -/
def probe (n : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  a / (8 * (4096 * (n:ℝ)^5)) * (1/2 : ℝ)^j

/-- Either a short spacing, or an anomalously negative second difference.
These are conditions on the true sample. -/
def exceptional (n : ℕ) (a : ℝ) (j : ℕ) : Set (Fin n → ℝ) :=
  ⋃ i, bad value (probe n a j) a (2 * probe n a j) i

theorem measurable_exceptional (n : ℕ) (a : ℝ) (j : ℕ) :
    MeasurableSet (exceptional n a j) :=
  MeasurableSet.iUnion fun i => measurable_bad measurable_value _ _ _ i

theorem probe_pos (hn : 0 < n) (ha : 0 < a) (j : ℕ) : 0 < probe n a j := by
  unfold probe
  positivity

theorem probe_small (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1) (j : ℕ) :
    probe n a j ≤ 1 / (16 * (n:ℝ)^2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hn1
  unfold probe
  apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right hn3 (sq_nonneg (n:ℝ)), sq_nonneg (n:ℝ)]

theorem exceptional_probability {p : ℝ → ℝ} (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M) (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1) (j : ℕ) :
    sampleLaw p n (exceptional n a j) ≤ ENNReal.ofReal (2*n*M*(1/2 : ℝ)^j) := by
  have hs := probe_pos hn ha j
  refine (test_probability hp hM hden hs ha (le_mul_of_one_le_left hs.le one_le_two)
    (probe_small hn ha ha' j)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₄ : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ hn1
  have h₃ := mul_le_mul_of_nonneg_right hn1 (show 0 ≤ (n:ℝ)^3 by positivity)
  rw [show (2*n*M*(1/2 : ℝ)^j) = n*M*(2*(1/2 : ℝ)^j) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold probe
  rw [div_pow, one_pow]
  field_simp
  linarith only [h₃, h₄, ha']


theorem ae_eventually_good {p : ℝ → ℝ} (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M) (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᵐ X ∂sampleLaw p n, ∀ᶠ j in atTop, X ∉ exceptional n a j := by
  apply ae_eventually_notMem
  have h := tsum_le_tsum (exceptional_probability hp hM hden hn ha ha')
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    ((summable_geometric_of_abs_lt_one (r := (1/2:ℝ)) (by norm_num)).mul_left _)] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- A finite constant depending only on the degree of the cost polynomial. -/
def moment (d : ℕ) : ℝ := ∑' j : ℕ, ((j:ℝ)+1)^d * (1/2:ℝ)^j

theorem moment_summable (d : ℕ) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^d * (1/2:ℝ)^j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one d (r := (1/2:ℝ)) (by norm_num)
  refine (((summable_nat_add_iff 1).mpr h).mul_left 2).congr ?_
  intro j
  push_cast
  rw [pow_succ]
  ring

private theorem split_tsum (f : ℕ → ℝ≥0∞) (J : ℕ) :
    (∑' j, f j) = (∑ j ∈ Finset.range J, f j) + ∑' j, f (j+J) :=
  (Summable.sum_add_tsum_nat_add' (f := f) (k := J) CompleteLattice.summable).symm


section Expected

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Set Ω} {J : ℕ}

/-- The part of a polynomially bounded running time charged on round events.
A procedure pays for its first round separately and can charge the next round
to an exceptional sample at the previous step. -/
def charges (E : ℕ → Set Ω) (cost : ℕ → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, (E j).indicator (fun _ => cost j) ω

/-- Any polynomial in the size parameter and round number is bounded by
`D * (A + j)^d` for suitable constants and `A ≥ 1`. A geometric tail of prefactor
at most `2^J` then gives a polynomial in `A` and `J`. -/
theorem expected_charges (hE : ∀ j, MeasurableSet (E j))
    (htail : ∀ j, μ (E j) ≤ ENNReal.ofReal (K*(1/2 : ℝ)^j)) (hJ : K ≤ (2:ℝ)^J)
    {D : ℝ} (hD : 0 ≤ D) (hA : 1 ≤ A) (d : ℕ) {cost : ℕ → ℝ≥0∞}
    (hcost : ∀ j, cost j ≤ ENNReal.ofReal (D*(A+j)^d)) :
    (∫⁻ ω, charges E cost ω ∂μ) ≤ ENNReal.ofReal (D*(A+J)^d*(J + moment d)) := by
  have hA0 : 0 < A := by linarith
  let B := D*(A+J)^d
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : 0 ≤ moment d := tsum_nonneg (fun _ => by positivity)
  have hexp : (∫⁻ ω, charges E cost ω ∂μ) = ∑' j, cost j * μ (E j) := by
    unfold charges
    rw [lintegral_tsum (fun j => (measurable_const.indicator (hE j)).aemeasurable)]
    exact tsum_congr fun j => lintegral_indicator_const (hE j) _
  rw [hexp, split_tsum _ J, mul_add, ENNReal.ofReal_add (by positivity) (mul_nonneg hB hm)]
  apply add_le_add
  · have hu (j : ℕ) (hj : j ∈ Finset.range J) : cost j * μ (E j) ≤ ENNReal.ofReal B := by
      apply (mul_le_of_le_one_right (by simp) prob_le_one).trans
      apply (hcost j).trans
      have hj' := (Finset.mem_range.mp hj).le
      unfold B
      gcongr
    refine (Finset.sum_le_sum hu).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm _ (J:ℝ),
      ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) J), ENNReal.ofReal_natCast]
  · rw [ENNReal.ofReal_mul hB, moment,
      ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (moment_summable d),
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum (fun j => ?_)
    have ht : μ (E (j + J)) ≤ ENNReal.ofReal ((1/2:ℝ)^j) := by
      apply (htail _).trans
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right hJ (by positivity)).trans_eq ?_
      rw [pow_add, mul_left_comm, ← mul_pow]
      norm_num
    refine (mul_le_mul' (hcost _) ht).trans ?_
    rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    unfold B
    rw [← mul_assoc, mul_assoc D ((A+J)^d), ← mul_pow]
    have hl : A + (↑j + ↑J) ≤ (A+J)*((j:ℝ)+1) := by
      linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) j),
        show 0 ≤ (J:ℝ)*j by positivity]
    gcongr

end Expected


/-- Applying the cost bound at the actual ramp probes. The integrand counts
every exceptional round, so it also covers any smaller set of continuations. -/
theorem expected_probe_charges {p : ℝ → ℝ} (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M) (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1)
    {J : ℕ} (hJ : 2*n*M ≤ (2:ℝ)^J)
    {D : ℝ} (hD : 0 ≤ D) (hA : 1 ≤ A) (d : ℕ) {cost : ℕ → ℝ≥0∞}
    (hcost : ∀ j, cost j ≤ ENNReal.ofReal (D*(A+j)^d)) :
    (∫⁻ X, charges (exceptional n a) cost X ∂sampleLaw p n) ≤
      ENNReal.ofReal (D*(A+J)^d*(J + moment d)) := by
  have : IsProbabilityMeasure (sampleLaw p n) := by
    have := hp.isProbabilityMeasure
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => obsLaw p))
    infer_instance
  exact expected_charges (measurable_exceptional n a)
    (exceptional_probability hp hM hden hn ha ha') hJ hD hA d hcost

end LinearZero.GapIntegral
