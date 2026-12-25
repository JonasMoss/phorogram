module

public import TameBins.Goals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The greedy rule: the numbers

Once a greedy bin has one observation it is in a state `r ≥ 0`: it ends after the time `r` unless
an observation comes first. After an observation at time `x ≤ r` the state is `r - x + 1/2`. For
gaps that are exponential, `stop j r` is the probability that exactly `j` more observations come.
It has a closed form. Here are the recursion, the sum and the mean, for `stop` and for the law
`sparse` of the sizes.
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Greedy

/-- The volume of the increasing sequences of `j` observations that keep the bin open. -/
def vol (j : ℕ) (r : ℝ) : ℝ := if j = 0 then 1 else r * (r + j / 2) ^ (j - 1) / j.factorial

/-- The probability that exactly `j` observations come from the state `r` on. -/
def stop (j : ℕ) (r : ℝ) : ℝ := exp (-r - j / 2) * vol j r

/-- One observation: the recursion operator. -/
def step (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x in (0:ℝ)..r, exp (-x) * g (r - x + 1 / 2)

/-- The first observation: the state after it is `1/2 - x` if it comes at `x < 1/2`, else `0`. -/
def first (g : ℝ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..(1 / 2), exp (-x) * g (1 / 2 - x)) + exp (-(1 / 2)) * g 0

@[simp] theorem vol_zero (r : ℝ) : vol 0 r = 1 := by simp [vol]

theorem vol_succ (j : ℕ) (r : ℝ) :
    vol (j + 1) r = r * (r + (j + 1) / 2) ^ j / (j + 1).factorial := by simp [vol]

theorem continuous_vol (j : ℕ) : Continuous (vol j) := by
  cases j with
  | zero => exact continuous_const.congr fun r => (vol_zero r).symm
  | succ j => exact (by fun_prop : Continuous fun r : ℝ =>
      r * (r + (j + 1) / 2) ^ j / (j + 1).factorial).congr fun r => (vol_succ j r).symm

@[fun_prop] theorem continuous_stop (j : ℕ) : Continuous (stop j) := by
  have := continuous_vol j
  unfold stop; fun_prop

theorem vol_nonneg (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ vol j r := by
  unfold vol; split_ifs <;> positivity

theorem stop_nonneg (j : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ stop j r :=
  mul_nonneg (exp_pos _).le (vol_nonneg j hr)

@[simp] theorem stop_zero (r : ℝ) : stop 0 r = exp (-r) := by simp [stop]

theorem hasDerivAt_vol (j : ℕ) (r : ℝ) : HasDerivAt (vol (j + 1)) (vol j (r + 1 / 2)) r := by
  have h : HasDerivAt (fun r : ℝ => r * (r + (j + 1) / 2) ^ j / (j + 1).factorial)
      ((1 * (r + (j + 1) / 2) ^ j + r * (j * (r + (j + 1) / 2) ^ (j - 1) * 1)) /
        (j + 1).factorial) r :=
    ((hasDerivAt_id' r).mul (((hasDerivAt_id' r).add_const _).pow j)).div_const _
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => vol_succ j r)).congr_deriv ?_
  cases j with
  | zero => simp
  | succ i =>
    rw [vol_succ]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have : (i.factorial : ℝ) ≠ 0 := by positivity
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (i : ℝ) + 1 + 1 ≠ 0 := by positivity
    have e : r + 1 / 2 + ((i : ℝ) + 1) / 2 = r + (i + 1 + 1) / 2 := by ring
    rw [e, div_eq_div_iff (by positivity) (by positivity), pow_succ]
    ring

private theorem integral_vol (j : ℕ) (r c a : ℝ) :
    ∫ x in (0:ℝ)..a, vol j (r - x + c) = vol (j + 1) (r + c - 1 / 2)
      - vol (j + 1) (r - a + c - 1 / 2) := by
  have h : ∀ x ∈ uIcc 0 a, HasDerivAt (fun x => -vol (j + 1) (r - x + c - 1 / 2))
      (vol j (r - x + c)) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => r - x + c - 1 / 2) (-1) x :=
      (((hasDerivAt_id' x).const_sub r).add_const c).sub_const _
    have h2 := ((hasDerivAt_vol j (r - x + c - 1 / 2)).comp x h1).neg
    refine h2.congr_deriv ?_
    rw [sub_add_cancel]; ring
  have hc : Continuous fun x => vol j (r - x + c) := (continuous_vol j).comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  simp only [sub_zero]; ring

theorem stop_succ (j : ℕ) (r : ℝ) : stop (j + 1) r = step (stop j) r := by
  have h : ∀ x, exp (-x) * stop j (r - x + 1 / 2) =
      exp (-r - (j + 1 : ℕ) / 2) * vol j (r - x + 1 / 2) := fun x => by
    rw [stop, ← mul_assoc, ← exp_add]; congr 2; push_cast; ring
  simp only [step, h, intervalIntegral.integral_const_mul, integral_vol]
  have : vol (j + 1) (r - r + 1 / 2 - 1 / 2) = 0 := by simp [vol_succ]
  rw [this, stop]; ring_nf

theorem first_stop (j : ℕ) : first (stop j) = sparse (j + 1) := by
  have h : ∀ x, exp (-x) * stop j (1 / 2 - x) =
      exp (-(1 / 2) - j / 2) * vol j (1 / 2 - x + 0) := fun x => by
    rw [stop, ← mul_assoc, ← exp_add, add_zero]; congr 2; ring
  simp only [first, h, intervalIntegral.integral_const_mul, integral_vol]
  cases j with
  | zero => simp [vol_succ, sparse]; ring
  | succ i =>
    have e : exp (-(1 / 2) - ((i + 1 : ℕ) : ℝ) / 2) = exp (-(((i + 1 + 1 : ℕ) : ℝ) / 2)) := by
      congr 1; push_cast; ring
    have h0 : stop (i + 1) 0 = 0 := by simp [stop, vol_succ]
    rw [h0, e, sparse, ite_eq_right (by omega), vol_succ, vol_succ]
    simp only [Nat.add_sub_cancel]
    push_cast
    have e1 : (1 / 2 - 1 / 2 + 0 - 1 / 2 + ((i : ℝ) + 1 + 1) / 2) = (i + 1) / 2 := by ring
    have e2 : (i : ℝ) + 1 + 1 - 1 = i + 1 := by ring
    rw [e1, e2, div_pow, pow_succ (2:ℝ) (i + 1)]
    field_simp
    ring

/-! ### Linearity -/

section linear
variable {g h : ℝ → ℝ}

theorem step_sub (hg : Continuous g) (hh : Continuous h) (r : ℝ) :
    step (fun x => g x - h x) r = step g r - step h r := by
  unfold step
  rw [← intervalIntegral.integral_sub]
  · congr 1; ext x; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem first_sub (hg : Continuous g) (hh : Continuous h) :
    first (fun x => g x - h x) = first g - first h := by
  have : (∫ x in (0:ℝ)..(1 / 2), exp (-x) * (g (1 / 2 - x) - h (1 / 2 - x))) =
      (∫ x in (0:ℝ)..(1 / 2), exp (-x) * g (1 / 2 - x)) -
        ∫ x in (0:ℝ)..(1 / 2), exp (-x) * h (1 / 2 - x) := by
    rw [← intervalIntegral.integral_sub]
    · congr 1; ext x; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold first; rw [this]; ring

theorem step_mono (hg : Continuous g) (hh : Continuous h) (hgh : ∀ x, 0 ≤ x → g x ≤ h x) {r : ℝ}
    (hr : 0 ≤ r) : step g r ≤ step h r := by
  refine intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
  exact mul_le_mul_of_nonneg_left (hgh _ (by linarith [hx.2])) (exp_pos _).le

theorem first_mono (hg : Continuous g) (hh : Continuous h) (hgh : ∀ x, 0 ≤ x → g x ≤ h x) :
    first g ≤ first h := by
  refine add_le_add (intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_)
    (mul_le_mul_of_nonneg_left (hgh _ le_rfl) (exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (hgh _ (by linarith [hx.2])) (exp_pos _).le

end linear

theorem step_const (c r : ℝ) : step (fun _ => c) r = c * (1 - exp (-r)) := by
  simp only [step, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_comp_neg (fun x => exp x), integral_exp]; simp; ring

theorem first_const (c : ℝ) : first (fun _ => c) = c := by
  simp only [first, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_comp_neg (fun x => exp x), integral_exp]; simp; ring

private theorem integral_linear (a b r : ℝ) : ∫ x in (0:ℝ)..r, exp (-x) * (a - b * x) =
    (a - b) - exp (-r) * (a - b - b * r) := by
  have h : ∀ x ∈ uIcc 0 r, HasDerivAt (fun x => -(exp (-x) * (a - b - b * x)))
      (exp (-x) * (a - b * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun x => exp (-x)) (exp (-x) * -1) x := (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun x => a - b - b * x) (-(b * 1)) x :=
      ((hasDerivAt_id' x).const_mul b).const_sub _
    exact (h1.mul h2).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

theorem step_two_mul (r : ℝ) : step (fun x => 2 * x) r = 2 * r - (1 - exp (-r)) := by
  have : ∀ x, 2 * (r - x + 1 / 2) = (2 * r + 1) - 2 * x := fun x => by ring
  simp only [step, this, integral_linear]; ring

theorem first_two_mul : first (fun x => 2 * x) = 2 * exp (-(1 / 2)) - 1 := by
  have : ∀ x : ℝ, 2 * (1 / 2 - x) = 1 - 2 * x := fun x => by ring
  simp only [first, this, integral_linear]; ring

/-! ### Geometric decay -/

/-- The factor of decay, about 0.82. -/
def rho : ℝ := exp (1 / 2) / 2

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem rho_lt_one : rho < 1 := by
  have h : exp (1 / 2) ^ 2 < 2 ^ 2 := by
    rw [← exp_natCast_mul]; norm_num; linarith [exp_one_lt_d9]
  have := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h
  unfold rho; linarith

theorem step_exp_le (C r : ℝ) (hC : 0 ≤ C) : step (fun x => C * exp x) r ≤ C * rho * exp r := by
  have h : ∀ x, exp (-x) * (C * exp (r - x + 1 / 2)) =
      C * exp (r + 1 / 2) * exp (-2 * x) := fun x => by
    rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]; ring_nf
  have h2 : ∫ x in (0:ℝ)..r, exp (-2 * x) = (1 - exp (-2 * r)) / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => exp x) (by norm_num : (-2:ℝ) ≠ 0),
      integral_exp]
    simp; ring
  simp only [step, h, intervalIntegral.integral_const_mul, h2]
  have := mul_nonneg (mul_nonneg hC (exp_pos (r + 1 / 2)).le) (exp_pos (-2 * r)).le
  have e : C * rho * exp r = C * exp (r + 1 / 2) / 2 := by rw [exp_add, rho]; ring
  rw [e]; linarith

/-! ### The probability that at least `n` observations come -/

/-- The probability that at least `n` observations come from the state `r` on. -/
def more (n : ℕ) (r : ℝ) : ℝ := 1 - ∑ j ∈ Finset.range n, stop j r

@[fun_prop] theorem continuous_more (n : ℕ) : Continuous (more n) := by unfold more; fun_prop

theorem more_add_one (n : ℕ) (r : ℝ) : more (n + 1) r = more n r - stop n r := by
  rw [more, more, Finset.sum_range_succ]; ring

theorem more_succ (n : ℕ) (r : ℝ) : more (n + 1) r = step (more n) r := by
  induction n with
  | zero =>
    have : more 0 = fun _ => (1:ℝ) := by ext; simp [more]
    rw [this, step_const]; simp [more]
  | succ n ih =>
    have : more (n + 1) = fun r => more n r - stop n r := funext (more_add_one n)
    rw [more_add_one, ih, stop_succ, this, step_sub (continuous_more n) (continuous_stop n)]

/-- Repeated steps lead to geometric decay. -/
theorem decay {G : ℕ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hG : ∀ n, Continuous (G n))
    (hs : ∀ n r, G (n + 1) r = step (G n) r) (h0 : ∀ r, 0 ≤ r → 0 ≤ G 0 r ∧ G 0 r ≤ C * exp r) :
    ∀ n r, 0 ≤ r → 0 ≤ G n r ∧ G n r ≤ C * rho ^ n * exp r := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro r hr
    rw [hs]
    constructor
    · have := step_mono (g := fun _ => 0) continuous_const (hG n) (fun x hx => (ih x hx).1) hr
      rwa [step_const, zero_mul] at this
    · refine (step_mono (hG n) (by fun_prop) (fun x hx => (ih x hx).2) hr).trans ?_
      refine (step_exp_le _ r (mul_nonneg hC (pow_nonneg rho_pos.le n))).trans_eq ?_
      ring

theorem more_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ more n r ∧ more n r ≤ rho ^ n * exp r := by
  have := decay zero_le_one continuous_more more_succ (fun r hr => by simp [more, hr]) n r hr
  simpa using this

/-- What is missing in the partial sums for the mean number of observations. -/
def rem (n : ℕ) (r : ℝ) : ℝ := 2 * r - ∑ j ∈ Finset.range n, more (j + 1) r

@[fun_prop] theorem continuous_rem (n : ℕ) : Continuous (rem n) := by unfold rem; fun_prop

theorem rem_add_one (n : ℕ) (r : ℝ) : rem (n + 1) r = rem n r - more (n + 1) r := by
  rw [rem, rem, Finset.sum_range_succ]; ring

theorem rem_succ (n : ℕ) (r : ℝ) : rem (n + 1) r = step (rem n) r := by
  induction n with
  | zero =>
    have : rem 0 = fun r => 2 * r := by ext; simp [rem]
    rw [this, step_two_mul]; simp [rem, more]
  | succ n ih =>
    have : rem (n + 1) = fun r => rem n r - more (n + 1) r := funext (rem_add_one n)
    rw [rem_add_one, ih, more_succ, this, step_sub (continuous_rem n) (continuous_more _)]

theorem rem_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ rem n r ∧ rem n r ≤ 2 * rho ^ n * exp r :=
  decay zero_le_two continuous_rem rem_succ
    (fun r hr => by simp only [rem, Finset.range_zero, Finset.sum_empty, sub_zero]
                    constructor <;> linarith [add_one_le_exp r]) n r hr

/-! ### The law of the size -/

theorem sparse_nonneg (k : ℕ) : 0 ≤ sparse k := by
  unfold sparse
  split_ifs with h
  · positivity
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (0:ℝ) ≤ k - 1 := by rw [sub_nonneg]; exact_mod_cast hk
      positivity

theorem first_more (n : ℕ) : first (more n) = 1 - ∑ j ∈ Finset.range n, sparse (j + 1) := by
  induction n with
  | zero =>
    have : more 0 = fun _ => (1:ℝ) := by ext; simp [more]
    rw [this, first_const]; simp
  | succ n ih =>
    have : more (n + 1) = fun r => more n r - stop n r := funext (more_add_one n)
    rw [this, first_sub (continuous_more n) (continuous_stop n), ih, first_stop,
      Finset.sum_range_succ]; ring

theorem first_rem (n : ℕ) : first (rem n) = 2 * exp (-(1 / 2)) - 1 -
    ∑ j ∈ Finset.range n, (1 - ∑ i ∈ Finset.range (j + 1), sparse (i + 1)) := by
  induction n with
  | zero =>
    have : rem 0 = fun r => 2 * r := by ext; simp [rem]
    rw [this, first_two_mul]; simp
  | succ n ih =>
    have : rem (n + 1) = fun r => rem n r - more (n + 1) r := funext (rem_add_one n)
    rw [this, first_sub (continuous_rem n) (continuous_more _), ih, first_more,
      Finset.sum_range_succ (fun j => 1 - ∑ i ∈ Finset.range (j + 1), sparse (i + 1))]; ring

/-- The constant in the bounds. -/
def big : ℝ := first exp

private theorem first_exp_mul (c : ℝ) : first (fun x => c * exp x) = c * big := by
  have : ∀ x, exp (-x) * (c * exp (1 / 2 - x)) = c * (exp (-x) * exp (1 / 2 - x)) :=
    fun x => by ring
  simp only [first, big, this, intervalIntegral.integral_const_mul]; ring

theorem first_bound {g : ℝ → ℝ} {c : ℝ} (hg : Continuous g)
    (h : ∀ r, 0 ≤ r → 0 ≤ g r ∧ g r ≤ c * exp r) : 0 ≤ first g ∧ first g ≤ c * big := by
  constructor
  · have := first_mono (g := fun _ => 0) continuous_const hg fun x hx => (h x hx).1
    rwa [first_const] at this
  · rw [← first_exp_mul]
    exact first_mono hg (by fun_prop) fun x hx => (h x hx).2

/-- The size is at least `n + 1` with a probability that decays geometrically. -/
theorem sparse_tail (n : ℕ) : 0 ≤ 1 - ∑ j ∈ Finset.range n, sparse (j + 1) ∧
    1 - ∑ j ∈ Finset.range n, sparse (j + 1) ≤ rho ^ n * big := by
  rw [← first_more]
  exact first_bound (continuous_more n) fun r hr => more_bound n hr

theorem tendsto_rho : Tendsto (fun n : ℕ => rho ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt_one

/-- **The law of the size has sum one.** -/
theorem hasSum_sparse : HasSum (fun k => sparse (k + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sparse_nonneg _]
  have h : Tendsto (fun n => 1 - ∑ j ∈ Finset.range n, sparse (j + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (sparse_tail n).1) (fun n => (sparse_tail n).2)
      (by simpa using tendsto_rho.mul_const big)
  simpa using h.const_sub 1

theorem sparse_le (k : ℕ) : sparse (k + 1) ≤ rho ^ k * big := by
  have h := (sparse_tail (k + 1)).1
  rw [Finset.sum_range_succ] at h
  linarith [(sparse_tail k).2]

private theorem partial_mean (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * sparse (k + 1) = 2 * exp (-(1 / 2)) - first (rem n)
      - n * (1 - ∑ i ∈ Finset.range n, sparse (i + 1))
      - (1 - ∑ i ∈ Finset.range n, sparse (i + 1)) := by
  induction n with
  | zero => rw [first_rem]; simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, first_rem, first_rem, Finset.sum_range_succ _ n,
      Finset.sum_range_succ _ n]
    push_cast; ring

/-- **The mean size.** -/
theorem hasSum_mul_sparse :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * sparse (k + 1)) (2 * exp (-(1 / 2))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => mul_nonneg (by positivity) (sparse_nonneg _)]
  simp only [partial_mean]
  have h1 : Tendsto (fun n => 1 - ∑ j ∈ Finset.range n, sparse (j + 1)) atTop (𝓝 0) := by
    simpa using hasSum_sparse.tendsto_sum_nat.const_sub 1
  have h2 : Tendsto (fun n : ℕ => n * (1 - ∑ j ∈ Finset.range n, sparse (j + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (sparse_tail n).1)
      (fun n => mul_le_mul_of_nonneg_left (sparse_tail n).2 n.cast_nonneg) ?_
    simpa [mul_assoc] using
      (tendsto_self_mul_const_pow_of_lt_one rho_pos.le rho_lt_one).mul_const big
  have h3 : Tendsto (fun n => first (rem n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (first_bound (continuous_rem n) fun r hr => rem_bound n hr).1)
      (fun n => (first_bound (continuous_rem n) fun r hr => rem_bound n hr).2) ?_
    simpa using (tendsto_rho.const_mul 2).mul_const big
  simpa using ((h3.const_sub (2 * exp (-(1 / 2)))).sub h2).sub h1

end TameBins.Greedy
