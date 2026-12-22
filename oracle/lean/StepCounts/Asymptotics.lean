module

public import StepCounts.Moments
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Q(n) is asymptotic to the square root of πn/2, hence the limiting mean and variance. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ}

theorem sum_div_range (n r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (i : ℝ) / n = ((r : ℝ) + 1) * r / (2 * n) := by
  rw [← Finset.sum_div]
  have h : ∑ i ∈ Finset.range (r + 1), (i : ℝ) = ((r : ℝ) + 1) * r / 2 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h, div_div]

theorem birthdayTail_nonneg (hn : 0 < n) (r : ℕ) : 0 ≤ birthdayTail n r := by
  rcases le_or_gt r n with h | h
  · refine Finset.prod_nonneg fun i hi => sub_nonneg.mpr ?_
    refine (div_le_one (by positivity)).mpr ?_
    exact_mod_cast ((Finset.mem_range.mp hi).trans_le h).le
  · rw [birthdayTail_eq_zero hn h]

theorem birthdayTail_le (hn : 0 < n) (r : ℕ) :
    birthdayTail n (r + 1) ≤ Real.exp (-(((r : ℝ) + 1) * r / (2 * n))) := by
  rcases le_or_gt (r + 1) n with h | h
  · rw [← sum_div_range, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr ?_) fun i _ => ?_
    · refine (div_le_one (by positivity)).mpr ?_
      exact_mod_cast ((Finset.mem_range.mp hi).trans_le h).le
    · linarith [Real.add_one_le_exp (-((i : ℝ) / n))]
  · rw [birthdayTail_eq_zero hn h]; exact (Real.exp_pos _).le

theorem le_birthdayTail {r : ℕ} (hr : r < n) :
    Real.exp (-(((r : ℝ) + 1) * r / (2 * n) / (1 - (r : ℝ) / n))) ≤ birthdayTail n (r + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  have hq : 0 < 1 - (r : ℝ) / n := sub_pos.mpr ((div_lt_one hn').mpr (by exact_mod_cast hr))
  rw [← sum_div_range, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
  have hir : (i : ℝ) / n ≤ (r : ℝ) / n := by
    gcongr; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi0 : 0 ≤ (i : ℝ) / n := by positivity
  have hp : 0 < 1 - (i : ℝ) / n := by linarith
  rw [← Real.le_log_iff_exp_le hp]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  have h₁ : 1 - (1 - (i : ℝ) / n)⁻¹ = -((i : ℝ) / n / (1 - (i : ℝ) / n)) := by
    have hp' := hp.ne'
    generalize (i : ℝ) / n = u at hp'
    field_simp; ring
  rw [h₁, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hi0 hq (by linarith)

/-- The rescaled tail, as a step function on the half line. -/
def tailStep (n : ℕ) (x : ℝ) : ℝ := birthdayTail n (⌊x * √n⌋₊ + 1)

theorem measurable_tailStep (n : ℕ) : Measurable (tailStep n) :=
  (measurable_of_countable fun k : ℕ => birthdayTail n (k + 1)).comp
    (Nat.measurable_floor.comp (measurable_id.mul_const _))

theorem integral_tailStep (hn : 0 < n) : ∫ x in Ioi (0 : ℝ), tailStep n x = ramanujanQ n / √n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let a : ℕ → ℝ := fun k => (k : ℝ) / √n
  have ha (k : ℕ) : a k ≤ a (k + 1) := by simp only [a]; gcongr; simp
  have hc (k : ℕ) (x : ℝ) (hx : x ∈ Ico (a k) (a (k + 1))) :
      tailStep n x = birthdayTail n (k + 1) := by
    have h₁ := (div_le_iff₀ hs).mp hx.1
    have h₂ := (lt_div_iff₀ hs).mp hx.2
    have : ⌊x * √n⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h₁)).mpr
      ⟨h₁, by exact_mod_cast h₂⟩
    rw [tailStep, this]
  have hi (k : ℕ) : IntervalIntegrable (tailStep n) volume (a k) (a (k + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (ha k),
      integrableOn_congr_fun (hc k) measurableSet_Ico]
    exact integrableOn_const (by simp)
  have he (k : ℕ) : ∫ x in a k..a (k + 1), tailStep n x = birthdayTail n (k + 1) / √n := by
    rw [intervalIntegral.integral_of_le (ha k), ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (hc k), setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (ha k))]
    simp only [a]; push_cast; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n) fun k _ => hi k
  simp_rw [he] at hsum
  have h0 : a 0 = 0 := by simp [a]
  rw [ramanujanQ, Finset.sum_div, hsum, h0,
    intervalIntegral.integral_of_le (by simp only [a]; positivity)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self fun x hx => ?_
  have hx' : (n : ℝ) / √n < x := not_le.mp fun h => hx.2 ⟨hx.1, h⟩
  refine birthdayTail_eq_zero hn (Nat.lt_succ_of_le (Nat.le_floor ?_))
  exact ((div_lt_iff₀ hs).mp hx').le

theorem tailStep_le (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    tailStep n x ≤ Real.exp (1 / 4) * Real.exp (-(1 / 4) * x ^ 2) := by
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hs : 0 < √(n : ℝ) := by linarith
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  refine (birthdayTail_le hn _).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h₁ := Nat.lt_floor_add_one (x * √n)
  have h₂ : 0 ≤ (⌊x * √n⌋₊ : ℝ) := Nat.cast_nonneg _
  set k : ℝ := (⌊x * √n⌋₊ : ℝ)
  have hk : x * √n * (x * √n - 1) ≤ (k + 1) * k := by
    nlinarith [mul_pos hx hs]
  have : (x ^ 2 - x) / 2 ≤ (k + 1) * k / (2 * n) := by
    rw [← hsq, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hx.le hs.le) (sub_nonneg.mpr hs1)]
  nlinarith [sq_nonneg (x - 1)]

theorem tailStep_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => tailStep n x) atTop (𝓝 (Real.exp (-(1 / 2) * x ^ 2))) := by
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hk : Tendsto (fun n : ℕ => (⌊x * √n⌋₊ : ℝ) / √n) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.le).comp hs
  have hsq (n : ℕ) : √(n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hE : Tendsto (fun n : ℕ => ((⌊x * √n⌋₊ : ℝ) + 1) * ⌊x * √n⌋₊ / (2 * n)) atTop
      (𝓝 (1 / 2 * x ^ 2)) := by
    have h := ((hk.add hinv).mul hk).div_const 2
    rw [show (x + 0) * x / 2 = 1 / 2 * x ^ 2 by ring] at h
    refine h.congr fun n => ?_
    rw [← one_div, ← add_div, div_mul_div_comm, hsq, div_div, mul_comm (n : ℝ) 2]
  have hR : Tendsto (fun n : ℕ => 1 - (⌊x * √n⌋₊ : ℝ) / n) atTop (𝓝 1) := by
    have h := (hk.mul hinv).const_sub 1
    rw [mul_zero, sub_zero] at h
    refine h.congr fun n => ?_
    rw [← div_eq_mul_inv, div_div, hsq]
  have hlo := (hE.div hR one_ne_zero).neg
  rw [div_one, ← neg_mul] at hlo
  have hup := hE.neg
  rw [← neg_mul] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((Real.continuous_exp.tendsto _).comp hlo) ((Real.continuous_exp.tendsto _).comp hup) ?_ ?_
  · filter_upwards [hR.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n h hn
    refine le_birthdayTail ?_
    have := (div_lt_one (by exact_mod_cast hn : (0 : ℝ) < n)).mp (sub_pos.mp h)
    exact_mod_cast this
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact birthdayTail_le hn _

theorem ramanujanQ_tendsto :
    Tendsto (fun n : ℕ => ramanujanQ n / √n) atTop (𝓝 √(Real.pi / 2)) := by
  have hlim : ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2) * x ^ 2) = √(Real.pi / 2) := by
    rw [integral_gaussian_Ioi, show Real.pi / (1 / 2) = 2 ^ 2 * (Real.pi / 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have h : Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), tailStep n x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2) * x ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp (1 / 4) * Real.exp (-(1 / 4) * x ^ 2))
      (Eventually.of_forall fun n => (measurable_tailStep n).aestronglyMeasurable) ?_
      ((integrable_exp_neg_mul_sq (by norm_num)).integrableOn.const_mul _) ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tailStep n x from birthdayTail_nonneg hn _)]
      exact tailStep_le hn hx
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact tailStep_tendsto hx
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact integral_tailStep hn

/-- **Limiting mean**: E m⁺ ~ √(πn/2). -/
theorem uniform_oracle_mean_tendsto :
    Tendsto (fun n : ℕ => (∫ X, (maxCount flat X : ℝ) ∂iidLaw uniformLaw n) / √n) atTop
      (𝓝 √(Real.pi / 2)) := by
  refine ramanujanQ_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [uniform_oracle_mean hn]

/-- **Limiting variance**: Var m⁺ ~ (2 - π/2) n. -/
theorem uniform_oracle_variance_tendsto :
    Tendsto (fun n : ℕ => Var[fun X => (maxCount flat X : ℝ); iidLaw uniformLaw n] / n) atTop
      (𝓝 (2 - Real.pi / 2)) := by
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := ((ramanujanQ_tendsto.mul hinv).const_sub 2).sub (ramanujanQ_tendsto.pow 2)
  rw [mul_zero, sub_zero, Real.sq_sqrt (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [uniform_oracle_variance hn, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt (Nat.cast_nonneg n),
    div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

end OracleCount
