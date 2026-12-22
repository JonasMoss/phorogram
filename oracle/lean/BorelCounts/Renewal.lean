module

public import StepCounts.Meetings
public import Count.Atoms
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! The renewal identity between the central Poisson atoms and the Borel(1) weights.
Abel's identity gives the convolution. Counting returns up to time N gives total mass one
and an infinite mean. -/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

/-- `u_j = e^{-j} j^j / j!`, with `u_0 = 1`. -/
def returnMass (j : ℕ) : ℝ := Real.exp (-j) * (j : ℝ) ^ j / j.factorial

/-- `p_k = e^{-k} k^{k-1} / k!` for `k ≥ 1`, and `p_0 = 0`. -/
def borelMass (k : ℕ) : ℝ :=
  if k = 0 then 0 else Real.exp (-k) * (k : ℝ) ^ (k - 1) / k.factorial

@[simp] theorem returnMass_zero : returnMass 0 = 1 := by simp [returnMass]

@[simp] theorem borelMass_zero : borelMass 0 = 0 := by simp [borelMass]

theorem borelMass_eq {k : ℕ} (hk : k ≠ 0) :
    borelMass k = Real.exp (-k) * (k : ℝ) ^ (k - 1) / k.factorial := ite_eq_right hk

theorem returnMass_pos (j : ℕ) : 0 < returnMass j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · unfold returnMass; positivity

theorem borelMass_nonneg (k : ℕ) : 0 ≤ borelMass k := by
  unfold borelMass; split_ifs <;> positivity

theorem borelMass_pos {k : ℕ} (hk : 0 < k) : 0 < borelMass k := by
  rw [borelMass_eq hk.ne']; positivity

/-- Size biasing the Borel law gives the return probabilities. -/
theorem mul_borelMass {k : ℕ} (hk : k ≠ 0) : k * borelMass k = returnMass k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [borelMass_eq hk, returnMass, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
  ring

theorem returnMass_eq_poisson (n : ℕ) :
    returnMass n = (poissonMeasure (n : ℝ≥0)).real {n} := by
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast, returnMass]

theorem returnMass_le_one (n : ℕ) : returnMass n ≤ 1 := by
  rw [returnMass_eq_poisson]; exact measureReal_le_one

/-- **Renewal identity.** `u_n = ∑_{k=1}^n p_k u_{n-k}` for `n ≥ 1`. -/
theorem renewal_identity {n : ℕ} (hn : 1 ≤ n) :
    returnMass n = ∑ k ∈ Icc 1 n, borelMass k * returnMass (n - k) := by
  have h := renewal_sum hn
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)] at h
  simp only [Nat.descFactorial_one, CharP.cast_eq_zero, zero_mul, mul_zero, zero_add] at h
  rw [← pow_succ', Nat.sub_add_cancel hn] at h
  rw [returnMass, ← h, mul_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1, hkn⟩ := mem_Icc.mp hk
  have hw : (k : ℝ) * abelWeight ((1 : ℕ) : ℝ) (k - 1) = (k : ℝ) ^ (k - 1) := by
    unfold abelWeight
    split_ifs with h0
    · have : k = 1 := by omega
      subst this; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.add_sub_cancel_left] at h0 ⊢
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      push_cast; ring
  have hf : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have he : Real.exp (-(n : ℝ)) = Real.exp (-(k : ℝ)) * Real.exp (-((n - k : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast [Nat.cast_sub hkn]; ring
  rw [hw, borelMass_eq (by omega), returnMass, he, ← hf]
  have : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  field_simp

/-- The renewal identity determines its weights. -/
theorem renewal_unique {q : ℕ → ℝ}
    (hq : ∀ n, 1 ≤ n → returnMass n = ∑ k ∈ Icc 1 n, q k * returnMass (n - k)) :
    ∀ n, 1 ≤ n → q n = borelMass n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h := (hq n hn).symm.trans (renewal_identity hn)
    have hi : Icc 1 n = insert n (Icc 1 (n - 1)) := (insert_Icc_sub_one_right_eq_Icc hn).symm
    have hnot : n ∉ Icc 1 (n - 1) := by simp; omega
    rw [hi, sum_insert hnot, sum_insert hnot, sum_congr rfl (g := fun k =>
      borelMass k * returnMass (n - k))] at h
    · simpa using h
    · intro k hk
      obtain ⟨h1, h2⟩ := mem_Icc.mp hk
      rw [ih k (by omega) h1]

/-- Expected number of returns up to time `N`, including time 0. -/
def returnSum (N : ℕ) : ℝ := ∑ j ∈ range (N + 1), returnMass j

theorem returnSum_mono : Monotone returnSum := fun a b h =>
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => (returnMass_pos _).le

theorem returnSum_pos (N : ℕ) : 0 < returnSum N :=
  sum_pos (fun _ _ => returnMass_pos _) (by simp)

theorem returnSum_add_le (N M : ℕ) : returnSum (N + M) ≤ returnSum N + M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have : returnSum (N + (M + 1)) = returnSum (N + M) + returnMass (N + M + 1) := by
      unfold returnSum; rw [← add_assoc, sum_range_succ]
    rw [this]; push_cast; linarith [returnMass_le_one (N + M + 1)]

theorem returnSum_renewal (N : ℕ) :
    returnSum N = 1 + ∑ k ∈ Icc 1 N, borelMass k * returnSum (N - k) := by
  have h₁ : returnSum N = 1 + ∑ n ∈ Icc 1 N, returnMass n := by
    unfold returnSum
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), returnMass_zero]
    rfl
  rw [h₁, sum_congr rfl fun n hn => renewal_identity (mem_Icc.mp hn).1,
    sum_comm' (t' := Icc 1 N) (s' := fun k => Icc k N) (by
      intro n k; simp only [mem_Icc]; omega)]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum]
  congr 1
  have hk' := (mem_Icc.mp hk).2
  unfold returnSum
  refine sum_nbij' (fun n => n - k) (fun j => j + k) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc, mem_range] <;> intros <;> (try dsimp only) <;> omega

theorem not_summable_returnMass : ¬ Summable returnMass := by
  intro hs
  obtain ⟨C, hC, h⟩ := poisson_atom_bounds
  have hC' : 0 < C := one_pos.trans_le hC
  refine absurd (Real.summable_one_div_nat_rpow (p := 1 / 2)).mp ?_
  rw [Classical.not_imp]
  refine ⟨?_, by norm_num⟩
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left C)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hC'.le]
  rw [← Real.sqrt_eq_rpow, div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn)),
    returnMass_eq_poisson]
  linarith [(h n hn).1]

theorem tendsto_returnSum : Filter.Tendsto returnSum .atTop .atTop :=
  ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (returnMass_pos n).le).mp
    not_summable_returnMass).comp (Filter.tendsto_add_atTop_nat 1)

theorem borel_partial_le (M : ℕ) : ∑ k ∈ Icc 1 M, borelMass k ≤ 1 := by
  by_contra! hlt
  obtain ⟨N, hN⟩ := (tendsto_returnSum.eventually_gt_atTop
    (M / (∑ k ∈ Icc 1 M, borelMass k - 1))).exists
  rw [div_lt_iff₀ (by linarith)] at hN
  have h₁ := returnSum_renewal (N + M)
  have h₂ : ∑ k ∈ Icc 1 M, borelMass k * returnSum N ≤
      ∑ k ∈ Icc 1 (N + M), borelMass k * returnSum (N + M - k) := by
    refine (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (returnSum_mono ?_)
      (borelMass_nonneg k)).trans (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl (by omega)) fun k _ _ =>
          mul_nonneg (borelMass_nonneg k) (returnSum_pos _).le)
    have := (mem_Icc.mp hk).2; omega
  rw [← sum_mul] at h₂
  linarith [returnSum_add_le N M]

theorem le_borel_partial (N : ℕ) : 1 - 1 / returnSum N ≤ ∑ k ∈ Icc 1 N, borelMass k := by
  have h := returnSum_renewal N
  have h₂ : ∑ k ∈ Icc 1 N, borelMass k * returnSum (N - k) ≤
      ∑ k ∈ Icc 1 N, borelMass k * returnSum N :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (returnSum_mono (Nat.sub_le _ _))
      (borelMass_nonneg k)
  rw [← sum_mul] at h₂
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (returnSum_pos N)]
  linarith

/-- **The Borel(1) weights have total mass one.** -/
theorem hasSum_borelMass : HasSum borelMass 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg borelMass_nonneg,
    ← Filter.tendsto_add_atTop_iff_nat 1]
  have he (N : ℕ) : ∑ k ∈ range (N + 1), borelMass k = ∑ k ∈ Icc 1 N, borelMass k := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), borelMass_zero, zero_add]
    rfl
  simp_rw [he]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N => 1 - 1 / returnSum N) ?_
    tendsto_const_nhds le_borel_partial borel_partial_le
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds.div_atTop tendsto_returnSum (a := (1 : ℝ)))

/-- **The Borel(1) law has infinite mean.** -/
theorem borel_mean_infinite : ¬ Summable fun k : ℕ => (k : ℝ) * borelMass k := by
  intro h
  refine not_summable_returnMass ((summable_nat_add_iff 1).mp ?_)
  refine ((summable_nat_add_iff 1).mpr h).congr fun k => ?_
  exact mul_borelMass (Nat.succ_ne_zero k)

end OracleCount
