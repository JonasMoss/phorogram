module

public import RoughRisk.Slope.Classes
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # A density outside of bounded variation

`rungs` is x plus a step function with infinitely many steps of height 3/4. The step function is
3/4 on (2^(-k-1), 2^(-k)] for even k and 0 for odd k. It is a bounded density with a finite
roughness of every order p < 1. No function that is equal to it almost everywhere on [0,1] has
bounded variation there. Its slope is 1 almost everywhere. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

/-- 1 on (2^(-k-1), 2^(-k)] for even k, and 0 for odd k. -/
def teeth (x : ℝ) : ℝ := if Even ⌈Real.logb 2 x⌉ then 1 else 0

/-- **The example**: x + (3/4) teeth x on [0,1]. -/
def rungs (x : ℝ) : ℝ := max 0 (min x 1) + 3/4 * teeth x

variable {x y p : ℝ} {k : ℕ}

theorem teeth_ring (h1 : (1/2:ℝ)^(k+1) < x) (h2 : x ≤ (1/2:ℝ)^k) :
    teeth x = if Even k then 1 else 0 := by
  have hx : 0 < x := lt_trans (by positivity) h1
  have e (j : ℕ) : (1/2:ℝ)^j = (2:ℝ)^(-(j:ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h3 : ⌈Real.logb 2 x⌉ = -(k:ℤ) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx]
      rw [e] at h1
      convert h1 using 2
      push_cast; ring
    · rw [Real.logb_le_iff_le_rpow (by norm_num) hx, ← e]; exact h2
  rw [teeth, h3]
  simp

/-- Each x in (0,1] lies in one of the rings. -/
theorem exists_ring (h0 : 0 < x) (h1 : x ≤ 1) : ∃ k : ℕ, (1/2:ℝ)^(k+1) < x ∧ x ≤ (1/2:ℝ)^k :=
  exists_nat_pow_near_of_lt_one h0 h1 (by norm_num) (by norm_num)

theorem teeth_mem (x : ℝ) : 0 ≤ teeth x ∧ teeth x ≤ 1 := by
  unfold teeth; split_ifs <;> norm_num

theorem teeth_meas : Measurable teeth := by
  have h : Measurable fun x : ℝ => ⌈Real.logb 2 x⌉ :=
    Int.measurable_ceil.comp (Real.measurable_log.div_const _)
  exact Measurable.ite (h (MeasurableSet.of_discrete (s := {n : ℤ | Even n}))) measurable_const
    measurable_const

theorem teeth_int (a b : ℝ) : IntervalIntegrable teeth volume a b :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun teeth_meas.aestronglyMeasurable
    (ae_of_all _ fun x => by
      simp only [Real.norm_of_nonneg (teeth_mem x).1, norm_one]; exact (teeth_mem x).2)

/-- The teeth cover two thirds of [0,1]. -/
theorem teeth_mass : ∫ x in (0:ℝ)..1, teeth x = 2/3 := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (teeth_int 0 (1/2)) (teeth_int (1/2) 1)
  have h2 : ∫ x in (1/2:ℝ)..1, teeth x = 1/2 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1:ℝ)) (ae_of_all _ fun x hx => ?_)]
    · simp; norm_num
    · rw [uIoc_of_le (by norm_num)] at hx
      rw [teeth_ring (k := 0) (by simpa using hx.1) (by simpa using hx.2)]; simp
  have h3 : ∫ x in (0:ℝ)..1, teeth (x/2) = ∫ x in (0:ℝ)..1, (1 - teeth x) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    obtain ⟨k, h4, h5⟩ := exists_ring hx.1 hx.2
    rw [teeth_ring h4 h5, teeth_ring (k := k+1) (by rw [pow_succ]; linarith)
      (by rw [pow_succ]; linarith)]
    by_cases hk : Even k <;> simp [hk, Nat.even_add_one]
  rw [intervalIntegral.integral_comp_div _ two_ne_zero, intervalIntegral.integral_sub
    intervalIntegrable_const (teeth_int 0 1)] at h3
  simp only [zero_div, smul_eq_mul, intervalIntegral.integral_const, sub_zero, mul_one] at h3
  linarith

theorem rungs_eq (h0 : 0 ≤ x) (h1 : x ≤ 1) : rungs x = x + 3/4 * teeth x := by
  rw [rungs, min_eq_left h1, max_eq_right h0]

/-- It is a bounded density. -/
theorem rungs_dens : BDens rungs 2 where
  meas := (measurable_const.max (measurable_id.min measurable_const)).add
    (teeth_meas.const_mul _)
  nonneg x := add_nonneg (le_max_left _ _) (by linarith [(teeth_mem x).1])
  le x := by
    have : max 0 (min x 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    rw [rungs]; linarith [(teeth_mem x).2]
  mass := by
    rw [intervalIntegral.integral_congr (g := fun x => x + 3/4 * teeth x) fun x hx => ?_,
      intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id)
        ((teeth_int 0 1).const_mul _), intervalIntegral.integral_const_mul, teeth_mass]
    · simp; norm_num
    · rw [uIcc_of_le zero_le_one] at hx; exact rungs_eq hx.1 hx.2

/-- **The roughness of every order p < 1 is finite.** An interval without a step has the bias of a
line. An interval whose largest step is at 2^(-k-1) is shorter than 2^(-k), and a family has at most
one such interval for each k. -/
theorem rungs_rough (hp0 : 0 < p) (hp1 : p < 1) : ∃ V, RoughLE rungs p V := by
  have h := rungs_dens
  let q : ℕ → ℝ := fun k => 4^(p/2) * ((1/2:ℝ)^k)^(1-p)
  have hq0 (k : ℕ) : 0 ≤ q k := by positivity
  have hq : Summable q := by
    have e (k : ℕ) : ((1/2:ℝ)^k)^(1-p) = ((1/2:ℝ)^(1-p))^k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    simp only [q, e]
    exact (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))).mul_left _
  refine ⟨1 + ∑' k, q k, fun S hS => ?_⟩
  have hκ (I : ℝ × ℝ) : ∃ k : ℕ, I ∈ S → (1/2:ℝ)^(k+1) < I.2 ∧ I.2 ≤ (1/2:ℝ)^k := by
    by_cases hI : I ∈ S
    · obtain ⟨a1, a2, a3⟩ := hS.sub I hI
      obtain ⟨k, hk⟩ := exists_ring (a1.trans_lt a2) a3
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose κ hκ using hκ
  let P : ℝ × ℝ → Prop := fun I => I.1 < (1/2:ℝ)^(κ I+1)
  have hterm (I) (hI : I ∈ S) : (bias rungs I.1 I.2 / (I.2-I.1))^(p/2) * (I.2-I.1)^(1-p) ≤
      (I.2 - I.1) + if P I then q (κ I) else 0 := by
    obtain ⟨a1, a2, a3⟩ := hS.sub I hI
    have hL := sub_pos.mpr a2
    have hb : 0 ≤ bias rungs I.1 I.2 / (I.2-I.1) := div_nonneg (bias_nonneg a2.le) hL.le
    obtain ⟨k1, k2⟩ := hκ I hI
    split_ifs with hP
    · have h1 : bias rungs I.1 I.2 / (I.2-I.1) ≤ 4 := bias_div_le h a2 fun y _ => by
        nlinarith [h.nonneg y, h.le y, h.nonneg I.1, h.le I.1]
      have h2 : I.2 - I.1 ≤ (1/2:ℝ)^(κ I) := by linarith
      have h3 : (bias rungs I.1 I.2 / (I.2-I.1))^(p/2) * (I.2-I.1)^(1-p) ≤ q (κ I) :=
        mul_le_mul (Real.rpow_le_rpow hb h1 (by positivity))
          (Real.rpow_le_rpow hL.le h2 (by linarith)) (by positivity) (by positivity)
      linarith
    · have h0 : (1/2:ℝ)^(κ I+1) ≤ I.1 := not_lt.mp hP
      have h1 : bias rungs I.1 I.2 ≤ (I.2-I.1)^2 * (I.2-I.1) := by
        refine (h.bias_le a2 (rungs I.2)).trans ((le_abs_self _).trans ?_)
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := I.1) (b := I.2)
          (f := fun y => (rungs y - rungs I.2)^2) (C := (I.2-I.1)^2) fun y hy => by
            rw [uIoc_of_le a2.le] at hy
            rw [rungs_eq (a1.trans hy.1.le) (hy.2.trans a3), rungs_eq (a1.trans a2.le) a3,
              teeth_ring (h0.trans_lt hy.1) (hy.2.trans k2), teeth_ring k1 k2,
              Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [hy.1, hy.2]
        rwa [Real.norm_eq_abs, abs_of_pos hL] at this
      rw [add_zero]
      calc _ ≤ ((I.2-I.1)^2)^(p/2) * (I.2-I.1)^(1-p) := by
            gcongr
            exact (div_le_iff₀ hL).mpr h1
        _ = I.2 - I.1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
            convert Real.rpow_one _ using 2
            push_cast; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add hS.len_le_one ?_
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn κ (S.filter P : Finset (ℝ × ℝ)) := by
    intro I hI J hJ hIJ
    obtain ⟨hI, hPI⟩ := Finset.mem_filter.mp hI
    obtain ⟨hJ, hPJ⟩ := Finset.mem_filter.mp hJ
    by_contra hne
    refine Set.disjoint_left.mp (hS.disj hI hJ hne) ⟨hPI, (hκ I hI).1.le⟩ ?_
    rw [hIJ]; exact ⟨hPJ, (hκ J hJ).1.le⟩
  rw [← Finset.sum_image hinj (f := q)]
  exact hq.sum_le_tsum _ fun k _ => hq0 k

end OracleCount.RoughRisk
