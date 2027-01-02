import NoLog.Node

/-! # The risk of one coefficient where few observations are expected

Let x ≤ 1. A coefficient can only be kept if there are at least 192 observations. The mean of e^N - 1 - (e-1)N is of order
x², and so is the risk of a false coefficient. `node_risk_all` is the bound for all x. -/

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace NoLog
open OracleCount SampleTree
open TailCounts (hits)

lemma exp_rest {w : ℝ} (hw : 0 ≤ w) : Real.exp w - 1 - w ≤ w^2 * Real.exp w := by
  have h1 : Real.exp w - 1 ≤ w * Real.exp w := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-w)) (Real.exp_pos w).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hw
  nlinarith

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {A B : Set ℝ} {θ x m : ℝ}

/-- A count is a whole number. -/
lemma hits_nat (X : Fin n → ℝ) (A : Set ℝ) : ∃ k : ℕ, hits X A = k := by
  classical
  refine ⟨(Finset.univ.filter fun i => X i ∈ A).card, ?_⟩
  rw [TailCounts.hits, Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]

theorem kept_small (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (hθ : 0 < θ)
    (hx : x = n * ν.real A + n * ν.real B) (hx1 : x ≤ 1) :
    ∫ X : Fin n → ℝ, used θ (hits X A + hits X B) (hits X A - hits X B) ^ 2 ∂sampleLaw n ν ≤
      2048 * x^2 * Real.exp (-price θ x/64) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have bA := bd_hits (n := n) hA; have bB := bd_hits (n := n) hB
  have bN := bA.add bB
  set E := Real.exp (-price θ x/64) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set w := Real.exp 1 - 1 with hw
  have w1 : 1 ≤ w := by linarith [Real.exp_one_gt_d9]
  have w2 : w ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hp : ∀ X : Fin n → ℝ, used θ (hits X A + hits X B) (hits X A - hits X B) ^ 2 ≤
      64 * E * (Real.exp (1 * hits X A + 1 * hits X B) - 1 - w * (hits X A + hits X B)) := fun X => by
    have hA0 := hits_nonneg X A; have hB0 := hits_nonneg X B
    obtain ⟨k, hk⟩ : ∃ k : ℕ, hits X A + hits X B = k := by
      obtain ⟨i, hi⟩ := hits_nat X A; obtain ⟨j, hj⟩ := hits_nat X B
      exact ⟨i+j, by rw [hi, hj]; push_cast; rfl⟩
    have h0 : 0 ≤ Real.exp (hits X A + hits X B) - 1 - w * (hits X A + hits X B) := by
      have := one_add_mul_le_pow (by linarith : -2 ≤ w) k
      rw [hk, show Real.exp (k:ℝ) = (1+w)^k by rw [hw, add_sub_cancel, ← Real.exp_natCast_mul, mul_one]]; linarith
    rw [one_mul, one_mul, used]
    split_ifs with hkp
    swap
    · rw [zero_pow two_ne_zero]; positivity
    set N := hits X A + hits X B with hN
    have hN0 : 0 ≤ N := add_nonneg hA0 hB0
    have hD : (hits X A - hits X B)^2 ≤ N^2 := by nlinarith
    rcases hN0.eq_or_lt with h1 | h1
    · rw [← h1] at hD; exact hD.trans (by rw [zero_pow two_ne_zero]; positivity)
    have hkN : price θ N ≤ N := by
      have : price θ N * N ≤ N * N := by nlinarith
      exact le_of_mul_le_mul_right this h1
    have b1 := price_ge θ N
    have b2 := (price_mono hθ hx0 (by linarith : x ≤ N)).trans hkN
    have b3 := Real.quadratic_le_exp_of_nonneg hN0
    have b4 : Real.exp N ≤ 2 * (Real.exp N - 1 - w * N) := by nlinarith
    calc (hits X A - hits X B)^2 ≤ N^2 := hD
      _ ≤ 32 * Real.exp (N/4) := sq_le_exp hN0
      _ ≤ 32 * Real.exp (-price θ x/64 + N) := by gcongr; linarith
      _ = 32 * E * Real.exp N := by rw [Real.exp_add]; ring
      _ ≤ 32 * E * (2 * (Real.exp N - 1 - w * N)) := by gcongr
      _ = _ := by ring
  have bE : Bd fun X : Fin n → ℝ => Real.exp (1 * hits X A + 1 * hits X B) := ((bA.smul 1).add (bB.smul 1)).exp
  have b1 := bE.sub (.const 1)
  have b2 := bN.smul w
  refine (integral_mono ((bd_used hA hB).sq.integrable _) (((b1.sub b2).smul (64*E)).integrable _) hp).trans ?_
  have hmean : ∫ X : Fin n → ℝ, (hits X A + hits X B) ∂sampleLaw n ν = x := by
    rw [integral_add (bA.integrable _) (bB.integrable _), integral_hits ν hA, integral_hits ν hB, hx]
  rw [integral_const_mul, integral_sub (b1.integrable _) (b2.integrable _), integral_sub (bE.integrable _) (integrable_const _),
    integral_const_mul, hmean]
  simp only [integral_const, probReal_univ, one_smul]
  have M := two_moment (n := n) (ν := ν) hA hB hd 1 1
  rw [← mul_add, ← hx, ← hw] at M
  have h1 := exp_rest (by positivity : 0 ≤ w * x)
  have h2 : Real.exp (w*x) ≤ 8 := by
    calc Real.exp (w*x) ≤ Real.exp (2:ℕ) := Real.exp_le_exp.2 (by push_cast; nlinarith)
      _ = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ 2.7182818286^2 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 8 := by norm_num
  have h3 : (w*x)^2 * Real.exp (w*x) ≤ (2*x)^2 * 8 := by gcongr
  calc _ ≤ 64 * E * ((2*x)^2 * 8) := by gcongr; linarith
    _ = _ := by ring

/-- **The risk of one coefficient**, for every mean count x. -/
theorem node_risk_all (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (hθ : 0 < θ)
    (hx : x = n * ν.real A + n * ν.real B) (hm : m = n * ν.real A - n * ν.real B) :
    ∫ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ∂sampleLaw n ν ≤ 8 * (price θ x * x) ∧
    ∫ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ∂sampleLaw n ν ≤
      4096 * (m^2 + x * min 1 x * Real.exp (-price θ x/64)) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hE0 := Real.exp_pos (-price θ x/64)
  obtain ⟨h1, h2⟩ := node_risk (n := n) (ν := ν) hA hB hd hθ hx hm
  refine ⟨h1, ?_⟩
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, mul_one]
    have : 0 ≤ x * Real.exp (-price θ x/64) := by positivity
    linarith [sq_nonneg m]
  rw [min_eq_right h]
  have bU := bd_used (n := n) (θ := θ) hA hB
  have hp : ∀ X : Fin n → ℝ, (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2 ≤
      2 * used θ (hits X A + hits X B) (hits X A - hits X B) ^ 2 + 2 * m^2 := fun X => by
    nlinarith [sq_nonneg (used θ (hits X A + hits X B) (hits X A - hits X B) + m)]
  refine (integral_mono ((bU.sub (.const m)).sq.integrable _) (((bU.sq.smul 2).add (.const (2*m^2))).integrable _) hp).trans ?_
  rw [integral_add ((bU.sq.smul 2).integrable _) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have := kept_small (n := n) (ν := ν) hA hB hd hθ hx h
  nlinarith [sq_nonneg m]

end NoLog
