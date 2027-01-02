import NoLog.Small

/-! # The noise of a cut, beyond a share of its price

N is the number of observations in an interval where x are expected, D the difference of the two halves, and m its mean. The
part of (D - m)² above 2 t N has a mean with the two bounds of `node_risk_all`, so it can be added over all intervals,
whatever tree is cut. The mean of t N is at most 3 t x if x ≥ 1. -/

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace NoLog
open OracleCount SampleTree
open TailCounts (hits)

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {A B : Set ℝ} {θ x m N D : ℝ}

/-- The noise beyond a share of the price. -/
def excess (θ m N D : ℝ) : ℝ := max ((D - m)^2 - 2 * (price θ N * N)) 0

lemma excess_le_sq (hN : 0 ≤ N) : excess θ m N D ≤ (D - m)^2 :=
  max_le (by have := mul_nonneg ((by norm_num : (0:ℝ) ≤ 192).trans (price_ge θ N)) hN; linarith) (sq_nonneg _)

/-- It is paid by the signal and the coefficient that `noLog` keeps by mistake. -/
lemma excess_le_used (hN : 0 ≤ N) : excess θ m N D ≤ 6 * m^2 + 4 * (used θ N D - m)^2 := by
  refine max_le ?_ (by positivity)
  have h0 := mul_nonneg ((by norm_num : (0:ℝ) ≤ 192).trans (price_ge θ N)) hN
  unfold used; split_ifs with h
  · nlinarith [sq_nonneg (D - m)]
  · nlinarith [sq_nonneg (D + m)]

lemma bd_fee (hA : MeasurableSet A) (hB : MeasurableSet B) (hθ : 0 < θ) :
    Bd fun X : Fin n → ℝ => price θ (hits X A + hits X B) * (hits X A + hits X B) := by
  have bN := (bd_hits (n := n) hA).add (bd_hits (n := n) hB)
  obtain ⟨m1, C, hC⟩ := bN
  have h0 : ∀ X : Fin n → ℝ, 0 ≤ hits X A + hits X B := fun X => add_nonneg (hits_nonneg X A) (hits_nonneg X B)
  refine Bd.mul ⟨(measurable_price θ).comp m1, price θ C, fun X => ?_⟩ ⟨m1, C, hC⟩
  rw [abs_of_nonneg (by linarith [price_ge θ (hits X A + hits X B)])]
  exact price_mono hθ (h0 X) ((le_abs_self _).trans (hC X))

lemma bd_excess (hA : MeasurableSet A) (hB : MeasurableSet B) (hθ : 0 < θ) (m : ℝ) :
    Bd fun X : Fin n → ℝ => excess θ m (hits X A + hits X B) (hits X A - hits X B) := by
  have bD := ((bd_hits (n := n) hA).sub (bd_hits (n := n) hB)).sub (.const m)
  obtain ⟨m1, C, hC⟩ := bD.sq
  refine ⟨((m1.sub ((bd_fee hA hB hθ).smul 2).1).max measurable_const), C, fun X => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact (excess_le_sq (add_nonneg (hits_nonneg X A) (hits_nonneg X B))).trans ((le_abs_self _).trans (hC X))

/-- The variance of the difference. -/
lemma diff_var (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (hx : x = n * ν.real A + n * ν.real B) (hm : m = n * ν.real A - n * ν.real B) :
    ∫ X : Fin n → ℝ, (hits X A - hits X B - m)^2 ∂sampleLaw n ν ≤ x := by
  have := two_var (n := n) (ν := ν) hA hB hd (c := -1) (by norm_num)
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  rwa [← hx, ← hm] at this

theorem excess_mean (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (hθ : 0 < θ)
    (hx : x = n * ν.real A + n * ν.real B) (hm : m = n * ν.real A - n * ν.real B) :
    ∫ X : Fin n → ℝ, excess θ m (hits X A + hits X B) (hits X A - hits X B) ∂sampleLaw n ν ≤ x ∧
    ∫ X : Fin n → ℝ, excess θ m (hits X A + hits X B) (hits X A - hits X B) ∂sampleLaw n ν ≤
      16390 * (m^2 + x * min 1 x * Real.exp (-price θ x/64)) := by
  have bD := ((bd_hits (n := n) hA).sub (bd_hits (n := n) hB)).sub (.const m)
  have bU := (bd_used (n := n) (θ := θ) hA hB).sub (.const m)
  have bX := bd_excess (n := n) hA hB hθ m
  constructor
  · exact (integral_mono (bX.integrable _) (bD.sq.integrable _) fun X =>
      excess_le_sq (add_nonneg (hits_nonneg X A) (hits_nonneg X B))).trans (diff_var hA hB hd hx hm)
  · have h1 : ∫ X : Fin n → ℝ, excess θ m (hits X A + hits X B) (hits X A - hits X B) ∂sampleLaw n ν ≤
        ∫ X : Fin n → ℝ, (6 * m^2 + 4 * (used θ (hits X A + hits X B) (hits X A - hits X B) - m)^2) ∂sampleLaw n ν :=
      integral_mono (bX.integrable _) (((Bd.const (6*m^2)).add (bU.sq.smul 4)).integrable _) fun X =>
        excess_le_used (add_nonneg (hits_nonneg X A) (hits_nonneg X B))
    rw [integral_add (integrable_const _) ((bU.sq.smul 4).integrable _), integral_const_mul 4] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h2 := (node_risk_all (n := n) (ν := ν) hA hB hd hθ hx hm).2
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have h3 : 0 ≤ x * min 1 x * Real.exp (-price θ x/64) := by
      have : 0 ≤ min 1 x := le_min zero_le_one hx0
      positivity
    linarith

/-- The mean price of an interval with a mean count of at least 1. -/
theorem fee_mean (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (hθ : 0 < θ)
    (hx : x = n * ν.real A + n * ν.real B) (h1 : 1 ≤ x) :
    ∫ X : Fin n → ℝ, price θ (hits X A + hits X B) * (hits X A + hits X B) ∂sampleLaw n ν ≤ 3 * (price θ x * x) := by
  have bA := bd_hits (n := n) hA; have bB := bd_hits (n := n) hB
  have bN := bA.add bB
  have x0 : 0 < x := by linarith
  have t0 := price_ge θ x
  have hmean : ∫ X : Fin n → ℝ, (hits X A + hits X B) ∂sampleLaw n ν = x := by
    rw [integral_add (bA.integrable _) (bB.integrable _), integral_hits ν hA, integral_hits ν hB, hx]
  refine (integral_mono ((bd_fee hA hB hθ).integrable _) (((bN.smul (price θ x)).add (bN.sq.smul (192/x))).integrable _)
    fun X => ?_).trans ?_
  · have := price_grow hθ x0 (add_nonneg (hits_nonneg X A) (hits_nonneg X B))
    change price θ (hits X A + hits X B) * (hits X A + hits X B) ≤
      price θ x * (hits X A + hits X B) + 192/x * (hits X A + hits X B)^2
    calc _ = (hits X A + hits X B) * price θ (hits X A + hits X B) := mul_comm _ _
      _ ≤ _ := this
      _ = _ := by ring
  · rw [integral_add ((bN.smul _).integrable _) ((bN.sq.smul _).integrable _), integral_const_mul, integral_const_mul, hmean]
    have a1 : 192/x * ∫ X : Fin n → ℝ, (hits X A + hits X B)^2 ∂sampleLaw n ν ≤ 192/x * (x + x^2) := by
      gcongr; exact two_sq hA hB hd hx
    have a2 : 192/x * (x + x^2) = 192 * (1+x) := by field_simp
    nlinarith

end NoLog
