module

public import FrequencyRule.Long
public import FrequencyRule.Errors

/-! # The penalized histogram without a bound on the bins

`free_compare`: for one sample, the loss of a minimizer over all partitions against the loss of any
histogram with short bins. `free_mean`: the error has a small mean when the mean of m/n^{1/3} and
the scaled risk of the cosine series are small. `free_fits`: the resulting bound on the risk. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {Λ τ κ s : ℝ}

/-- B minimizes the criterion up to τ over **all** partitions of [0,1]. -/
def FreeFit {n : ℕ} (X : Fin n → ℝ) (m : ℕ) (Λ τ : ℝ) (B : Bins) : Prop :=
  FreePartition B ∧ ∀ C, FreePartition C → penCrit X m Λ B ≤ penCrit X m Λ C + τ

/-- The error of `free_compare` that is multiplied by Λ². The bins of length above 2^J ε are cut
into pieces of length about 2^i ε. -/
def freeErr (f : ℝ → ℝ) (X : Fin n → ℝ) (ε : ℝ) (i J m : ℕ) (τ κ : ℝ) (V : ℕ → ℝ) : ℝ :=
  2 * lowErr f X m (2 ^ J * ε) (V J) + 2 * τ + 8 / (2 ^ i * ε) ^ 2 * V i +
    400 * (2 ^ i * ε) ^ 2 * κ

private theorem free_arith {S E Q x c d b : ℝ} (hΛ : 8 ≤ Λ) (hs : 0 < s) (hs1 : s ≤ 1/4)
    (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hE0 : 0 ≤ E) (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hES : 2 * E + 2 * τ ≤ S) (g1 : d ≤ 2 * τ + 8 * Λ ^ 2 * S)
    (k : x ≤ (1 + 4 * (s + 2/Λ)) * c + 6 / s * E + 4 * (1/Λ * Q) + 2 * (τ / Λ + 4 * Λ * S))
    (t2 : b ≤ (1 + s) * x + (1 + 1/s) * d) :
    b ≤ (1 + 7 * s + 8 / Λ) * c + 8 / Λ * Q + 40 * Λ ^ 2 / s * S := by
  have hΛ0 : 0 < Λ := by linarith
  have hδ : 2 / Λ ≤ 1/4 := by rw [div_le_div_iff₀ hΛ0 (by norm_num)]; linarith
  have u : 4 ≤ 1/s := by rw [le_div_iff₀ hs]; linarith
  have uL : 1/Λ ≤ 1 := (div_le_one hΛ0).mpr (by linarith)
  have e6 : 6 / s * E = 6 * (1/s * E) := by ring
  have p1 : 1/s * E ≤ 1/s * (S/2) := by gcongr; linarith
  have p2 : τ / Λ ≤ S/2 := (div_le_self hτ (by linarith)).trans (by linarith)
  have p3 : Λ * S ≤ Λ ^ 2 * S := by nlinarith
  have p4 : S ≤ Λ ^ 2 * S := by nlinarith
  have p5 : 4 * (Λ ^ 2 * S) ≤ 1/s * (Λ ^ 2 * S) := by gcongr
  have p6 : 1/s * S ≤ 1/s * (Λ ^ 2 * S) := by gcongr
  have q1 : x ≤ (1 + 4 * (s + 2/Λ)) * c + 4 * (1/Λ * Q) + 6 * (1/s * (Λ ^ 2 * S)) := by
    rw [e6] at k; linarith
  have q2 : (1 + 1/s) * d ≤ 16 * (1/s * (Λ ^ 2 * S)) := by
    have h1 : (1 + 1/s) * d ≤ 5/4 * (1/s) * d := by gcongr; linarith
    have h2 : 5/4 * (1/s) * d ≤ 5/4 * (1/s) * (S + 8 * (Λ ^ 2 * S)) := by gcongr; linarith
    linarith
  have q3 : (1 + s) * x ≤ (1 + s) * ((1 + 4 * (s + 2/Λ)) * c + 4 * (1/Λ * Q) +
      6 * (1/s * (Λ ^ 2 * S))) := by gcongr
  have r1 : (1 + s) * ((1 + 4 * (s + 2/Λ)) * c) ≤ (1 + 7 * s + 8/Λ) * c := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hc
    have : 8/Λ = 4 * (2/Λ) := by ring
    rw [this]
    nlinarith
  have r2 : (1 + s) * (4 * (1/Λ * Q)) ≤ 8 * (1/Λ * Q) := by
    have : 0 ≤ 1/Λ * Q := by positivity
    nlinarith
  have r3 : (1 + s) * (6 * (1/s * (Λ ^ 2 * S))) ≤ 12 * (1/s * (Λ ^ 2 * S)) := by
    have : 0 ≤ 1/s * (Λ ^ 2 * S) := by positivity
    nlinarith
  have r4 : 0 ≤ 1/s * (Λ ^ 2 * S) := by positivity
  have e1 : 8 / Λ * Q = 8 * (1/Λ * Q) := by ring
  have e2 : 40 * Λ ^ 2 / s * S = 40 * (1/s * (Λ ^ 2 * S)) := by ring
  rw [e1, e2]
  linarith

/-- **Comparison** of a fit over all partitions with any histogram with short bins. -/
theorem free_compare (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) {i J : ℕ} (hΛ : 8 ≤ Λ) (hiJ : 7000 * Λ ^ 2 * (2 ^ i) ^ 2 ≤ (2 ^ J) ^ 2)
    {D : ℕ → ℝ → ℝ} {V : ℕ → ℝ} (hD : ∀ j ≤ J, ErrBound f X (2 ^ j * ε) (D j))
    (hD2 : ∀ j ≤ J, MemLp (D j) 2 unitVol) (hV : ∀ j ≤ J, ∫ x in (0:ℝ)..1, D j x ^ 2 ≤ V j)
    {a : ℝ → ℝ} (hκ : ∀ A, Short (2 ^ J * ε) A →
      ∑ e ∈ A, ∫ x in e.1..e.2, (slopeF f x - a e.1) ^ 2 ≤ κ)
    (hs : 0 < s) (hs1 : s ≤ 1/4) (hτ : 0 ≤ τ) {m : ℕ} (hB : FreeFit X m Λ τ B)
    (hC : Short (2 ^ J * ε) C) :
    histLoss f X B ≤ (1 + 7 * s + 8 / Λ) * histLoss f X C + 8 / Λ * scoreErr f ε J κ V +
      40 * Λ ^ 2 / s * freeErr f X ε i J m τ κ V := by
  have hΛ0 : 0 < Λ := by linarith
  have hw : 0 < 2 ^ J * ε := by positivity
  have hv : 0 < 2 ^ i * ε := by positivity
  have hvw : 7000 * Λ ^ 2 * (2 ^ i * ε) ^ 2 ≤ (2 ^ J * ε) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hiJ (sq_nonneg ε)
    rw [mul_pow, mul_pow]; linarith
  have hiJ' : i ≤ J := by
    by_contra hc
    have h1 : (2:ℝ) ^ J ≤ 2 ^ i := pow_le_pow_right₀ one_le_two (not_le.mp hc).le
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 0 < ((2:ℝ) ^ i) ^ 2 := by positivity
    have h4 : (1:ℝ) ≤ Λ ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hvw' : 2 ^ i * ε ≤ 2 ^ J * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hiJ') hε.le
  have hA := cutLong_short hv hvw' hB.1
  have hlow := low_err h hn hX hA (hD J le_rfl) (hD2 J le_rfl) hw.le (hV J le_rfl) m
  obtain ⟨g1, g2⟩ := long_fit h hv (by linarith) hvw hw hB.1 (hD i hiJ') (hD2 i hiJ') (hV i hiJ')
    (hκ _ (cutLong_short hw le_rfl hB.1)) hlow hτ (hB.2 _ hA.1)
  change _ ≤ 2 * τ + 8 * Λ ^ 2 * freeErr f X ε i J m τ κ V at g1
  change _ ≤ _ + 4 * Λ ^ 2 * freeErr f X ε i J m τ κ V at g2
  have hE0 : 0 ≤ lowErr f X m (2 ^ J * ε) (V J) := (sqDist_nonneg _ _).trans hlow
  have hV0 (j : ℕ) (hj : j ≤ J) : 0 ≤ V j :=
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _).trans (hV j hj)
  have hκ0 : 0 ≤ κ := le_trans (Finset.sum_nonneg fun p hp =>
    intervalIntegral.integral_nonneg (hA.1.proper p hp).2.1.le fun _ _ => sq_nonneg _) (hκ _ hA)
  have hES : 2 * lowErr f X m (2 ^ J * ε) (V J) + 2 * τ ≤ freeErr f X ε i J m τ κ V := by
    have h1 : 0 ≤ 8 / (2 ^ i * ε) ^ 2 * V i := mul_nonneg (by positivity) (hV0 i hiJ')
    have h2 : 0 ≤ 400 * (2 ^ i * ε) ^ 2 * κ := by positivity
    rw [freeErr]; linarith
  have hQ : 0 ≤ scoreErr f ε J κ V := by
    have h1 : 0 ≤ ∫ x in (0:ℝ)..1, slopeF f x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ j ∈ Finset.range (J+1), V j / (2 ^ j * ε) ^ 2 := Finset.sum_nonneg fun j hj =>
      div_nonneg (hV0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (sq_nonneg _)
    rw [scoreErr]; positivity
  set S := freeErr f X ε i J m τ κ V
  set E := lowErr f X m (2 ^ J * ε) (V J)
  set Q := scoreErr f ε J κ V
  set A := cutLong (2 ^ J * ε) (2 ^ i * ε) B
  have hS : 0 ≤ S := by linarith
  have b1 := (abs_le.mp (score_free h hX hε hD hD2 hV hA (hκ _ hA))).1
  have b2 := (abs_le.mp (score_free h hX hε hD hD2 hV hC (hκ _ hC))).2
  have hfit : highEnergy m (histogram X A) + 1/Λ * score X A ≤
      highEnergy m (histogram X C) + 1/Λ * score X C + (τ / Λ + 4 * Λ * S) := by
    have k1 := hB.2 C hC.1
    have k2 := div_le_div_of_nonneg_right (g2.trans (add_le_add_left k1 _)) hΛ0.le
    have e (A : Bins) : highEnergy m (histogram X A) + 1/Λ * score X A = penCrit X m Λ A / Λ := by
      rw [penCrit_score]; field_simp; ring
    rw [e, e]
    refine k2.trans_eq ?_
    field_simp; ring
  have hδ : 2 / Λ ≤ 1/4 := by rw [div_le_div_iff₀ hΛ0 (by norm_num)]; linarith
  have k := compare_core (δ₀ := 2/Λ) h hn hX hw.le (hD J le_rfl) (hD2 J le_rfl) (hV J le_rfl)
    (by positivity : 0 ≤ 1/Λ) (by rw [one_div_mul_eq_div]) (by positivity) hs (by linarith)
    (by positivity) hQ hA hC hfit b1 b2
  -- From the cut histogram back to the fit.
  have hb := histLoss_nonneg f X B
  have ha := histLoss_nonneg f X A
  have hc := histLoss_nonneg f X C
  have hd : 0 ≤ cutDist X (2 ^ J * ε) (2 ^ i * ε) B := sqDist_nonneg _ _
  have t1 : √(histLoss f X B) ≤ √(histLoss f X A) + √(cutDist X (2 ^ J * ε) (2 ^ i * ε) B) := by
    have := sqrt_sqDist_tri (histogram_memLp X B) (histogram_memLp X A) (h1_memLp h)
    rw [sqDist_comm (histogram X B) (histogram X A)] at this
    rw [histLoss_eq_sqDist, histLoss_eq_sqDist, add_comm]; exact this
  have t2 := sq_up (Real.sqrt_nonneg _) hs t1
  rw [Real.sq_sqrt hb, Real.sq_sqrt ha, Real.sq_sqrt hd] at t2
  exact free_arith hΛ hs hs1 hS hτ hE0 hQ hc hd hES g1 k t2

end OracleCount.FrequencyRule
