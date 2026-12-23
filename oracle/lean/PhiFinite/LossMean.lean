module

public import PhiFinite.LossSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Alternating sums and the constant γ₂

For (4.2) of `oracle/notes/phi-law-finite.md`. The k-th term of the alternating sum (4.1) is the
mean of the positive part of a normal variable with mean m and standard deviation v_k. Its
difference from the value for m = 0 is monotone in v_k and at most |m|, already for every value of
the normal variable. So it changes the alternating sum by at most 2|m| (`alt_posMean`). What remains
is the alternating sum of the v_k. For the free walk v_k = 1/√k, and the limit is `gammaTwo`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ### Alternating sums -/

theorem alt_nonneg {c : ℕ → ℝ} (hc : Antitone c) (h0 : ∀ k, 0 ≤ c k) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, (-1)^k * c k ∧ ∑ k ∈ Finset.range n, (-1)^k * c k ≤ c 0 := by
  induction n generalizing c with
  | zero => simpa using h0 0
  | succ n ih =>
    have h1 := ih (c := fun k => c (k+1)) (fun a b h => hc (by omega)) fun k => h0 _
    have h2 : ∑ k ∈ Finset.range (n+1), (-1)^k * c k =
        c 0 - ∑ k ∈ Finset.range n, (-1)^k * c (k+1) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2]
    have h3 := hc (Nat.zero_le 1)
    simp only [zero_add] at h1
    constructor <;> linarith [h1.1, h1.2]

/-- The alternating sum of a monotone bounded sequence. -/
theorem alt_bdd {b : ℕ → ℝ} (hb : Monotone b ∨ Antitone b) {B : ℝ} (hB : ∀ k, |b k| ≤ B) (n : ℕ) :
    |∑ k ∈ Finset.range n, (-1)^k * b k| ≤ 2*B := by
  wlog h : Antitone b generalizing b
  · have h1 := this (b := fun k => -b k) (.inr fun i j hij => neg_le_neg ((hb.resolve_right h) hij))
      (fun k => by rw [abs_neg]; exact hB k) fun i j hij => neg_le_neg ((hb.resolve_right h) hij)
    simpa only [mul_neg, Finset.sum_neg_distrib, abs_neg] using h1
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have h1 := alt_nonneg (c := fun k => b k + B) (fun i j hij => by linarith [h hij])
      (fun k => by linarith [(abs_le.mp (hB k)).1]) n
    have h2 := alt_nonneg (c := fun _ => B) antitone_const (fun _ => hB0) n
    simp only [mul_add, Finset.sum_add_distrib] at h1
    have h3 := (abs_le.mp (hB 0)).2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The limit of an alternating sum, with the error. -/
theorem alt_error {c : ℕ → ℝ} (hc : Antitone c) (h0 : ∀ k, 0 ≤ c k) {l : ℝ}
    (hl : Tendsto (fun n => ∑ k ∈ Finset.range n, (-1)^k * c k) atTop (𝓝 l)) (n : ℕ) :
    |∑ k ∈ Finset.range n, (-1)^k * c k - l| ≤ c n := by
  have h1 (m : ℕ) : |∑ k ∈ Finset.range n, (-1)^k * c k -
      ∑ k ∈ Finset.range (n+m), (-1)^k * c k| ≤ c n := by
    have h2 := alt_nonneg (c := fun k => c (n+k)) (fun i j hij => hc (by omega)) (fun k => h0 _) m
    rw [Finset.sum_range_add, sub_add_cancel_left, abs_neg]
    have h3 : ∑ k ∈ Finset.range m, (-1:ℝ)^(n+k) * c (n+k) =
        (-1)^n * ∑ k ∈ Finset.range m, (-1)^k * c (n+k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    rw [h3, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h2.1]
    exact h2.2
  have h4 : Tendsto (fun m => ∑ k ∈ Finset.range (n+m), (-1)^k * c k) atTop (𝓝 l) :=
    hl.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)
  exact le_of_tendsto (h4.const_sub _).abs (Eventually.of_forall h1)

/-! ### The constant -/

/-- The mean of the positive part of a standard normal variable. -/
def halfMean : ℝ := (√(2*Real.pi))⁻¹

theorem halfMean_pos : 0 < halfMean := by unfold halfMean; positivity

theorem halfMean_le : halfMean ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))

theorem root_antitone : Antitone fun k : ℕ => 1/√((k:ℝ)+1) := fun i j hij => by
  have h2 : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by linarith))

theorem root_pair (j : ℕ) : 0 < 1/√(2*(j:ℝ)+1) - 1/√(2*(j:ℝ)+2) :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)))

/-- The pairs have a sum, and it is the limit of the alternating sum. -/
theorem root_sum : ∃ l, HasSum (fun j : ℕ => 1/√(2*(j:ℝ)+1) - 1/√(2*(j:ℝ)+2)) l ∧
    Tendsto (fun n => ∑ k ∈ Finset.range n, (-1)^k * (1/√((k:ℝ)+1))) atTop (𝓝 l) := by
  have h0 : Tendsto (fun k : ℕ => 1/√((k:ℝ)+1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  obtain ⟨l, hl⟩ := root_antitone.tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨l, (hasSum_iff_tendsto_nat_of_nonneg (fun j => (root_pair j).le) l).mpr ?_, hl⟩
  refine (hl.comp (tendsto_atTop_mono (fun m => (by omega : m ≤ 2*m)) tendsto_id)).congr
    fun m => ?_
  simp only [Function.comp]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, pow_succ, pow_mul]
    push_cast
    rw [show (2*(m:ℝ)+1+1) = 2*m+2 by ring]
    norm_num; ring

theorem gammaTwo_eq (l : ℝ) (hl : HasSum (fun j : ℕ => 1/√(2*(j:ℝ)+1) - 1/√(2*(j:ℝ)+2)) l) :
    gammaTwo = halfMean*l := by
  rw [gammaTwo, hl.tsum_eq, halfMean]; ring

/-- The alternating sum tends to γ₂, with the error. -/
theorem gammaTwo_error (n : ℕ) : |halfMean * ∑ k ∈ Finset.range n, (-1)^k * (1/√((k:ℝ)+1)) -
    gammaTwo| ≤ halfMean/√((n:ℝ)+1) := by
  obtain ⟨l, h1, h2⟩ := root_sum
  rw [gammaTwo_eq l h1, ← mul_sub, abs_mul, abs_of_pos halfMean_pos, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (alt_error root_antitone (fun k => by positivity) h2 n) halfMean_pos.le

theorem gammaTwo_tendsto : Tendsto
    (fun n : ℕ => (∑ k ∈ Finset.range n, (-1:ℝ)^k / √(k+1)) / √(2 * Real.pi)) atTop
      (𝓝 gammaTwo) := by
  obtain ⟨l, h1, h2⟩ := root_sum
  rw [gammaTwo_eq l h1]
  refine (h2.const_mul halfMean).congr fun n => ?_
  simp only [mul_one_div]
  rw [halfMean, div_eq_inv_mul]

theorem gammaTwo_pos : 0 < gammaTwo := by
  obtain ⟨l, h1, -⟩ := root_sum
  rw [gammaTwo_eq l h1]
  refine mul_pos halfMean_pos ?_
  rw [← h1.tsum_eq]
  exact h1.summable.tsum_pos (fun j => (root_pair j).le) 0 (root_pair 0)

theorem gammaTwo_le : gammaTwo ≤ 1 := by
  have h := gammaTwo_error 0
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_sub, abs_neg, zero_add,
    Nat.cast_zero, Real.sqrt_one, div_one] at h
  exact (le_abs_self _).trans (h.trans halfMean_le)

/-! ### Positive parts of normal variables -/

/-- The mean of the positive part of a normal variable with mean m and standard deviation v. -/
def posMean (m v : ℝ) : ℝ := ∫ y, max 0 (m + v*y) ∂gaussianReal 0 1

theorem pos_int (m v : ℝ) : Integrable (fun y => max 0 (m + v*y)) (gaussianReal 0 1) := by
  have h : Integrable (fun y : ℝ => y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 := (integrable_const m).add (h.const_mul v)
  exact (integrable_const (0:ℝ)).sup h1

theorem posMean_zero {v : ℝ} (hv : 0 ≤ v) : posMean 0 v = v*halfMean := by
  have h1 (y : ℝ) : max 0 (0 + v*y) = v*max 0 y := by
    rw [zero_add, mul_max_of_nonneg _ _ hv, mul_zero]
  simp only [posMean, h1]
  rw [integral_const_mul]
  congr 1
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h2 (y : ℝ) : gaussianPDFReal 0 1 y • max 0 y =
      (Ioi (0:ℝ)).indicator (fun y => halfMean*(y*Real.exp (-(1/2)*y^2))) y := by
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi 0 from hy), max_eq_right hy.le, gaussianPDFReal, halfMean]
      simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
      rw [show -y^2/2 = -(1/2)*y^2 by ring]; ring
    · rw [indicator_of_notMem (show y ∉ Ioi 0 from hy), max_eq_left (not_lt.mp hy), smul_zero]
  simp only [h2]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  have h3 := integral_mul_cexp_neg_mul_sq (b := (1/2 : ℂ)) (by norm_num)
  have h4 : ∫ r in Ioi (0:ℝ), r*Real.exp (-(1/2)*r^2) = 1 := by
    have : ((∫ r in Ioi (0:ℝ), r*Real.exp (-(1/2)*r^2) : ℝ) : ℂ) = 1 := by
      rw [← integral_complex_ofReal]
      convert h3 using 1
      · refine integral_congr_ae (ae_of_all _ fun r => ?_); push_cast; rfl
      · norm_num
    exact_mod_cast this
  rw [h4, mul_one]

/-- For every value of the variable the effect of the mean is monotone in the deviation. -/
theorem shift_anti (m y : ℝ) {v v' : ℝ} (hv : 0 ≤ v) (h : v ≤ v') :
    max 0 (m + v'*y) - max 0 (0 + v'*y) ≤ max 0 (m + v*y) - max 0 (0 + v*y) := by
  have hv' := hv.trans h
  rcases le_total 0 y with hy | hy
  · have h1 : v*y ≤ v'*y := mul_le_mul_of_nonneg_right h hy
    have h2 := mul_nonneg hv hy
    rw [max_eq_right (a := (0:ℝ)) (b := 0+v'*y) (by linarith),
      max_eq_right (a := (0:ℝ)) (b := 0+v*y) (by linarith)]
    rcases max_cases 0 (m+v'*y) with h3 | h3 <;> rcases max_cases 0 (m+v*y) with h4 | h4 <;>
      linarith [h3.1, h3.2, h4.1, h4.2]
  · have h1 : v'*y ≤ v*y := mul_le_mul_of_nonpos_right h hy
    have h2 := mul_nonpos_of_nonneg_of_nonpos hv hy
    rw [max_eq_left (a := (0:ℝ)) (b := 0+v'*y) (by linarith),
      max_eq_left (a := (0:ℝ)) (b := 0+v*y) (by linarith)]
    have := max_le_max (le_refl (0:ℝ)) (add_le_add_right h1 m)
    linarith

theorem shift_abs (m z : ℝ) : |max 0 (m + z) - max 0 (0 + z)| ≤ |m| := by
  have h := abs_max_sub_max_le_max 0 (m+z) 0 (0+z)
  rw [zero_add]
  rwa [sub_zero, abs_zero, zero_add, add_sub_cancel_right, max_eq_right (abs_nonneg m)] at h

theorem posMean_shift (m : ℝ) {v v' : ℝ} (hv : 0 ≤ v) (h : v ≤ v') :
    posMean m v' - posMean 0 v' ≤ posMean m v - posMean 0 v := by
  unfold posMean
  rw [← integral_sub (pos_int _ _) (pos_int _ _), ← integral_sub (pos_int _ _) (pos_int _ _)]
  exact integral_mono ((pos_int _ _).sub (pos_int _ _)) ((pos_int _ _).sub (pos_int _ _))
    fun y => shift_anti m y hv h

theorem posMean_abs (m v : ℝ) : |posMean m v - posMean 0 v| ≤ |m| := by
  unfold posMean
  rw [← integral_sub (pos_int _ _) (pos_int _ _)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((pos_int _ _).sub (pos_int _ _)).abs (integrable_const |m|)
    fun y => shift_abs m (v*y)).trans_eq (by simp)

/-- The mean m changes the alternating sum by at most 2|m|. -/
theorem alt_posMean (m : ℝ) {v : ℕ → ℝ} (hv : Antitone v) (h0 : ∀ k, 0 ≤ v k) (n : ℕ) :
    |∑ k ∈ Finset.range n, (-1)^k * posMean m (v k) -
      halfMean * ∑ k ∈ Finset.range n, (-1)^k * v k| ≤ 2*|m| := by
  have h := alt_bdd (b := fun k => posMean m (v k) - posMean 0 (v k)) (B := |m|)
    (.inl fun i j hij => posMean_shift m (h0 j) (hv hij)) (fun k => posMean_abs m (v k)) n
  have e : ∑ k ∈ Finset.range n, (-1)^k * (posMean m (v k) - posMean 0 (v k)) =
      ∑ k ∈ Finset.range n, (-1)^k * posMean m (v k) -
        halfMean * ∑ k ∈ Finset.range n, (-1)^k * v k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [posMean_zero (h0 k)]; ring
  rwa [e] at h

end OracleCount.PhiFinite
