module

public import MenuSharp.Argmax
import Mathlib.Tactic

/-! # The chance to stay nonnegative has the order 1/√n

The upper bound is `stay_any`. The lower bound follows from it, since the chances of the places of
the highest point add up to 1 (`peak_total`). So the chance from x is at most K(1+x) times the one
from 0 (`ratio_le`), and moments of the first J positions are bounded for all longer walks
(`cmean_bound`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

theorem endFn_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : ℕ) (x : ℝ), 0 ≤ x →
    endFn i 1 x ≤ ENNReal.ofReal (K*(1+x)/√((i:ℝ)+1)) := by
  obtain ⟨K, hK, h⟩ := stay_any
  refine ⟨K, hK, fun i x hx => ?_⟩
  have h1 := h i 0 x hx
  rw [abs_zero, zero_add, mul_one_div] at h1
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h1)
  rw [ofReal_measureReal, ← lintegral_indicator_one (Up_meas _ _ _)]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [Pi.one_apply, mul_one]
  by_cases hz : Abv i (pos x z)
  · have : z ∈ Up 0 x i := mem_Up.2 fun j _ hj => by
      have : PhiFinite.drift 0 z j = MeshExcess.psum z j := by simp [PhiFinite.drift]
      rw [this]; exact hz j hj
    rw [ab_of hz, indicator_of_mem this]; rfl
  · rw [ab_not hz]; exact bot_le

theorem sum_root (m : ℕ) : ∑ j ∈ Finset.range m, 1/√((j:ℝ)+1) ≤ 2*√m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((m:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have h2 : √(m:ℝ) ≤ √((m:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have h3 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)
    have h4 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (m:ℝ)+1)
    have h5 : 1/√((m:ℝ)+1) ≤ 2*(√((m:ℝ)+1) - √m) := by
      rw [div_le_iff₀ h1]; nlinarith [Real.sqrt_nonneg (m:ℝ)]
    push_cast
    linarith

/-- The chance to stay nonnegative, as a real number. -/
def upR (n : ℕ) : ℝ := (up n).toReal

theorem upR_pos (n : ℕ) : 0 < upR n := ENNReal.toReal_pos (up_ne n) (up_top n)
theorem upR_of (n : ℕ) : ENNReal.ofReal (upR n) = up n := ENNReal.ofReal_toReal (up_top n)
theorem upR_anti : Antitone upR := fun _ _ h => ENNReal.toReal_mono (up_top _) (up_anti h)
theorem upR_le_one (n : ℕ) : upR n ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
  (by rw [ENNReal.ofReal_one]; exact up_le_one n)

theorem upR_total (n : ℕ) : ∑ j ∈ Finset.range (n+1), upR j * upR (n-j) = 1 := by
  have h := congrArg ENNReal.toReal (peak_total n)
  rw [ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top (up_top _) (up_top _)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_one] at h
  exact h

theorem upR_upper : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, upR n ≤ K/√((n:ℝ)+1) := by
  obtain ⟨K, hK, h⟩ := endFn_le
  refine ⟨K, hK, fun n => ?_⟩
  have h1 := h n 0 le_rfl
  rw [add_zero, mul_one] at h1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

theorem upR_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c/√((n:ℝ)+1) ≤ upR n := by
  obtain ⟨K, hK, h⟩ := upR_upper
  refine ⟨1/(8*K), by positivity, fun m => ?_⟩
  have h1 := upR_total (2*m)
  have h2 (j : ℕ) (hj : j ≤ 2*m) : upR j * upR (2*m-j) ≤ upR m * (upR j + upR (2*m-j)) := by
    have p1 := upR_pos j; have p2 := upR_pos (2*m-j); have p3 := upR_pos m
    rcases le_total m j with h3 | h3
    · have := upR_anti h3
      nlinarith
    · have := upR_anti (show m ≤ 2*m-j by omega)
      nlinarith
  have h3 : ∑ j ∈ Finset.range (2*m+1), upR j ≤ K*(2*√((2*m+1 : ℕ):ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_root (2*m+1)) (by linarith))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (h j).trans_eq (by ring)
  have h4 : ∑ j ∈ Finset.range (2*m+1), upR (2*m-j) = ∑ j ∈ Finset.range (2*m+1), upR j :=
    Finset.sum_range_reflect upR (2*m+1)
  have h5 : 1 ≤ upR m * (4*K*√((2*m+1 : ℕ):ℝ)) := by
    rw [← h1]
    calc _ ≤ ∑ j ∈ Finset.range (2*m+1), upR m * (upR j + upR (2*m-j)) :=
          Finset.sum_le_sum fun j hj => h2 j (by have := Finset.mem_range.1 hj; omega)
      _ = upR m * (2 * ∑ j ∈ Finset.range (2*m+1), upR j) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, h4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (upR_pos m).le
  have h6 : √((2*m+1 : ℕ):ℝ) ≤ 2*√((m:ℝ)+1) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    push_cast; linarith
  have h7 : 0 < √((m:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hK0 : 0 < K := by linarith
  rw [div_div, div_le_iff₀ (by positivity)]
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (upR_pos m).le)
  nlinarith

/-- **The start at x.** It helps by at most a factor K(1+x). -/
theorem ratio_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : ℕ) (x : ℝ), 0 ≤ x →
    ratio i x ≤ ENNReal.ofReal (K*(1+x)) := by
  obtain ⟨K, hK, h⟩ := endFn_le
  obtain ⟨c, hc, h'⟩ := upR_lower
  refine ⟨max 1 (K/c), le_max_left _ _, fun i x hx => ?_⟩
  have h0 : 0 < √((i:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  refine ENNReal.div_le_of_le_mul ?_
  rw [← upR_of, ← ENNReal.ofReal_mul (by positivity)]
  refine (h i x hx).trans (ENNReal.ofReal_le_ofReal ?_)
  calc K*(1+x)/√((i:ℝ)+1) = K/c*(1+x)*(c/√((i:ℝ)+1)) := by field_simp
    _ ≤ max 1 (K/c)*(1+x)*upR i := by
      gcongr
      · exact le_max_right _ _
      · exact h' i

/-- **Moments of the first J positions**, for all longer walks. -/
theorem cmean_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (J a : ℕ), J ≤ a → ∀ Φ : (ℕ → ℝ) → ℝ≥0∞, Measurable Φ →
    Upto' J Φ → cmean a Φ ≤ (up J)⁻¹ *
      ∫⁻ z, ENNReal.ofReal (K*(1+|pos 0 z J|)) * Φ (pos 0 z) ∂gaussLaw := by
  obtain ⟨K, hK, h⟩ := ratio_le
  refine ⟨K, hK, fun J a ha Φ hΦ hu => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  set I := ∫⁻ z, ENNReal.ofReal (K*(1+|pos 0 z J|)) * Φ (pos 0 z) ∂gaussLaw
  have h1 : num (J+i) Φ ≤ up i * I := by
    rw [num_ratio J i hΦ hu]
    refine mul_le_mul' le_rfl (lintegral_mono fun z => ?_)
    by_cases hz : Abv J (pos 0 z)
    · have h0 := hz J le_rfl
      rw [ab_of hz, one_mul]
      dsimp only
      gcongr
      rw [abs_of_nonneg h0]; exact h i _ h0
    · rw [ab_not hz]; simp
  -- the chance of J+i steps is at least the product
  have h2 : up i * up J ≤ up (J+i) := by
    have h3 := num_ratio J i (Φ := 1) measurable_one (fun _ _ _ => rfl)
    simp only [num, Pi.one_apply, mul_one] at h3
    rw [up_eq (J+i), h3, up_eq J]
    refine mul_le_mul' le_rfl (lintegral_mono fun z => ?_)
    by_cases hz : Abv J (pos 0 z)
    · have h4 := ratio_mono (hz J le_rfl) (Nat.zero_le i)
      have h5 : ratio 0 (pos 0 z J) = 1 := by
        have h6 (x : ℝ) (hx : 0 ≤ x) : endFn 0 1 x = 1 := by
          have : ∀ g : ℕ → ℝ, ab 0 (pos x g) = 1 := fun g => ab_of fun j hj => by
            obtain rfl : j = 0 := by omega
            simpa [pos, MeshExcess.psum] using hx
          simp [endFn, this]
        rw [ratio, h6 _ (hz J le_rfl), up, h6 0 le_rfl, ENNReal.div_self one_ne_zero ENNReal.one_ne_top]
      simp only [h5] at h4
      exact le_mul_of_one_le_right' h4
    · rw [ab_not hz]; simp
  calc cmean (J+i) Φ ≤ up i * I / (up i * up J) := ENNReal.div_le_div h1 h2
    _ = I / up J := ENNReal.mul_div_mul_left _ _ (up_ne i) (up_top i)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

end OracleCount.MenuSharp
