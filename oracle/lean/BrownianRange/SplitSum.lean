module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The least value of a sum of a decreasing and an increasing convex sequence

`split_sum`: the least of a_j + b_j is at most a_N + b_m + Σ min(a_i - a_{i+1}, b_{i+1} - b_i).
`grid_sum` bounds the sum of min(x³/s³, y³/(1-s)³) over a grid by (3/2) xy(x+y). -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

theorem split_sum {a b : ℕ → ℝ} {m N : ℕ} (hmN : m ≤ N)
    (ha : ∀ i j, m ≤ i → i ≤ j → j < N → a j - a (j+1) ≤ a i - a (i+1))
    (hb : ∀ i j, m ≤ i → i ≤ j → j < N → b (i+1) - b i ≤ b (j+1) - b j) :
    ∃ j ∈ Finset.Icc m N, a j + b j ≤
      a N + b m + ∑ i ∈ Finset.Ico m N, min (a i - a (i+1)) (b (i+1) - b i) := by
  induction N, hmN using Nat.le_induction with
  | base => exact ⟨m, by simp, by simp⟩
  | succ N hmN ih =>
    obtain ⟨j, hj, h⟩ := ih (fun i j h1 h2 h3 => ha i j h1 h2 (h3.trans (Nat.lt_succ_self _)))
      (fun i j h1 h2 h3 => hb i j h1 h2 (h3.trans (Nat.lt_succ_self _)))
    rcases le_or_gt (a N - a (N+1)) (b (N+1) - b N) with h1 | h1
    · refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_Icc] at hj ⊢; omega
      · rw [Finset.sum_Ico_succ_top hmN, min_eq_left h1]; linarith
    · refine ⟨N+1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, ?_⟩
      have e : ∑ i ∈ Finset.Ico m (N+1), min (a i - a (i+1)) (b (i+1) - b i) =
          ∑ i ∈ Finset.Ico m (N+1), (b (i+1) - b i) := by
        refine Finset.sum_congr rfl fun i hi => min_eq_right ?_
        obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hi
        exact (hb i N h2 (by omega) (by omega)).trans (h1.le.trans (ha i N h2 (by omega) (by omega)))
      rw [e, Finset.sum_Ico_sub b (by omega)]; linarith

variable {x y : ℝ}

private def low3 (x y s : ℝ) : ℝ := min (x^3/s^3) (y^3/(1-s)^3)

private theorem int_right (y : ℝ) {a c : ℝ} (hac : a ≤ c) (hc : c < 1) :
    ∫ s in a..c, y^3/(1-s)^3 = y^3/2*(1/(1-c)^2) - y^3/2*(1/(1-a)^2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => y^3/2*(1/(1-s)^2)) (fun s hs => ?_) ?_
  · rw [uIcc_of_le hac] at hs
    have h : 1 - s ≠ 0 := by linarith [hs.2]
    have := ((((hasDerivAt_id s).const_sub 1).pow 2).inv (pow_ne_zero 2 h)).const_mul (y^3/2)
    simp only [one_div]
    refine this.congr_deriv ?_
    simp only [id]; field_simp; norm_num; ring
  · refine ContinuousOn.intervalIntegrable fun s hs => ?_
    rw [uIcc_of_le hac] at hs
    have h : (1 - s)^3 ≠ 0 := pow_ne_zero 3 (by linarith [hs.2])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h))

private theorem int_left (x : ℝ) {c b : ℝ} (hc : 0 < c) (hcb : c ≤ b) :
    ∫ s in c..b, x^3/s^3 = x^3/2*(1/c^2) - x^3/2*(1/b^2) := by
  have h := int_right x (a := 1-b) (c := 1-c) (by linarith) (by linarith)
  rw [← intervalIntegral.integral_comp_sub_left (fun s => x^3/(1-s)^3) 1] at h
  simpa using h

private theorem low3_cont (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    ContinuousOn (low3 x y) (uIcc a b) := by
  intro s hs
  rw [uIcc_of_le hab] at hs
  have h : (1 - s)^3 ≠ 0 := pow_ne_zero 3 (by linarith [hs.2])
  have h2 : s^3 ≠ 0 := pow_ne_zero 3 (by linarith [hs.1])
  refine ContinuousAt.continuousWithinAt ?_
  unfold low3
  have h3 : ContinuousAt (fun s => x^3/s^3) s := by fun_prop (disch := assumption)
  have h4 : ContinuousAt (fun s => y^3/(1-s)^3) s := by fun_prop (disch := assumption)
  exact ContinuousAt.comp₂ continuous_min.continuousAt h3 h4

private theorem int_low3 (hx : 0 < x) (hy : 0 < y) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ s in a..b, low3 x y s ≤ 3/2*(x*y*(x+y)) := by
  have hR {a c : ℝ} (h1 : 0 < a) (h : a ≤ c) (hc : c < 1) :
      ∫ s in a..c, low3 x y s ≤ y^3/2*(1/(1-c)^2 - 1) := by
    refine (intervalIntegral.integral_mono_on h ((low3_cont x y h1 hc h).intervalIntegrable)
      ?_ fun s _ => min_le_right _ _).trans ?_
    · refine ContinuousOn.intervalIntegrable fun s hs => ?_
      rw [uIcc_of_le h] at hs
      have h : (1 - s)^3 ≠ 0 := pow_ne_zero 3 (by linarith [hs.2])
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h))
    · rw [int_right y h hc]
      have : 1 ≤ 1/(1-a)^2 := by
        rw [le_div_iff₀ (pow_pos (by linarith) 2)]; nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ y^3/2 by positivity)
      linarith
  have hL {c b : ℝ} (hc : 0 < c) (h : c ≤ b) (h1 : b < 1) :
      ∫ s in c..b, low3 x y s ≤ x^3/2*(1/c^2 - 1) := by
    refine (intervalIntegral.integral_mono_on h ((low3_cont x y hc h1 h).intervalIntegrable)
      ?_ fun s _ => min_le_left _ _).trans ?_
    · refine ContinuousOn.intervalIntegrable fun s hs => ?_
      rw [uIcc_of_le h] at hs
      have h : s^3 ≠ 0 := pow_ne_zero 3 (by linarith [hs.1])
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h))
    · have hb0 := hc.trans_le h
      rw [int_left x hc h]
      have : 1 ≤ 1/b^2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ x^3/2 by positivity)
      linarith
  set e := x/(x+y) with he
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h1e : 1 - e = y/(x+y) := by rw [he]; field_simp; ring
  have hsum : y^3/2*(1/(1-e)^2 - 1) + x^3/2*(1/e^2-1) = 3/2*(x*y*(x+y)) := by
    rw [h1e, he]; field_simp; ring
  have p1 : 0 ≤ y^3/2*(1/(1-e)^2 - 1) := by
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    rw [le_div_iff₀ (pow_pos (by linarith) 2)]; nlinarith
  have p2 : 0 ≤ x^3/2*(1/e^2 - 1) := by
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [← hsum]
  rcases le_total e a with h | h
  · refine (hL ha hab hb).trans ?_
    have : x^3/2*(1/a^2 - 1) ≤ x^3/2*(1/e^2 - 1) := by gcongr
    linarith
  rcases le_total b e with h2 | h2
  · refine (hR ha hab hb).trans ?_
    have h3 : 0 < 1 - e := by linarith
    have : y^3/2*(1/(1-b)^2 - 1) ≤ y^3/2*(1/(1-e)^2 - 1) := by gcongr
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := e)
      ((low3_cont x y ha he1 h).intervalIntegrable) ((low3_cont x y he0 hb h2).intervalIntegrable)]
    exact add_le_add (hR ha h he1) (hL he0 h2 hb)

/-- The sum over the grid i/n, m ≤ i < N. -/
theorem grid_sum (hx : 0 < x) (hy : 0 < y) {m n N : ℕ} (hm : 0 < m) (hmN : m ≤ N) (hN : N + m ≤ n) :
    ∑ i ∈ Finset.Ico m N, 1/(n:ℝ) * min (x^3/((i:ℝ)/n)^3) (y^3/((n-i-1)/n)^3) ≤
      (1+1/(m:ℝ))^3 * (3/2*(x*y*(x+y))) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNn : (N:ℝ) + m ≤ n := by exact_mod_cast hN
  have hmN' : (m:ℝ) ≤ N := by exact_mod_cast hmN
  have hK : 0 ≤ (1+1/(m:ℝ))^3 := by positivity
  have hN1 : (N:ℝ)/n < 1 := by rw [div_lt_one hn0]; linarith
  have term (i : ℕ) (hi : i ∈ Finset.Ico m N) :
      1/(n:ℝ) * min (x^3/((i:ℝ)/n)^3) (y^3/((n-i-1)/n)^3) ≤
        (1+1/(m:ℝ))^3 * ∫ s in ((i:ℝ)/n)..(((i+1:ℕ):ℝ)/n), low3 x y s := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    have h1' : (m:ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i:ℝ) + 1 ≤ N := by exact_mod_cast h2
    have hi0 : (0:ℝ) < i := by linarith
    have hab : (i:ℝ)/n ≤ ((i+1:ℕ):ℝ)/n := by gcongr; omega
    have hb1 : ((i+1:ℕ):ℝ)/n < 1 := by rw [div_lt_one hn0]; push_cast; linarith
    rw [← intervalIntegral.integral_const_mul]
    have hlen : 1/(n:ℝ) = ((i+1:ℕ):ℝ)/n - (i:ℝ)/n := by push_cast; ring
    rw [hlen, ← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hab (by simp)
      ((low3_cont x y (by positivity) hb1 hab).intervalIntegrable.const_mul _) fun s hs => ?_
    have hs1 := hs.1
    have hs2 := hs.2
    push_cast at hs2
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
    rw [div_le_iff₀ hn0] at hs1
    rw [le_div_iff₀ hn0] at hs2
    have hs3 : 0 < 1 - s := by
      have : s*n < 1*n := by linarith
      linarith [lt_of_mul_lt_mul_right this hn0.le]
    have hi1 : (0:ℝ) < n - i - 1 := by linarith
    have b1 : s ≤ (1+1/(m:ℝ))*((i:ℝ)/n) := by
      rw [mul_div_assoc', le_div_iff₀ hn0]
      have : 1 ≤ 1/(m:ℝ)*i := by rw [one_div_mul_eq_div, le_div_iff₀ hm0]; linarith
      linarith
    have b2 : 1 - s ≤ (1+1/(m:ℝ))*((n-i-1)/n) := by
      rw [mul_div_assoc', le_div_iff₀ hn0]
      have : 1 ≤ 1/(m:ℝ)*(n-i-1) := by rw [one_div_mul_eq_div, le_div_iff₀ hm0]; linarith
      linarith
    unfold low3
    rw [mul_min_of_nonneg _ _ hK]
    refine min_le_min ?_ ?_
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc x^3*s^3 ≤ x^3*((1+1/(m:ℝ))*((i:ℝ)/n))^3 := by gcongr
        _ = _ := by ring
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc y^3*(1-s)^3 ≤ y^3*((1+1/(m:ℝ))*((n-i-1)/n))^3 := by gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hmN]
  · exact int_low3 hx hy (by positivity) (by gcongr) hN1
  · intro i hi
    have h1' : (m:ℝ) ≤ i := by exact_mod_cast hi.1
    have h2' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi.2
    have hi0 : (0:ℝ) < i := by linarith
    exact (low3_cont x y (by positivity) (by rw [div_lt_one hn0]; push_cast; linarith)
      (by gcongr; omega)).intervalIntegrable

end OracleCount.BrownianRange
