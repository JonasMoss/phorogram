module

public import TautString.Noise

/-! # Noise of uniform observations

The second moment of the largest error D in a window of length w, for uniform observations. It is at
most C w/n (`unit_second`), also for windows with less than one observation in the mean. On the
event D ≥ ε/2 it is much smaller for short windows (`unit_cut`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString GeneralPilot

/-- The uniform density on [0,1]. -/
def one (_ : ℝ) : ℝ := 1

theorem one_h1 : H1Density one := by
  obtain ⟨h1, h2⟩ := (h1_iff (f := one)).mpr ⟨fun _ => 0, by simp, by simp, fun x _ => by simp [one]⟩
  exact ⟨h1, h2, fun _ _ => zero_le_one, by simp [one]⟩

theorem prim_unit (x : ℝ) : prim one x = x := by simp [prim, one]

/-- The second moment of a count in a rare set. -/
theorem count_second {n : ℕ} {A : Set ℝ} (hA : MeasurableSet A)
    (h : n * (densLaw one).real A ≤ 2) :
    ∫⁻ X : Fin n → ℝ, ENNReal.ofReal ((cnt X A : ℝ)^2) ∂sampleLaw one n ≤
      ENNReal.ofReal (17 * (n * (densLaw one).real A)) := by
  have := one_h1.prob
  set P := n * (densLaw one).real A with hP
  have hP0 : 0 ≤ P := by positivity
  have h1 (X : Fin n → ℝ) : ENNReal.ofReal ((cnt X A : ℝ)^2) ≤
      ENNReal.ofReal (if 1 ≤ cnt X A then (cnt X A : ℝ)^1 else 0) +
      ENNReal.ofReal (if 2 ≤ cnt X A then (cnt X A : ℝ)^2 else 0) := by
    rw [← ENNReal.ofReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (show cnt X A = 0 ∨ cnt X A = 1 ∨ 2 ≤ cnt X A by omega) with h | h | h
    · simp [h]
    · simp [h]
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      have : (0:ℝ) ≤ (cnt X A : ℝ)^1 := by positivity
      linarith
  have hm : Measurable fun X : Fin n → ℝ =>
      ENNReal.ofReal (if 1 ≤ cnt X A then (cnt X A : ℝ)^1 else 0) := by
    classical
    have h2 : Measurable fun X : Fin n → ℝ => cnt X A := by
      have : (fun X : Fin n → ℝ => cnt X A) = fun X => ∑ i, if X i ∈ A then 1 else 0 := by
        funext X; rw [cnt, Finset.card_filter]
      rw [this]
      exact Finset.measurable_sum _ fun i _ =>
        Measurable.ite (measurable_pi_apply i hA) measurable_const measurable_const
    exact (measurable_from_top (f := fun k : ℕ =>
      ENNReal.ofReal (if 1 ≤ k then (k : ℝ)^1 else 0))).comp h2
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left hm]
  refine (add_le_add (count_moment (densLaw one) hA n 1) (count_moment (densLaw one) hA n 2)).trans ?_
  rw [← hP, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num [Nat.factorial]
  nlinarith

/-- **E D² ≤ C w/n**, for all windows. -/
theorem unit_second : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ w : ℝ, 0 < w → ∀ c ∈ Icc (0:ℝ) 1,
    ∫⁻ X : Fin n → ℝ, ENNReal.ofReal (dev one X w c ^ 2) ∂sampleLaw one n ≤
      ENNReal.ofReal (C * (w/n)) := by
  obtain ⟨M, hM0, hM⟩ := dev_moment one_h1
  refine ⟨M 2 + 76, by linarith [hM0 2], fun n hn w hw c hc => ?_⟩
  have := one_h1.prob
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases le_or_gt 1 (n*w) with h1 | h1
  · obtain ⟨h2, h3⟩ := hM n hn w h1 c hc 2
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun X => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
    rw [Real.sq_sqrt (by positivity)]
    gcongr; linarith
  · let p := max 0 (c-w)
    let q := min 1 (c+w)
    have hpc : p ≤ c := max_le hc.1 (by linarith)
    have hcq : c ≤ q := le_min hc.2 (by linarith)
    have hpq := hpc.trans hcq
    have hqp : q - p ≤ 2*w := by linarith [min_le_right 1 (c+w), le_max_right 0 (c-w)]
    have hp0 : 0 ≤ p := le_max_left _ _
    have hq1 : q ≤ 1 := min_le_left _ _
    have hP : (densLaw one).real (Icc p q) ≤ 2*w := by
      refine (densLaw_Icc_le one_h1 hp0 hpq hq1).trans ?_
      rw [prim_unit, prim_unit]; exact hqp
    have hP' : n * (densLaw one).real (Icc p q) ≤ 2*(n*w) := by
      calc _ ≤ n*(2*w) := by gcongr
        _ = _ := by ring
    have hd (X : Fin n → ℝ) : ENNReal.ofReal (dev one X w c ^ 2) ≤
        ENNReal.ofReal (2/n^2) * ENNReal.ofReal ((cnt X (Icc p q) : ℝ)^2) + ENNReal.ofReal (8*w^2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : dev one X w c ≤ cnt X (Icc p q)/n + 2*w :=
        dev_le hc hw.le fun y hy z hz => (gapErr_le_count one_h1 hp0 hq1
          ⟨max_le hy.2.1 hy.1.1, le_min hy.2.2 hy.1.2⟩
          ⟨max_le hz.2.1 hz.1.1, le_min hz.2.2 hz.1.2⟩).trans (by
            rw [prim_unit, prim_unit]; gcongr)
      have h3 := dev_nonneg (f := one) (X := X) (l := w) (x := c)
      calc dev one X w c ^ 2 ≤ (cnt X (Icc p q)/n + 2*w)^2 := by gcongr
        _ ≤ 2*(cnt X (Icc p q)/n)^2 + 2*(2*w)^2 := by nlinarith [sq_nonneg (cnt X (Icc p q)/n - 2*w)]
        _ = _ := by ring
    refine (lintegral_mono hd).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
    refine (add_le_add (mul_le_mul_right (count_second measurableSet_Icc (by linarith)) _)
      le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : w^2 ≤ w/n := by
      rw [le_div_iff₀ hn0]; nlinarith
    calc 2/(n:ℝ)^2 * (17*(n*(densLaw one).real (Icc p q))) + 8*w^2
        ≤ 2/(n:ℝ)^2 * (17*(2*(n*w))) + 8*(w/n) := by gcongr
      _ = 76*(w/n) := by field_simp; ring
      _ ≤ _ := by gcongr; linarith [hM0 2]

/-- **The second moment on the event D ≥ ε/2.** -/
theorem unit_cut : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, N₀ ≤ n*ε → ∀ w : ℝ, 0 < w →
    ∀ c ∈ Icc (0:ℝ) 1, ∫⁻ X : Fin n → ℝ, ENNReal.ofReal
      (if ε/2 ≤ dev one X w c then dev one X w c ^ 2 else 0) ∂sampleLaw one n ≤
      ENNReal.ofReal (C * (w/n * (min (w/(n*ε^2)) 1 ^ 2 + (1/(n*ε))^2 * min (n*w) 1 ^ 2))) := by
  obtain ⟨M, hM0, hM⟩ := dev_moment one_h1
  obtain ⟨C, N₀, hC, hN, hS⟩ := dev_short_moment one_h1 2
  refine ⟨M 2 + 16*M 6 + C, N₀, by linarith [hM0 2, hM0 6], hN, fun n hn ε hε w hw c hc => ?_⟩
  have := one_h1.prob
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hε0 : 0 < ε := pos_of_mul_pos_right (by linarith) hn0.le
  have hM2 := hM0 2
  have hM6 := hM0 6
  have hmain : 0 ≤ (1/(n*ε))^2 * min (n*w) 1 ^ 2 := by positivity
  rcases le_or_gt 1 (n*w) with h1 | h1
  · rcases le_or_gt (n*ε^2) w with h2 | h2
    · obtain ⟨h3, h4⟩ := hM n hn w h1 c hc 2
      calc _ ≤ ∫⁻ X : Fin n → ℝ, ENNReal.ofReal (dev one X w c ^ 2) ∂sampleLaw one n := by
            refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
            split_ifs
            · exact le_rfl
            · positivity
        _ ≤ ENNReal.ofReal (M 2 * (w/n)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun X => sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (h4.trans_eq ?_)
            rw [Real.sq_sqrt (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [min_eq_right ((one_le_div (by positivity)).mpr h2)]
            have h5 : w/n * 1 ≤ w/n*(1^2 + (1/(n*ε))^2 * min (n*w) 1 ^ 2) := by
              gcongr; linarith
            have h6 : 0 ≤ w/n * 1 := by positivity
            nlinarith
    · obtain ⟨h3, h4⟩ := hM n hn w h1 c hc 6
      calc _ ≤ ∫⁻ X : Fin n → ℝ, ENNReal.ofReal (16/ε^4 * dev one X w c ^ 6) ∂sampleLaw one n := by
            refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
            split_ifs with h
            · have h5 : 1 ≤ 16/ε^4 * dev one X w c ^ 4 := by
                calc (1:ℝ) = 16/ε^4*(ε/2)^4 := by field_simp; norm_num
                  _ ≤ _ := by gcongr
              calc dev one X w c ^ 2 ≤ dev one X w c ^ 2 * (16/ε^4 * dev one X w c ^ 4) :=
                    le_mul_of_one_le_right (sq_nonneg _) h5
                _ = _ := by ring
            · have := dev_nonneg (f := one) (X := X) (l := w) (x := c); positivity
        _ ≤ ENNReal.ofReal (16/ε^4 * (M 6 * (w/n)^3)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (h3.const_mul _) (ae_of_all _ fun X => by
              have := dev_nonneg (f := one) (X := X) (l := w) (x := c)
              simp only [Pi.zero_apply]; positivity), integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr
            refine h4.trans_eq ?_
            rw [show 6 = 2*3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [min_eq_left ((div_le_one (by positivity)).mpr h2.le)]
            have h5 : w/n*(w/(n*ε^2))^2 ≤ w/n*((w/(n*ε^2))^2 + (1/(n*ε))^2 * min (n*w) 1 ^ 2) := by
              gcongr; linarith
            have h6 : 0 ≤ w/n*(w/(n*ε^2))^2 := by positivity
            calc _ = 16*M 6 * (w/n*(w/(n*ε^2))^2) := by field_simp
              _ ≤ _ := by nlinarith
  · refine (hS n (by omega) ε hε w hw (by linarith) c hc).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [min_eq_left h1.le]
    have h2 : 0 < n*w := by positivity
    have h5 : (1/(n:ℝ))^2 * (1/(n*ε))^2 * (n*w)^(2*2+2) ≤ w/n*((1/(n*ε))^2*(n*w)^2) := by
      have h7 : (n*w)^(2*2+2) ≤ (n*w)^3 := pow_le_pow_of_le_one h2.le h1.le (by norm_num)
      calc _ ≤ (1/(n:ℝ))^2 * (1/(n*ε))^2 * (n*w)^3 := by gcongr
        _ = _ := by field_simp
    have h6 : w/n*((1/(n*ε))^2*(n*w)^2) ≤ w/n*(min (w/(n*ε^2)) 1 ^ 2 + (1/(n*ε))^2 * (n*w)^2) := by
      gcongr
      have : 0 ≤ min (w/(n*ε^2)) 1 ^ 2 := sq_nonneg _
      linarith
    have h8 : 0 ≤ (1/(n:ℝ))^2 * (1/(n*ε))^2 * (n*w)^(2*2+2) := by positivity
    nlinarith

end OracleCount.StringLine
