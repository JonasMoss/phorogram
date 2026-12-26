module

public import Mathlib

/-! # Arithmetic for the variances of two grids -/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

/-- Arithmetic of the lower bound. -/
theorem low_arith {m μ μ' S S' G F D C0 c0 c1 s dd e t κ : ℝ} (hm : 0 < m) (hF : 0 < F)
    (h1 : m / 2 ≤ μ) (h2 : μ ≤ 2 * m) (h1' : m / 2 ≤ μ') (hs1 : 1 ≤ s) (hc1 : 0 < c1)
    (hc : c1 * s = c0) (hC0 : 0 < C0) (hD : D = 2 * C0 + 2 * F) (hκ : 4 * D * κ ≤ c1)
    (ht : |t| ≤ 2 * κ * m) (he : 0 ≤ e) (hed : |t| + e ≤ s * (|t| + dd))
    (low : 1 / μ * (c0 * min 1 (|t| + dd) - C0 * |t| * (1 / μ')) ≤ S - S')
    (tS : |t * S'| ≤ |t| * (F * (1 / μ))) (hG : |G - 2 * μ * (μ * (S - S') - t * S')| ≤ 192 * F ^ 2) :
    c1 / 2 * m * min 1 (|t| + e) - 4 * D - 192 * F ^ 2 ≤ G := by
  have hμ : 0 < μ := by linarith
  have hμ' : 0 < μ' := by linarith
  have ht0 := abs_nonneg t
  have hs0 : 0 < s := by linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hi : 1 / μ ≤ 2 / m := by rw [div_le_div_iff₀ hμ hm]; linarith
  have hi' : 1 / μ' ≤ 2 / m := by rw [div_le_div_iff₀ hμ' hm]; linarith
  have hmin : 0 ≤ min 1 (|t| + e) := le_min zero_le_one (by positivity)
  have a1 : min 1 (|t| + e) ≤ s * min 1 (|t| + dd) := by
    rw [mul_min_of_nonneg _ _ hs0.le, mul_one]; exact min_le_min hs1 hed
  have a2 : c0 * min 1 (|t| + dd) - C0 * |t| * (1 / μ') ≤ μ * (S - S') := by
    have := mul_le_mul_of_nonneg_left low hμ.le
    rwa [← mul_assoc, mul_one_div_cancel hμ.ne', one_mul] at this
  have a3 : c1 * min 1 (|t| + e) ≤ c0 * min 1 (|t| + dd) := by
    rw [← hc, mul_assoc]; gcongr
  have a4 : C0 * |t| * (1 / μ') + |t| * (F * (1 / μ)) ≤ D * |t| / m := by
    calc _ ≤ C0 * |t| * (2 / m) + |t| * (F * (2 / m)) := by gcongr
      _ = _ := by rw [hD]; ring
  have a5 : D * |t| / m ≤ c1 / 2 * min 1 (|t| + e) + D / m := by
    rcases le_or_gt |t| 1 with h | h
    · have : 0 ≤ c1 / 2 * min 1 (|t| + e) := by positivity
      have h4 : D * |t| / m ≤ D * 1 / m := by gcongr
      rw [mul_one] at h4
      linarith
    · have h4 : D * |t| / m ≤ c1 / 2 := by
        rw [div_le_iff₀ hm]
        have : D * |t| ≤ D * (2 * κ * m) := by gcongr
        nlinarith
      have : 0 ≤ D / m := by positivity
      rw [min_eq_left (by linarith : (1:ℝ) ≤ |t| + e)]; linarith
  have a6 : c1 / 2 * min 1 (|t| + e) - D / m ≤ μ * (S - S') - t * S' := by
    linarith [(abs_le.1 tS).2]
  have b1 := mul_le_mul_of_nonneg_left a6 (by positivity : 0 ≤ 2 * μ)
  have b2 : 2 * μ * (D / m) ≤ 4 * D := by
    calc _ ≤ 2 * (2 * m) * (D / m) := by gcongr
      _ = _ := by field_simp; norm_num
  have b3 : m * (c1 / 2 * min 1 (|t| + e)) ≤ 2 * μ * (c1 / 2 * min 1 (|t| + e)) := by
    gcongr; linarith
  linarith [(abs_le.1 hG).1]

/-- Arithmetic of the upper bound. -/
theorem up_arith {m μ μ' S S' G F s dd e t M : ℝ} (hm : 1 ≤ m) (hF : 1 ≤ F)
    (h1 : m / 2 ≤ μ) (h2 : μ ≤ 2 * m) (h1' : m / 2 ≤ μ') (h2' : μ' ≤ 2 * m) (hs1 : 1 ≤ s)
    (he : 0 ≤ e) (hdd : 0 ≤ dd) (hed : dd + |t| ≤ s * (|t| + e)) (hM : m ^ 2 ≤ M)
    (up : S - S' ≤ 12 * F ^ 2 * (1 / μ) * (1 / μ * (dd + |t|) / (1 / μ') + 1 / (M * (1 / μ'))))
    (tS : |t * S'| ≤ |t| * (F * (1 / μ))) (hG : |G - 2 * μ * (μ * (S - S') - t * S')| ≤ 192 * F ^ 2) :
    G ≤ 400 * F ^ 2 * s * m * (|t| + e) + 400 * F ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hμ : 0 < μ := by linarith
  have hμ' : 0 < μ' := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have ht0 := abs_nonneg t
  have a1 : μ * (S - S') ≤ 12 * F ^ 2 * (4 * (s * (|t| + e)) + 2 / m) := by
    calc _ ≤ μ * (12 * F ^ 2 * (1 / μ) * (1 / μ * (dd + |t|) / (1 / μ') + 1 / (M * (1 / μ')))) := by
          gcongr
      _ = 12 * F ^ 2 * (μ' / μ * (dd + |t|) + μ' / M) := by field_simp
      _ ≤ 12 * F ^ 2 * (4 * (s * (|t| + e)) + 2 / m) := by
          have b1 : μ' / μ ≤ 4 := by rw [div_le_iff₀ hμ]; linarith
          have b2 : μ' / M ≤ 2 / m := by
            rw [div_le_div_iff₀ hM0 hm0]
            calc _ ≤ 2 * m * m := by gcongr
              _ = 2 * m ^ 2 := by ring
              _ ≤ _ := by gcongr
          gcongr
  have a2 : -(t * S') ≤ 2 * F / m * |t| := by
    have hi : 1 / μ ≤ 2 / m := by rw [div_le_div_iff₀ hμ hm0]; linarith
    calc _ ≤ |t| * (F * (1 / μ)) := by linarith [(abs_le.1 tS).1]
      _ ≤ |t| * (F * (2 / m)) := by gcongr
      _ = _ := by ring
  have a3 : 2 * μ * (μ * (S - S') - t * S') ≤
      4 * m * (12 * F ^ 2 * (4 * (s * (|t| + e)) + 2 / m) + 2 * F / m * |t|) := by
    calc _ ≤ 2 * μ * (12 * F ^ 2 * (4 * (s * (|t| + e)) + 2 / m) + 2 * F / m * |t|) := by
          gcongr; linarith
      _ ≤ 2 * (2 * m) * (12 * F ^ 2 * (4 * (s * (|t| + e)) + 2 / m) + 2 * F / m * |t|) := by gcongr
      _ = _ := by ring
  have a4 : 4 * m * (12 * F ^ 2 * (4 * (s * (|t| + e)) + 2 / m) + 2 * F / m * |t|) =
      192 * F ^ 2 * s * m * (|t| + e) + 96 * F ^ 2 + 8 * F * |t| := by field_simp; ring
  have a5 : 8 * F * |t| ≤ 8 * F ^ 2 * s * m * (|t| + e) := by
    have c1 : F ≤ F ^ 2 := by nlinarith
    calc _ = 8 * F * 1 * 1 * |t| := by ring
      _ ≤ _ := by gcongr; linarith
  have a6 : 0 ≤ F ^ 2 * s * m * (|t| + e) := by positivity
  nlinarith [(abs_le.1 hG).2, sq_nonneg F]

/-- The difference of the variances in terms of the shared pairs, for unit scale. -/
theorem core_arith {m μ μ' S S' v v' t F : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hμ' : 0 < μ')
    (h2 : μ ≤ 2 * m) (h2' : μ' ≤ 2 * m) (ht : t = μ' - μ)
    (hv : |v - 2 * S| ≤ 6 * (F * (2 / m)) ^ 2) (hv' : |v' - 2 * S'| ≤ 6 * (F * (2 / m)) ^ 2) :
    |(μ ^ 2 * v - μ * μ' * v') - 2 * μ * (μ * (S - S') - t * S')| ≤ 192 * F ^ 2 := by
  have hPP : μ * μ' ≤ 2 * m * (2 * m) := by gcongr
  have hPP2 : μ ^ 2 ≤ 2 * m * (2 * m) := by rw [pow_two]; gcongr
  have e : (μ ^ 2 * v - μ * μ' * v') - 2 * μ * (μ * (S - S') - t * S') =
      μ ^ 2 * (v - 2 * S) - μ * μ' * (v' - 2 * S') := by rw [ht]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg μ), abs_of_pos (mul_pos hμ hμ')]
  calc _ ≤ 2 * m * (2 * m) * (6 * (F * (2 / m)) ^ 2) + 2 * m * (2 * m) * (6 * (F * (2 / m)) ^ 2) := by
        gcongr
    _ = _ := by field_simp; ring

theorem low_wrap {m θ F s D C c1 x G : ℝ} (hm : 0 < m) (hs : 1 ≤ s) (hF : 0 < F) (hθ : 0 < θ)
    (hC : C = (4 * D + 400 * F ^ 2 * s) * θ ^ 2 + θ * F)
    (h : c1 / 2 * m * x - 4 * D - 192 * F ^ 2 ≤ G) :
    c1 * θ ^ 2 / 2 * x - C / m ≤ θ ^ 2 / m * G := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  have e : θ ^ 2 / m * (c1 / 2 * m * x - 4 * D - 192 * F ^ 2) =
      c1 * θ ^ 2 / 2 * x - (4 * D + 192 * F ^ 2) * θ ^ 2 / m := by field_simp; ring
  rw [e]
  have : 192 * F ^ 2 ≤ 400 * F ^ 2 * s := by nlinarith [sq_nonneg F]
  have h2 : (4 * D + 192 * F ^ 2) * θ ^ 2 ≤ (4 * D + 400 * F ^ 2 * s) * θ ^ 2 := by gcongr
  have h3 : 0 ≤ θ * F := by positivity
  have h4 : (4 * D + 192 * F ^ 2) * θ ^ 2 / m ≤ C / m := by gcongr; linarith
  linarith

theorem up_wrap {m θ F s D C x G : ℝ} (hm : 0 < m) (hs : 1 ≤ s) (hF : 0 < F) (hθ : 0 < θ)
    (hD : 0 < D) (hx : 0 ≤ x) (hC : C = (4 * D + 400 * F ^ 2 * s) * θ ^ 2 + θ * F)
    (h : G ≤ 400 * F ^ 2 * s * m * x + 400 * F ^ 2) : θ ^ 2 / m * G ≤ C * (x + 1 / m) := by
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have e : θ ^ 2 / m * (400 * F ^ 2 * s * m * x + 400 * F ^ 2) =
      400 * F ^ 2 * s * θ ^ 2 * x + 400 * F ^ 2 * θ ^ 2 * (1 / m) := by field_simp
  have h1 : 400 * F ^ 2 * s * θ ^ 2 ≤ C := by
    have : 0 ≤ 4 * D * θ ^ 2 + θ * F := by positivity
    rw [hC]; linarith
  have h2 : 400 * F ^ 2 * θ ^ 2 ≤ C := by
    refine le_trans ?_ h1
    calc _ = 400 * F ^ 2 * 1 * θ ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [e, mul_add]
  gcongr

end OracleCount.RegularSecond.LineGap
