module

public import TameBins.ProfileLlnRows
import Mathlib.Tactic

/-!
# The law of large numbers: the choice of the constants

First the number `K` of windows near each end, then the half length `H` of a window, then the
number `q`, and last the bound `κ` for the stability.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open Greedy (gapLaw points time)

/-- The constants for the error `ζ`. `C` is the constant of `to_rows`. -/
structure Consts (ε M C ζ : ℝ) (G H K W q : ℕ) (κ K₂ θ η b σ δ : ℝ) : Prop where
  shape : Shape' G H K W q
  length : 0 < q * q * W
  pos : 0 < κ ∧ 0 < K₂ ∧ 0 < θ ∧ 0 < η ∧ 0 < b ∧ 0 < σ ∧ 0 < δ
  row : ∀ lam ∈ Icc ε M, gapLaw {w | BadRow G H K W q κ lam (part (q * q * W) w)} ≤
    ENNReal.ofReal δ
  watch : (q * q * W + 1 : ℕ) * (9 / 10 : ℝ) ^ (q * W) + 2 * K * (9 / 10) ^ H ≤ δ
  edge : (((q + K) * W : ℕ) : ℝ) ≤ σ * (q * q * W : ℕ)
  prob : C * (1 / K₂ + δ / θ) + δ / θ ≤ ζ / 4
  size : 9 * σ + 2 * b * K₂ + θ / (2 * b) + η ≤ ζ / 2
  small : θ ≤ 1 / 8

theorem exists_window (G : ℕ) {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) : ∃ H K W q : ℕ,
    Shape' G H K W q ∧ 0 < q * q * W ∧ miss G ^ K ≤ δ / 4 ∧
    (q * q * W + 1 : ℕ) * (9 / 10 : ℝ) ^ (q * W) + 2 * K * (9 / 10) ^ H ≤ δ ∧
    (((q + K) * W : ℕ) : ℝ) ≤ σ * (q * q * W : ℕ) := by
  obtain ⟨m0, m1⟩ := miss_mem G
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one m0 m1).eventually_le_const
    (show 0 < δ / 4 by positivity)).exists
  have h9 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
  have t1 : Tendsto (fun H : ℕ => 2 * (K : ℝ) * (9 / 10) ^ H) atTop (𝓝 0) := by
    simpa using h9.const_mul (2 * (K : ℝ))
  obtain ⟨H, hH⟩ := (t1.eventually_le_const (show 0 < δ / 2 by positivity)).exists
  set W := 2 * H + 2 * G + 1 with hW
  have t2 : Tendsto (fun q : ℕ => (W : ℝ) * ((q : ℝ) ^ 2 * (9 / 10) ^ q) + (9 / 10) ^ q) atTop
      (𝓝 0) := by
    simpa using ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (9 / 10 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (W : ℝ)).add h9
  obtain ⟨q, hq, hqK, hqσ⟩ := ((t2.eventually_le_const (show 0 < δ / 2 by positivity)).and
    ((eventually_ge_atTop (K + 2)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / σ)))).exists
  have hq0 : 0 < q := by omega
  refine ⟨H, K, W, q, ⟨hW, hqK⟩, by positivity, hK, ?_, ?_⟩
  · have h1 : (9 / 10 : ℝ) ^ (q * W) ≤ (9 / 10) ^ q :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right q (by omega))
    have h2 : ((q * q * W + 1 : ℕ) : ℝ) * (9 / 10 : ℝ) ^ (q * W) ≤
        W * ((q : ℝ) ^ 2 * (9 / 10) ^ q) + (9 / 10) ^ q := by
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_
      push_cast; ring
    linarith
  · have h1 : ((q + K : ℕ) : ℝ) ≤ 2 * q := by exact_mod_cast (by omega : q + K ≤ 2 * q)
    have h2 : 2 * (q : ℝ) ≤ σ * (q * q) := by
      rw [div_le_iff₀ hσ] at hqσ
      nlinarith [q.cast_nonneg (α := ℝ)]
    rw [Nat.cast_mul (q + K), Nat.cast_mul (q * q), Nat.cast_mul q, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) W.cast_nonneg

theorem exists_consts {ε M C ζ : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) (hC : 0 < C) (hζ : 0 < ζ) (G : ℕ) :
    ∃ (H K W q : ℕ) (κ K₂ θ η b σ δ : ℝ), Consts ε M C ζ G H K W q κ K₂ θ η b σ δ := by
  set K₂ := 16 * C / ζ with hK₂
  have hK0 : 0 < K₂ := by positivity
  set b := ζ / (20 * K₂) with hb
  have hb0 : 0 < b := by positivity
  set θ := min (1 / 8) (ζ * b / 5) with hθ
  have hθ0 : 0 < θ := by positivity
  set δ := θ * ζ / (16 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set σ := ζ / 90 with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨H, K, W, q, h1, h2, h3, h4, h5⟩ := exists_window G hδ0 hσ0
  obtain ⟨κ, hκ, h6⟩ := fine_fail hε hεM h2 (show 0 < δ / 2 by positivity)
  refine ⟨H, K, W, q, κ, K₂, θ, ζ / 10, b, σ, δ, h1, h2, ⟨hκ, hK0, hθ0, by positivity, hb0, hσ0,
    hδ0⟩, fun lam hl => ?_, h4, h5, ?_, ?_, min_le_left _ _⟩
  · refine (badRow_fail h1 (by positivity) (h6 lam hl) h3).trans_eq ?_
    congr 1; ring
  · have e1 : C * (1 / K₂) = ζ / 16 := by rw [hK₂]; field_simp
    have e2 : δ / θ = ζ / (16 * (C + 1)) := by rw [hδ]; field_simp
    have e3 : C * (ζ / (16 * (C + 1))) + ζ / (16 * (C + 1)) = ζ / 16 := by field_simp
    rw [mul_add, e1, e2]; linarith
  · have e1 : 2 * b * K₂ = ζ / 10 := by rw [hb]; field_simp; norm_num
    have e2 : θ / (2 * b) ≤ ζ / 10 := by
      rw [div_le_iff₀ (by positivity)]
      refine (min_le_right _ _).trans_eq ?_
      ring
    rw [e1, hσ]; linarith

end TameBins.Profile.Lln
