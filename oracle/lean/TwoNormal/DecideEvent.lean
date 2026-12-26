module

public import TwoNormal.DecideLocal
import Mathlib.Tactic

/-!
# The conditions on `n`

For fixed constants all conditions of `local_one` that concern only `n` hold for large `n`: the zone
is narrow, `θ` is small and `√n` is large.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open TameBins

variable {h : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ}

theorem tendsto_rpow_θ {a : ℝ} (ha : 0 < a) : Tendsto (fun n => θ n ^ a) atTop (𝓝 0) := by
  have := Lines.tendsto_θ.rpow_const (p := a) (.inr ha.le)
  simpa [Real.zero_rpow ha.ne'] using this

theorem tendsto_sqrt_nat : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- The square root of `n θ` against the width of the zone. -/
theorem sqrt_le {n : ℕ} {c ε₀ : ℝ} (hθ : 0 < θ n) (hc : 1 / 2 ≤ c) (hc' : c ≤ 3 / 2)
    (h4 : θ n ^ (1 / 4 : ℝ) ≤ ε₀ / 3) :
    √(n * θ n) ≤ ε₀ * √n * (θ n ^ (1 / 4 : ℝ) / c / 2) := by
  set a := θ n ^ (1 / 4 : ℝ)
  have a0 : 0 ≤ a := by positivity
  have e : √(θ n) = a * a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hθ]; norm_num
  rw [Real.sqrt_mul (Nat.cast_nonneg _), e]
  have h5 : a ≤ ε₀ / (2 * c) := h4.trans (div_le_div_of_nonneg_left (by
    have := a0.trans h4; linarith) (by linarith) (by linarith))
  have e2 : ε₀ * √n * (a / c / 2) = √n * (a * (ε₀ / (2 * c))) := by
    field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 a0) (Real.sqrt_nonneg _)

/-- `θ` is small against the width of the zone. -/
theorem θ_le {n : ℕ} {c : ℝ} (hθ : 0 < θ n) (hc : 0 < c) (h3 : θ n ^ (3 / 4 : ℝ) ≤ 1 / 2) :
    θ n / c ≤ θ n ^ (1 / 4 : ℝ) / c / 2 := by
  have e : θ n = θ n ^ (1 / 4 : ℝ) * θ n ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hθ]; norm_num
  have : θ n ≤ θ n ^ (1 / 4 : ℝ) / 2 := by
    nth_rw 1 [e]
    have : 0 ≤ θ n ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  rw [div_div, mul_comm c, ← div_div]
  exact div_le_div_of_nonneg_right this hc.le

/-- **The conditions on `n`.** -/
theorem n_conds (hh : Level h) (hJ : Flats h J) {Rc ε₀ : ℝ} (hR : 0 ≤ Rc) (h0 : 0 < ε₀) :
    ∀ᶠ n in atTop, ∀ k, 8 * Lines.half h J n k ≤ sSup (J k) - sInf (J k) ∧
      √(n * θ n) ≤ ε₀ * √n * (Lines.half h J n k / 2) ∧ 1 ≤ ε₀ * √n ∧
      2 * Rc * Lines.half h J n k ≤ ε₀ * (sSup (J k) - sInf (J k)) ∧
      72 * Rc ^ 2 * Lines.half h J n k ≤ ε₀ * (sSup (J k) - sInf (J k)) ^ 2 ∧
      2 * Rc ^ 3 * √n ≤ ε₀ * n * (law h).real (J k) ∧
      θ n / h (mid (J k)) ≤ Lines.half h J n k / 2 := by
  refine eventually_all.2 fun k => ?_
  obtain ⟨hlt, -, -⟩ := Bump.flat_level hh hJ k
  have hℓ := sub_pos.2 hlt
  have hc := Bump.height hh hJ k
  have hc' : h (mid (J k)) ≤ 3 / 2 := hh.high _ ((Bump.flat_level hh hJ k).2.2 _
    ⟨by unfold mid; linarith, by unfold mid; linarith⟩).1
  have hp : 0 < (law h).real (J k) := by
    rw [Bump.mass hh hJ k]; exact mul_pos (by linarith) hℓ
  have th := Lines.tendsto_half h J k
  have e1 := (th.const_mul 8).eventually_le_const (u := sSup (J k) - sInf (J k)) (by simpa using hℓ)
  have e4 := (th.const_mul (2 * Rc)).eventually_le_const (u := ε₀ * (sSup (J k) - sInf (J k)))
    (by simpa using mul_pos h0 hℓ)
  have e5 := (th.const_mul (72 * Rc ^ 2)).eventually_le_const
    (u := ε₀ * (sSup (J k) - sInf (J k)) ^ 2) (by simpa using mul_pos h0 (pow_pos hℓ 2))
  have e2 := (tendsto_rpow_θ (a := 1 / 4) (by norm_num)).eventually_le_const
    (u := ε₀ / 3) (by positivity)
  have e7 := (tendsto_rpow_θ (a := 3 / 4) (by norm_num)).eventually_le_const
    (u := 1 / 2) (by norm_num)
  have e3 := tendsto_sqrt_nat.eventually_ge_atTop (1 / ε₀)
  have e6 := tendsto_sqrt_nat.eventually_ge_atTop (2 * Rc ^ 3 / (ε₀ * (law h).real (J k)))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, Bump.ready hh hJ] with n a1 a2 a3 a4 a5 a6 a7 R
  have hθ := R.θ_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans R.one
  have hu := Real.sqrt_pos.2 hn
  refine ⟨a1, sqrt_le hθ hc hc' a2, ?_, a4, a5, ?_, θ_le hθ (by linarith) a7⟩
  · rw [div_le_iff₀ h0] at a3; linarith
  · rw [div_le_iff₀ (mul_pos h0 hp)] at a6
    have e := Real.mul_self_sqrt hn.le
    have e' : ε₀ * (n : ℝ) * (law h).real (J k) = √n * (√n * (ε₀ * (law h).real (J k))) := by
      linear_combination (-(ε₀ * (law h).real (J k))) * e
    have := mul_le_mul_of_nonneg_left a6 hu.le
    linarith

end TwoNormal.Decide
