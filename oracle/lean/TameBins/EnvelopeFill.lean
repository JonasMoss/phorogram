module

public import TameBins.ZoneMapLaw
public import CountClt.PiecesClass
import Mathlib.Tactic

/-!
# An interval as a part of a density on the unit interval

`exists_unit`: on `[a,b]` let `f` lie between `φ/4` and `φ` and have the Lipschitz constant `S`. Then
the problem for `f` and `n` on `[a,b]` is the problem for a density `g` on [0,1] and another size `n'`
on `[0,λ]`, in other units. All these densities are in one class with absolute constants. The length
is `λ = S (b-a) / (64 φ)`, and `n' λ` is `ν = n φ (b-a)` up to a factor 2. This is `ZoneMap` without a
lower bound for the slope and without kinks.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount (H1Density)
open OracleCount.CLT
open Zone.Map (Part)

/-- **The continuation.** A ramp gives the total mass 1. -/
theorem exists_ramp {G : ℝ → ℝ} {l : ℝ} (hl : l ≤ 1 / 8) (hl0 : 0 < l)
    (hb : ∀ y, 1 / 8 ≤ G y ∧ G y ≤ 1) (hG : ∀ x y, |G x - G y| ≤ 64 * |x - y|) :
    ∃ g, Continuous g ∧ Bounds g (1 / 8) 4 67 ∧ H1Density g ∧ ∀ y ≤ l, g y = G y := by
  have hc : Continuous G := (LipschitzWith.of_dist_le_mul (K := 64) fun x y => by
    simpa [Real.dist_eq] using hG x y).continuous
  have hr : Continuous fun y : ℝ => max 0 (y - l) := by fun_prop
  have i1 : (1 / 8 : ℝ) ≤ ∫ y in (0 : ℝ)..1, G y := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1) zero_le_one
      (intervalIntegrable_const (c := (1 / 8 : ℝ))) (hc.intervalIntegrable 0 1)
      fun y _ => (hb y).1
  have i2 : ∫ y in (0 : ℝ)..1, G y ≤ 1 := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1) zero_le_one
      (hc.intervalIntegrable 0 1) (intervalIntegrable_const (c := (1 : ℝ))) fun y _ => (hb y).2
  have i3 : ∫ y in (0 : ℝ)..1, max 0 (y - l) = (1 - l) ^ 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := l) (hr.intervalIntegrable _ _)
      (hr.intervalIntegrable _ _), intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      (fun y hy => by
        rw [uIcc_of_le hl0.le] at hy; exact max_eq_left (by linarith [hy.2])),
      intervalIntegral.integral_congr (a := l) (b := 1) (g := fun y => y - l) (fun y hy => by
        rw [uIcc_of_le (by linarith)] at hy; exact max_eq_right (by linarith [hy.1]))]
    simp only [intervalIntegral.integral_zero, zero_add]
    rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  set I := ∫ y in (0 : ℝ)..1, G y
  have h1 : 0 < (1 - l) ^ 2 := by nlinarith
  set α := 2 * (1 - I) / (1 - l) ^ 2 with hα
  have a0 : 0 ≤ α := div_nonneg (by linarith) h1.le
  have a1 : α ≤ 3 := by rw [hα, div_le_iff₀ h1]; nlinarith
  have hg : Continuous fun y => G y + α * max 0 (y - l) := hc.add (hr.const_mul α)
  have hB : Bounds (fun y => G y + α * max 0 (y - l)) (1 / 8) 4 67 := by
    refine ⟨by norm_num, fun x _ => ?_, fun x hx => ?_, fun x y _ hxy _ => ?_⟩
    · have := mul_nonneg a0 (le_max_left 0 (x - l)); linarith [(hb x).1]
    · have : max 0 (x - l) ≤ 1 := max_le zero_le_one (by linarith [hx.2])
      have := mul_le_mul a1 this (le_max_left _ _) (by norm_num)
      linarith [(hb x).2]
    · have h2 := hG y x
      rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h2
      have h3 : 0 ≤ max 0 (y - l) - max 0 (x - l) := sub_nonneg.2 (max_le_max le_rfl (by linarith))
      have h4 : max 0 (y - l) - max 0 (x - l) ≤ y - x := by
        rcases max_cases 0 (y - l) with h | h <;> rcases max_cases 0 (x - l) with h' | h' <;>
          linarith
      have h5 := abs_le.1 h2
      have h6 := mul_nonneg a0 h3
      have h7 := mul_le_mul a1 h4 h3 (by norm_num)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨_, hg, hB, ?_, fun y hy => ?_⟩
  · obtain ⟨K, hK⟩ := lipOn_of ⟨67, by norm_num, hB.lip⟩
    refine h1_of_lip (fun x hx => hB.lo_pos.trans_le (hB.low x hx)) hK ?_
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((hr.const_mul α).intervalIntegrable _ _), intervalIntegral.integral_const_mul, i3]
    have h2 : α * (1 - l) ^ 2 = 2 * (1 - I) := div_mul_cancel₀ _ h1.ne'
    change I + _ = 1
    linarith
  · simp [max_eq_left (sub_nonpos.2 hy)]

variable {f : ℝ → ℝ} {φ S a b : ℝ} {n : ℕ}

/-- **An interval in units of the unit interval.** -/
theorem exists_unit (hab : a < b) (hφ : 0 < φ) (hS : 0 < S) (hL : S * (b - a) ≤ 8 * φ)
    (hb : ∀ x ∈ Icc a b, φ / 4 ≤ f x ∧ f x ≤ φ)
    (hs : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|)
    (hν : 1 ≤ n * φ * (b - a)) : ∃ (g : ℝ → ℝ) (n' : ℕ) (t σ : ℝ), Part f g n n' t σ a b ∧
      Continuous g ∧ Bounds g (1 / 8) 4 67 ∧ H1Density g ∧ t + σ * a = 0 ∧
      σ * (b - a) = S * (b - a) / (64 * φ) ∧ n * φ * (b - a) ≤ n' * (σ * (b - a)) ∧
      n' * (σ * (b - a)) ≤ 2 * (n * φ * (b - a)) := by
  have hab' := sub_pos.2 hab
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hν; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ν := n * φ * (b - a) with hνd
  set l := S * (b - a) / (64 * φ) with hl
  have l0 : 0 < l := by positivity
  have l1 : l ≤ 1 / 8 := by rw [hl, div_le_iff₀ (by positivity)]; linarith
  have eS : S * (b - a) = 64 * φ * l := by rw [hl]; field_simp
  set σ := l / (b - a) with hσ
  have s0 : 0 < σ := by positivity
  have eσ : σ * (b - a) = l := div_mul_cancel₀ _ hab'.ne'
  set m := ⌈ν / l⌉₊ with hm
  have m0 : 0 < m := Nat.ceil_pos.2 (by positivity)
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have m1 : ν ≤ m * l := (div_le_iff₀ l0).1 (Nat.le_ceil _)
  have m2 : m * l ≤ 2 * ν := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ ν / l by positivity)) l0
    rw [← hm, add_mul, div_mul_cancel₀ _ l0.ne'] at this; linarith
  -- the function in the new units
  set c := n / (m * σ) with hc
  have c0 : 0 < c := by positivity
  have ec : c * φ * (m * l) = ν := by rw [hc, hνd, ← eσ]; field_simp
  have c1 : c * φ ≤ 1 := by
    by_contra! h; nlinarith [mul_pos m0' l0]
  have c2 : 1 / 2 ≤ c * φ := by
    by_contra! h; nlinarith [mul_pos m0' l0]
  let C (y : ℝ) : ℝ := max a (min b (a + y / σ))
  have hC (y) : C y ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_ramp (G := fun y => c * f (C y)) l1 l0 (fun y => by
      obtain ⟨h1, h2⟩ := hb _ (hC y)
      have h3 := mul_le_mul_of_nonneg_left h1 c0.le
      have h4 := mul_le_mul_of_nonneg_left h2 c0.le
      constructor <;> linarith) (fun x y => by
      have h1 := hs _ (hC x) _ (hC y)
      have h2 : |C x - C y| ≤ |x - y| / σ := by
        have h0 : 0 ≤ |x - y| / σ := by positivity
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h0) ?_)
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h0) (le_of_eq ?_))
        rw [show a + x / σ - (a + y / σ) = (x - y) / σ by ring, abs_div, abs_of_pos s0]
      have h3 : c * S / σ ≤ 64 := by
        rw [div_le_iff₀ s0]
        have h5 : c * S * (b - a) ≤ 64 * σ * (b - a) := by
          calc _ = 64 * (c * φ) * l := by rw [mul_assoc, eS]; ring
            _ ≤ 64 * 1 * l := by gcongr
            _ = _ := by rw [mul_one, mul_assoc, eσ]
        exact le_of_mul_le_mul_right h5 hab'
      rw [← mul_sub, abs_mul, abs_of_pos c0]
      calc _ ≤ c * (S * (|x - y| / σ)) := by gcongr; exact h1.trans (by gcongr)
        _ = c * S / σ * |x - y| := by ring
        _ ≤ _ := by gcongr)
  refine ⟨g, m, -(σ * a), σ, ⟨hn, m0, s0, hab, by simp, by linarith, fun x hx => ?_⟩, g1, g2, g3,
    by ring, eσ, by rwa [eσ], by rwa [eσ]⟩
  have h1 : (-(σ * a) + σ * x) = σ * (x - a) := by ring
  rw [h1, g4 _ (by rw [← eσ]; gcongr; exact hx.2)]
  have h2 : C (σ * (x - a)) = x := by
    simp only [C]
    rw [mul_div_cancel_left₀ _ s0.ne', add_sub_cancel, min_eq_right hx.2, max_eq_right hx.1]
  simp only [h2, hc]
  field_simp

end TameBins.Envelope
