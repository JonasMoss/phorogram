module
public import GridCounts.StableRampPath
public import GridCounts.StableSite
import Mathlib.Tactic

/-! # Reading interpolated path heights from interval tilts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Within a single bin the increment comes entirely from its slope. At the
right endpoint this recovers the next knot height exactly.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def rampHeight (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (v : ℝ) :=
  W 0 + rampLin W 0 v x j

variable {S : Set ℝ} {r a b p : ℝ} {x : ℕ → ℝ} {i j : ℕ}

theorem Route.rampHeight_diff (hx : Route S 0 r x j) (W : ℝ → ℝ) (_ha : 0 ≤ a) (hab : a ≤ b) :
    rampHeight W x j b - rampHeight W x j a = rampLin W a b x j := by
  have he (n : ℕ) (hn : n ≤ j) : ramp 0 b (x n) - ramp 0 a (x n) = ramp a b (x n) := by
    have := (hx.site hn).2.1
    unfold ramp
    grind
  rw [rampHeight,rampHeight,add_sub_add_left_eq_sub,rampLin,rampLin,rampLin,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  rw [← sub_mul,← he n hn'.le,← he (n+1) hn']
  ring

theorem Route.rampHeight_bin (hx : Route S 0 r x j) (W : ℝ → ℝ)
    (hi : i < j) (hp : x i ≤ p) (hp' : p ≤ x (i+1)) :
    rampHeight W x j p - rampHeight W x j (x i) = (p-x i)*edgeSlope W (x i) (x (i+1)) := by
  rw [hx.rampHeight_diff W (hx.site hi.le).2.1 hp,rampLin,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [ramp_right hp hp',ramp,max_self,min_eq_right hp,sub_self,sub_zero]
  intro n hn hne
  have hn' := mem_range.mp hn
  have he : ramp (x i) p (x (n+1)) = ramp (x i) p (x n) := by
    rcases lt_or_gt_of_ne hne with h|h
    · have h₁ := hx.mono.monotoneOn hn' hi.le h
      have h₂ := (hx.inc n hn').le.trans h₁
      rw [ramp,ramp,max_eq_left h₁,max_eq_left h₂]
    have h₁ := hp'.trans (hx.mono.monotoneOn hi hn'.le h)
    rw [ramp_right hp h₁,ramp_right hp (h₁.trans (hx.inc n hn').le)]
  rw [he,sub_self,zero_mul]

theorem Route.rampHeight_knot (hx : Route S 0 r x j) (W : ℝ → ℝ) (hi : i ≤ j) :
    rampHeight W x j (x i) = W (x i) := by
  induction i with
  | zero =>
    have hz (v : ℝ) : ramp 0 0 v = 0 := by unfold ramp; grind
    simp [hx.left,rampHeight,rampLin,hz]
  | succ i ih =>
    have h := hx.inc i hi
    have he := hx.rampHeight_bin W hi h.le le_rfl
    rw [ih (Nat.le_of_lt hi),edgeSlope,mul_div_cancel₀ _ (sub_pos.mpr h).ne'] at he
    linarith only [he]

theorem Route.rampHeight_chord (hx : Route S 0 r x j) (W : ℝ → ℝ)
    (hi : i < j) (hp : x i ≤ p) (hp' : p ≤ x (i+1)) :
    rampHeight W x j p = splitChord W p (x i) (x (i+1)) := by
  have he := hx.rampHeight_bin W hi hp hp'
  rw [hx.rampHeight_knot W hi.le,edgeSlope] at he
  rw [sub_eq_iff_eq_add.mp he,splitChord]
  ring

end OracleCount.GridCone
