module
public import GridCounts.StableAnchorDef
public import GridCounts.StableCharge
import Mathlib.Tactic

/-! # Packing scale for a forced slope change

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At threshold T use about 1/(q√T) disjoint translates. The loss
allowed is proportional to q T²√T per mesh unit, uniformly in T.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {R C q T L u : ℝ}

def anchorFactor (R C : ℝ) := 1/(64*R*(4*exp 1*C+1))

theorem anchorFactor_pos (hR : 1 ≤ R) (hC : 0 < C) : 0 < anchorFactor R C := by
  have := zero_lt_one.trans_le hR
  unfold anchorFactor
  positivity

theorem anchor_scale (hR : 1 ≤ R) (hC : 0 < C) (hq : 0 < q) (hq' : q ≤ 1)
    (hT : 0 < T) (hT' : T ≤ 1) (hL : 1 ≤ L) (hL' : L ≤ R) (hu : 0 < u) :
    ∃ n : ℕ, 0 < n ∧ exp 1/n * (C/√T) ≤ q/4 ∧
      4*(anchorFactor R C*q*(T^2*√T)*L*u) < T*(T*u/4/n) := by
  let A := 4*exp 1*C
  let n := ⌈A/(q*√T)⌉₊
  have hA : 0 < A := by unfold A; positivity
  have hs := sqrt_pos.mpr hT
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : (n:ℝ)*(q*√T) ≤ A+1 := by
    have hi : (n:ℝ) ≤ A/(q*√T)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ q*√T)).trans ?_
    rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul]
    exact add_le_add (le_refl _) ((mul_le_of_le_one_left hs.le hq').trans (sqrt_le_one.mpr hT'))
  refine ⟨n,hn,?_,?_⟩
  · have hi : A ≤ (n:ℝ)*(q*√T) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    unfold A at hi
    field_simp
    linarith only [hi]
  have hR' := zero_lt_one.trans_le hR
  have hz := mul_le_mul hn' hL' (zero_le_one.trans hL) (by positivity)
  change 4*(1/(64*R*(A+1))*q*(T^2*√T)*L*u) < _
  field_simp
  nlinarith only [hz,mul_pos hR' (show 0 < A+1 by positivity)]

theorem anchor_cutoff (hT : 0 < T) (hT' : T ≤ 1) (hu : 0 < u) (hu' : u ≤ 1/4) :
    10*(T*u/4)*(1/10) + 20*(T*u/4)^2 ≤ u := by
  have h : T*u/4 ≤ u/4 := by gcongr; exact mul_le_of_le_one_left hu.le hT'
  have h' := pow_le_pow_left₀ (by positivity) h 2
  linarith only [h,h',mul_le_mul_of_nonneg_left hu' hu.le,hu]

theorem anchor_tail (hR : 1 ≤ R) (hu : 0 < u) (hu' : u ≤ q/(2560000*R))
    {k : ℕ} (hl : 1 ≤ (k:ℝ)*u) (hr : (k:ℝ)*u ≤ R) :
    ((stableGrid k hu).card:ℝ)*(32*u^2/(1/10)^4) ≤ q/4 := by
  have hR' := zero_lt_one.trans_le hR
  have hs : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hl)
  have hc : ((stableGrid k hu).card:ℝ) ≤ 2*k :=
    (stableGrid_card k hu).trans (by linarith only [show (1:ℝ) ≤ k by exact_mod_cast hs])
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 32*u^2/(1/10)^4)).trans ?_
  have hh := (le_div_iff₀ (by positivity)).mp hu'
  linear_combination 640000 * mul_le_mul_of_nonneg_right hr hu.le + hh/4

end OracleCount.GridCone
