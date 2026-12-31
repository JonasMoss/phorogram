module
public import GridCounts.JumpSplit
public import GridCounts.JumpSum
public import GridCounts.JumpDeviation
public import GridCounts.JumpTruncate
import Mathlib.Tactic

/-! # Uniform law of large numbers at signed prices

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
The absolute error divided by the natural count scale is O(1/√m)
over all m consecutive blocks of natural length at least m.
The estimates hold on one mesh range for every m, k and tilt.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem jump_lln :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ m k : ℕ,
      0 < m → (m:ℝ) ≤ (k:ℝ)*u →
      (∫ p, |(lineBins (m*k) u β p:ℝ) - ((m*k:ℕ):ℝ)*latticePsi (u^3) β| ∂lineLaw) ≤
        C*√(m:ℝ)*((k:ℝ)*u)*(1/u)^((1:ℝ)/5) := by
  obtain ⟨C,hC,hc⟩ := jump_split
  obtain ⟨D,hD,hd⟩ := jump_sum
  obtain ⟨B,hB,hb⟩ := line_mean
  refine ⟨C+D+B,by positivity,?_⟩
  filter_upwards [hc,hd,hb,self_mem_nhdsWithin] with u hs hi hm hu β hβ m k hmp hl
  change 0 < u at hu
  have hk : 0 < k :=
    Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hmp).trans_le hl) hu.le)
  have hl' := le_trans (show (1:ℝ) ≤ m by exact_mod_cast hmp) hl
  have ht : 0 < (1/u)^((1:ℝ)/5) := by positivity
  exact jump_deviation (integrable_finsetSum (Finset.range m)
    fun i _ => jumpBlock_integrable hk hu i β) hu hmp hk hl ht hC hB
    (hs β hβ m k hmp hk) (hi β hβ m k hmp hk hl') (hm β hβ k hk)

theorem jump_lln_gap {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ h : ℝ, |h| ≤ 1 → ∀ k : ℕ,
      (m:ℝ) ≤ (k:ℝ)*u →
      let μ := (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h) - latticePsi (u^3) h)
      let L := ((m*k:ℕ):ℝ)*u
      (∫ p, |lineBinsGap (m*k) u h p - μ*L*(1/u)^((1:ℝ)/5)| ∂lineLaw) <
        η*L*(1/u)^((1:ℝ)/5) := by
  obtain ⟨C,hC,hc⟩ := jump_lln
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((2*C/η)^2)),
    eventually_gt_atTop (0:ℕ)] with m hm hmp
  have hm' := lt_sqrt_of_sq_lt hm
  have hb := mul_lt_mul_of_pos_right ((div_lt_iff₀ hη).mp hm') (sqrt_pos.mpr
    (Nat.cast_pos.mpr hmp : (0:ℝ) < m))
  rw [mul_right_comm _ η,Real.mul_self_sqrt (Nat.cast_nonneg m)] at hb
  filter_upwards [hc,self_mem_nhdsWithin] with u hc hu h hh k hl
  change 0 < u at hu
  have hk : 0 < k :=
    Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hmp).trans_le hl) hu.le)
  have ha := jump_deviation_gap (Nat.mul_pos hmp hk) hu
    (hc (-h) (by rwa [abs_neg]) m k hmp hl) (hc h hh m k hmp hl)
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨h5,_,h4⟩ := jump_units hu (show t = _ from rfl)
  have he (z : ℝ) : (u^3)^(-(4:ℝ)/15)*z*(((m*k:ℕ):ℝ)*u)*t = ((m*k:ℕ):ℝ)*z := by
    rw [h4]
    conv => rhs; rw [← mul_one (((m*k:ℕ):ℝ)*z),← h5]
    ring
  dsimp only
  rw [he]
  refine ha.trans_lt ?_
  rw [Nat.cast_mul]
  unfold t at ht
  linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hb
    (show 0 < (k:ℝ)*u by positivity)) ht]

end OracleCount.GridCone
