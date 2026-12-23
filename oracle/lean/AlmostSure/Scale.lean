module

public import AlmostSure.Paste
import Mathlib.Tactic

/-! # The scale of the blocks

There are K = ⌊n^{1/15}⌋ blocks of length 1/K. They are much longer than n^{-1/3}. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ}

/-- The bound R_J of Lemma 8, without the constant. -/
def blockBound (f : ℝ → ℝ) (n J : ℕ) : ℝ :=
  (n:ℝ)^(1/3:ℝ) * ((n:ℝ)^(1/75:ℝ) / blockNum n + ∫ x in ends n J..ends n (J+1), deriv f x ^ 2)

theorem blockNum_le (n : ℕ) : (blockNum n : ℝ) ≤ (n:ℝ)^(1/15:ℝ) := Nat.floor_le (by positivity)

theorem lt_blockNum (n : ℕ) : (n:ℝ)^(1/15:ℝ) < blockNum n + 1 := Nat.lt_floor_add_one _

theorem blockNum_pos (hn : 0 < n) : 0 < blockNum n :=
  Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

/-- Powers of n with a negative exponent tend to zero. -/
theorem pow_tendsto_zero {a : ℝ} (ha : a < 0) : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

theorem mul_sq_third (hn : 0 < n) : (n:ℝ) * ((n:ℝ)^(-(1/3):ℝ))^2 = (n:ℝ)^(1/3:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
  nth_rw 1 [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add hn']; norm_num

/-- K times a small power of n is a small power of n. -/
theorem blockNum_mul_tendsto {a : ℝ} (ha : a < -(1/15)) :
    Tendsto (fun n : ℕ => (blockNum n : ℝ) * (n:ℝ)^a) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (pow_tendsto_zero (a := 1/15 + a) (by linarith))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn']
  exact mul_le_mul_of_nonneg_right (blockNum_le n) (by positivity)

theorem ends_blocks (hn : 0 < n) {v : ℝ} (hv : (blockNum n : ℝ) * v ≤ 1) :
    IsBlocks (blockNum n) (ends n) v := by
  have h1 := blockNum_pos hn
  have h2 : (0:ℝ) < blockNum n := by exact_mod_cast h1
  refine ⟨h1, by simp [ends], div_self h2.ne', fun J _ => ?_⟩
  rw [ends, ends, div_add' _ _ _ h2.ne', div_le_div_iff_of_pos_right h2]
  push_cast; linarith

theorem ends_eventually :
    ∀ᶠ n : ℕ in atTop, IsBlocks (blockNum n) (ends n) (4 * (n:ℝ)^(-(1/3):ℝ)) := by
  have h1 := (blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).const_mul 4
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const one_pos, eventually_gt_atTop 0] with n h2 hn
  exact ends_blocks hn (by linarith)

/-- The integral of g² near the inner block ends tends to zero. -/
theorem edges_tendsto (h : Dens f g) : Tendsto (fun n : ℕ => ∫ x in Ioc 0 1 ∩
    edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2) atTop (𝓝 0) := by
  have h1 := (blockNum_mul_tendsto (a := -(1/3)) (by norm_num)).const_mul 4
  rw [mul_zero] at h1
  have hvol (n : ℕ) : volume (edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ))) ≤
      ENNReal.ofReal (4 * ((blockNum n : ℝ) * (n:ℝ)^(-(1/3):ℝ))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (4 * (n:ℝ)^(-(1/3):ℝ))) fun J _ => ?_).trans ?_)
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ((Finset.Ico 1 (blockNum n)).card : ℝ) ≤ blockNum n := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
      calc _ ≤ (blockNum n : ℝ) * (4 * (n:ℝ)^(-(1/3):ℝ)) := by gcongr
        _ = _ := by ring
  have h3 : Tendsto (fun n : ℕ => (volume.restrict (Ioc (0:ℝ) 1))
      (edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal h1) (fun _ => zero_le) fun n =>
      (Measure.restrict_apply_le _ _).trans (hvol n)
  have h4 := (sq_integrableOn h).tendsto_setIntegral_nhds_zero h3
  refine h4.congr fun n => ?_
  rw [Measure.restrict_restrict (edges_measurable _ _ _), inter_comm]

end OracleCount.AlmostSure
