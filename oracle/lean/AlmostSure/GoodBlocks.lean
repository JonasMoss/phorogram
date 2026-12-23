module

public import AlmostSure.Scale
import Mathlib.Tactic

/-! # Good and bad blocks, (6.2)

The integral of f'² over one block has no rate. It is large in few blocks only, and these have small
total length. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {n : ℕ}

/-- The integral of f'² over a block. -/
def blockEnergy (f : ℝ → ℝ) (n J : ℕ) : ℝ := ∫ x in ends n J..ends n (J+1), deriv f x ^ 2

/-- The good blocks. -/
def goodBlocks (f : ℝ → ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (blockNum n)).filter fun J => blockEnergy f n J ≤ (n:ℝ)^(-(1/30):ℝ)

theorem ends_mono (n : ℕ) : Monotone (ends n) := fun i j h => by
  unfold ends; gcongr

theorem ends_le_one {J : ℕ} (hJ : J ≤ blockNum n) : ends n J ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast hJ) (Nat.cast_nonneg _)

theorem ends_nonneg (n J : ℕ) : 0 ≤ ends n J := by unfold ends; positivity

theorem blockEnergy_nonneg (f : ℝ → ℝ) (n J : ℕ) : 0 ≤ blockEnergy f n J :=
  intervalIntegral.integral_nonneg_of_forall (ends_mono n J.le_succ) fun _ => sq_nonneg _

theorem blockBound_nonneg (f : ℝ → ℝ) (n J : ℕ) : 0 ≤ blockBound f n J :=
  mul_nonneg (by positivity) (add_nonneg (by positivity) (blockEnergy_nonneg f n J))

theorem sum_blockEnergy (h : H1Density f) (hn : 0 < n) :
    ∑ J ∈ Finset.range (blockNum n), blockEnergy f n J = ∫ x in (0:ℝ)..1, deriv f x ^ 2 := by
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  have h1 : ends n 0 = 0 := by simp [ends]
  have h2 : ends n (blockNum n) = 1 := div_self hK.ne'
  rw [← h1, ← h2]
  refine intervalIntegral.sum_integral_adjacent_intervals fun J hJ => h.sq.mono_set ?_
  rw [uIcc_of_le (ends_mono n J.le_succ), uIcc_of_le zero_le_one]
  exact Icc_subset_Icc (ends_nonneg n J) (ends_le_one hJ)

theorem inv_blockNum_le (hn : 0 < n) : (blockNum n : ℝ)⁻¹ ≤ 2 * (n:ℝ)^(-(1/15):ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hK : (1:ℝ) ≤ blockNum n := by exact_mod_cast blockNum_pos hn
  have h1 := lt_blockNum n
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith)
    (by positivity)]
  linarith

/-- The sum of the squares over the good blocks. -/
theorem good_sum (h : H1Density f) (hn : 0 < n) :
    ∑ J ∈ goodBlocks f n, blockBound f n J ^ 2 ≤
      3 * (1 + ∫ x in (0:ℝ)..1, deriv f x ^ 2) * ((n:ℝ)^(1/3:ℝ))^2 * (n:ℝ)^(-(1/50):ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hK : (0:ℝ) < blockNum n := by exact_mod_cast blockNum_pos hn
  set D := ∫ x in (0:ℝ)..1, deriv f x ^ 2 with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set T := (n:ℝ)^(1/3:ℝ)
  set q := (n:ℝ)^(1/75:ℝ) with hq
  set δ := (n:ℝ)^(-(1/30):ℝ) with hδ
  have hq1 : 1 ≤ q := Real.one_le_rpow hn1 (by norm_num)
  have hqK : q / blockNum n ≤ 2*δ := by
    calc q / blockNum n = q * (blockNum n : ℝ)⁻¹ := rfl
      _ ≤ q * (2 * (n:ℝ)^(-(1/15):ℝ)) := by gcongr; exact inv_blockNum_le hn
      _ = 2 * (n:ℝ)^(1/75 + -(1/15):ℝ) := by rw [Real.rpow_add hn']; ring
      _ ≤ 2 * δ := by
        gcongr
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h1 : ∀ J ∈ goodBlocks f n, blockBound f n J ^ 2 ≤
      T^2 * (3*δ) * (q / blockNum n + blockEnergy f n J) := by
    intro J hJ
    have h2 := (Finset.mem_filter.mp hJ).2
    have h3 := blockEnergy_nonneg f n J
    have h4 : 0 ≤ q / blockNum n := by positivity
    calc blockBound f n J ^ 2 = T^2 * ((q / blockNum n + blockEnergy f n J) *
          (q / blockNum n + blockEnergy f n J)) := by unfold blockBound blockEnergy; ring
      _ ≤ T^2 * ((3*δ) * (q / blockNum n + blockEnergy f n J)) := by
        gcongr; linarith
      _ = _ := by ring
  have h5 : ∑ J ∈ goodBlocks f n, (q / blockNum n + blockEnergy f n J) ≤ q + D := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun J _ _ =>
      add_nonneg (by positivity) (blockEnergy_nonneg f n J)).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_blockEnergy h hn, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ hK.ne']
  have h6 : δ * q = (n:ℝ)^(-(1/50):ℝ) := by rw [hδ, hq, ← Real.rpow_add hn']; norm_num
  calc _ ≤ T^2 * (3*δ) * ∑ J ∈ goodBlocks f n, (q / blockNum n + blockEnergy f n J) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum h1
    _ ≤ T^2 * (3*δ) * ((1+D) * q) := by
        gcongr
        nlinarith
    _ = _ := by rw [← h6]; ring

/-- The bad blocks contribute o(n^{1/3}). -/
theorem bad_sum (h : H1Density f) : Tendsto (fun n : ℕ =>
    ∑ J ∈ Finset.range (blockNum n) \ goodBlocks f n,
      ((n:ℝ)^(1/75:ℝ) / blockNum n + blockEnergy f n J)) atTop (𝓝 0) := by
  set D := ∫ x in (0:ℝ)..1, deriv f x ^ 2 with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let N (n : ℕ) := Finset.range (blockNum n) \ goodBlocks f n
  have hN {n J : ℕ} (hJ : J ∈ N n) : J < blockNum n ∧ (n:ℝ)^(-(1/30):ℝ) < blockEnergy f n J := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hJ
    exact ⟨Finset.mem_range.mp h1, not_le.mp fun h3 => h2 (Finset.mem_filter.mpr ⟨h1, h3⟩)⟩
  -- the number of bad blocks
  have hcard {n : ℕ} (hn : 0 < n) :
      ((N n).card : ℝ) / blockNum n ≤ 2 * D * (n:ℝ)^(-(1/30):ℝ) := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : ((N n).card : ℝ) * (n:ℝ)^(-(1/30):ℝ) ≤ D := by
      rw [← nsmul_eq_mul, hD, ← sum_blockEnergy h hn]
      refine (Finset.card_nsmul_le_sum _ _ _ fun J hJ => (hN hJ).2.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun J _ _ =>
        blockEnergy_nonneg f n J
    calc _ = ((N n).card : ℝ) * (blockNum n : ℝ)⁻¹ := rfl
      _ ≤ ((N n).card : ℝ) * (2 * (n:ℝ)^(-(1/15):ℝ)) := by gcongr; exact inv_blockNum_le hn
      _ = 2 * (((N n).card : ℝ) * (n:ℝ)^(-(1/30):ℝ)) * (n:ℝ)^(-(1/30):ℝ) := by
        rw [show (-(1/15):ℝ) = -(1/30) + -(1/30) by norm_num, Real.rpow_add hn']; ring
      _ ≤ _ := by gcongr
  -- the first part
  have t1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/75:ℝ) * (((N n).card : ℝ) / blockNum n))
      atTop (𝓝 0) := by
    have := (pow_tendsto_zero (a := -(1/50)) (by norm_num)).const_mul (2*D)
    rw [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ this
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    calc _ ≤ (n:ℝ)^(1/75:ℝ) * (2 * D * (n:ℝ)^(-(1/30):ℝ)) := by gcongr; exact hcard hn
      _ = 2 * D * (n:ℝ)^(1/75 + -(1/30):ℝ) := by rw [Real.rpow_add hn']; ring
      _ = _ := by norm_num
  -- the second part
  let U (n : ℕ) : Set ℝ := ⋃ J ∈ N n, Ioc (ends n J) (ends n (J+1))
  have hU (n : ℕ) : U n ⊆ Ioc 0 1 := iUnion₂_subset fun J hJ =>
    Ioc_subset_Ioc (ends_nonneg n J) (ends_le_one (hN hJ).1)
  have hi : IntegrableOn (fun x => deriv f x ^ 2) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.sq
  have t2 : Tendsto (fun n => ∑ J ∈ N n, blockEnergy f n J) atTop (𝓝 0) := by
    have hvol (n : ℕ) (hn : 0 < n) : (volume.restrict (Ioc (0:ℝ) 1)) (U n) ≤
        ENNReal.ofReal (2 * D * (n:ℝ)^(-(1/30):ℝ)) := by
      refine (Measure.restrict_apply_le _ _).trans ((measure_biUnion_finset_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (blockNum n : ℝ)⁻¹) fun J _ => ?_).trans ?_))
      · rw [Real.volume_Ioc]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        simp only [ends]; push_cast; ring
      · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hcard hn)
    have h1 := (pow_tendsto_zero (a := -(1/30)) (by norm_num)).const_mul (2*D)
    rw [mul_zero] at h1
    have h2 : Tendsto ((volume.restrict (Ioc (0:ℝ) 1)) ∘ U) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ENNReal.tendsto_ofReal h1) (Eventually.of_forall fun _ => zero_le)
        ((eventually_gt_atTop 0).mono hvol)
    refine (hi.tendsto_setIntegral_nhds_zero h2).congr fun n => ?_
    have hUm : MeasurableSet (U n) := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc
    rw [Measure.restrict_restrict hUm, inter_eq_left.mpr (hU n),
      integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) ?_ fun J hJ => hi.mono_set
        ((subset_biUnion_of_mem (u := fun J => Ioc (ends n J) (ends n (J+1))) hJ).trans (hU n))]
    · exact Finset.sum_congr rfl fun J _ =>
        (intervalIntegral.integral_of_le (ends_mono n J.le_succ)).symm
    · intro i _ j _ hij
      refine disjoint_left.mpr fun x hx hx' => ?_
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact hx'.1.not_ge (hx.2.trans (ends_mono n h'))
      · exact hx.1.not_ge (hx'.2.trans (ends_mono n h'))
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine t3.congr fun n => ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  ring

end OracleCount.AlmostSure
