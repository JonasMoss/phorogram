module

public import JumpRisk.Oracle.Cut
public import SharpRisk.UpperBound

/-! # The upper bound for bounded variation

In each block the partition is either the best mesh partition or a partition cut by variation. The
second kind has a risk that is linear in the variation, with a small factor. So the mesh risk can
be cut off at a constant, and the limit of the average exists by dominated convergence. No block
needs a separate treatment, also not those with jumps. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f v : ℝ → ℝ} {M δ : ℝ} {n T k J : ℕ}

/-- The cut-off level. -/
def level (M δ : ℝ) : ℝ := (M/δ)^2 + M

theorem level_nonneg (hM : 0 ≤ M) : 0 ≤ level M δ := by unfold level; positivity

namespace VDens
variable (h : VDens f M v)
include h

theorem M_pos : 0 < M := by
  have h1 := h.mass_le zero_le_one
  rw [h.prim_one, prim_zero] at h1
  linarith

/-- A partition of one block with a risk linear in the variation. -/
theorem cut_block (hn : 0 < n) (hT : 0 < T) (hδ : 0 < δ) (hJ : J < blocks T n) :
    ∃ C, Patch (fun _ => True) ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n) C ∧
      Integrable (fun X => lossOf f X C) (iidLaw (densLaw f) n) ∧
      n * ∫ X, lossOf f X C ∂iidLaw (densLaw f) n ≤ T * level M δ +
        T*δ*(blocks T n * (v (((J:ℝ)+1)/blocks T n) - v ((J:ℝ)/blocks T n))) := by
  have hM := h.M_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := by linarith
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  set N := (blocks T n:ℝ)
  set z := (J:ℝ)/N
  set e := ((J:ℝ)+1)/N
  have hz : 0 ≤ z := by positivity
  have he : e ≤ 1 := block_end_le hJ
  have hw : e - z = 1/N := by simp only [z, e]; ring
  have hze : z ≤ e := by linarith [(by positivity : 0 < 1/N)]
  have hsub : Ioo z e ⊆ Icc 0 1 := fun x hx => ⟨hz.trans hx.1.le, hx.2.le.trans he⟩
  have hv : 0 ≤ v e - v z :=
    (abs_nonneg _).trans (h.var z ⟨hz, hze.trans he⟩ e ⟨hz.trans hze, he⟩ hze)
  let τ := M/(T*δ*N)
  have hτ : 0 < τ := by positivity
  let m := ⌊(v e - v z)/τ⌋₊
  obtain ⟨C, hC, iC, bC⟩ := cut (τ := τ) h.toBDens hn he m z (v z) hz hze (h.mono_v.mono hsub)
    (fun x hx y hy hxy => h.var x (hsub hx) y (hsub hy) hxy) fun x hx =>
      ⟨h.mono_v ⟨hz, hze.trans he⟩ (hsub hx) hx.1.le, by
        have h1 := h.mono_v (hsub hx) ⟨hz.trans hze, he⟩ hx.2.le
        have h2 := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one ((v e - v z)/τ))
        change v x ≤ v z + ((m:ℝ)+1)*τ
        linarith⟩
  refine ⟨C, hC, iC, bC.trans ?_⟩
  have h3 : (n:ℝ) ≤ (N*T)^3 := by
    have h4 := pow_le_pow_left₀ (by positivity) (blocks_mul_ge hT n) 3
    rwa [← Real.rpow_natCast ((n:ℝ)^(1/3:ℝ)), ← Real.rpow_mul hn'.le,
      show (1/3:ℝ)*(3:ℕ) = 1 by norm_num, Real.rpow_one] at h4
  have h5 : n*τ^2*(e-z) ≤ T*(M/δ)^2 := by
    rw [hw]
    calc _ ≤ (N*T)^3*τ^2*(1/N) := by gcongr
      _ = _ := by simp only [τ]; field_simp
  have h6 : M*m ≤ T*δ*(N*(v e - v z)) := by
    have h7 : (m:ℝ) ≤ (v e - v z)/τ := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_left h7 hM.le).trans_eq ?_
    simp only [τ]; field_simp
  have h8 : M ≤ T*M := le_mul_of_one_le_left hM.le hT'
  simp only [level]
  linarith

/-- The oracle risk is at most the sum of the cut-off mesh risks, up to a small error. -/
theorem risk_le (hi : Integrable (oracleLoss f) (iidLaw (densLaw f) n)) (hn : 0 < n)
    (hT : 0 < T) (hk : 0 < k) (hδ : 0 < δ) :
    n * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
      ∑ J ∈ Finset.range (blocks T n), min (blockRisk f n (blocks T n) (T*k) J) (T * level M δ) +
        T*δ*(blocks T n * (v 1 - v 0)) := by
  have hN := blocks_pos hT hn
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hK : 0 ≤ T * level M δ := mul_nonneg (Nat.cast_nonneg _) (level_nonneg h.M_pos.le)
  set N := blocks T n
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let w (J : ℕ) : ℝ := v (((J:ℝ)+1)/N) - v ((J:ℝ)/N)
  have hw : ∀ J < N, 0 ≤ w J := fun J hJ => by
    have h1 := block_end_le hJ
    have h2 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    exact (abs_nonneg _).trans (h.var _ ⟨by positivity, h2.trans h1⟩ _ ⟨by positivity, h1⟩ h2)
  have key : ∀ J < N, ∃ W : (Fin n → ℝ) → ℝ, Integrable W (iidLaw (densLaw f) n) ∧
      (∫ X, W X ∂iidLaw (densLaw f) n) ≤
        min (blockRisk f n N (T*k) J) (T * level M δ) + T*δ*(N * w J) ∧
      ∀ X, ∃ C, Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N) C ∧ n * lossOf f X C = W X := by
    intro J hJ
    have h0 : 0 ≤ T*δ*(N * w J) := by have := hw J hJ; positivity
    rcases le_total (blockRisk f n N (T*k) J) (T * level M δ) with h1 | h1
    · refine ⟨fun X => blockOpt f X N (T*k) J, h.opt_integrable hn hm hJ, ?_, fun X => ?_⟩
      · rw [min_eq_left h1]; exact le_add_of_nonneg_right h0
      · obtain ⟨C, hC, hl⟩ := opt_patch f X hN hm J (T*k)
        rw [node_first, node_end N J hm] at hC
        exact ⟨C, hC, hl⟩
    · obtain ⟨C, hC, iC, bC⟩ := h.cut_block hn hT hδ hJ
      refine ⟨fun X => n * lossOf f X C, iC.const_mul _, ?_, fun X => ⟨C, hC, rfl⟩⟩
      rw [min_eq_right h1, integral_const_mul]
      exact bC
  choose! W iW bW cW using key
  have hs : ∀ J ∈ Finset.range N, Integrable (W J) (iidLaw (densLaw f) n) :=
    fun J hJ => iW J (Finset.mem_range.mp hJ)
  have h1 : ∀ X, n * oracleLoss f X ≤ ∑ J ∈ Finset.range N, W J X := fun X => by
    obtain ⟨C, hC, hl⟩ := join_patch (W := fun J => W J X) N fun J hJ => cW J hJ X
    rw [div_self hN'] at hC
    have hP : FreePartition C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
    rw [← hl, ← h.histLoss_eq hP X]
    exact mul_le_mul_of_nonneg_left (oracleLoss_le f X hP) (Nat.cast_nonneg n)
  rw [← integral_const_mul]
  refine (integral_mono (hi.const_mul _) (integrable_finsetSum _ hs) h1).trans ?_
  rw [integral_finsetSum _ hs]
  refine (Finset.sum_le_sum fun J hJ => bW J (Finset.mem_range.mp hJ)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 3
  have h2 := Finset.sum_range_sub (fun J : ℕ => v ((J:ℝ)/N)) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hN'] at h2
  exact h2

/-- The limit for T = k = q large. -/
theorem cut_limit {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun q : ℕ => (∫ x, min (pointRisk f q q x) (q*κ) ∂unitVol) / q) atTop
      (𝓝 (∫ x, min (sharpC * rate f x) κ ∂unitVol)) := by
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun q => ?_)
    (integrable_const κ) (fun q => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (((h.pointRisk_measurable q q).min measurable_const).div_const _).aestronglyMeasurable
  · have h1 := h.pointRisk_nonneg q q x
    rw [Real.norm_of_nonneg (div_nonneg (le_min h1 (by positivity)) (Nat.cast_nonneg _))]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hκ ((min_le_right _ _).trans_eq (mul_comm _ _))
  · have h1 := (modelRisk_tendsto (abs_nonneg (deriv f x)) (h.nonneg x)).min
      (tendsto_const_nhds (x := κ))
    rw [mul_comm |deriv f x|] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [← min_div_div_right hq'.le, mul_div_cancel_left₀ _ hq'.ne']
    rfl

/-- **The upper bound.** -/
theorem upper (hi : ∀ n : ℕ, 1 ≤ n → Integrable (oracleLoss f) (iidLaw (densLaw f) n))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
        sharpC * (∫ x, rate f x ∂unitVol) + ε := by
  have hV : 0 ≤ v 1 - v 0 := (abs_nonneg _).trans
    (h.var 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one)
  let δ := ε/(2*(v 1 - v 0 + 1))
  have hδ : 0 < δ := by positivity
  have hδV : δ*(v 1 - v 0) ≤ ε/2 := by
    have : δ*(v 1 - v 0 + 1) = ε/2 := by simp only [δ]; field_simp
    linarith
  have hκ := level_nonneg (δ := δ) h.M_pos.le
  have h1 : ∫ x, min (sharpC * rate f x) (level M δ) ∂unitVol ≤
      sharpC * ∫ x, rate f x ∂unitVol := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (h.rate_integrable.const_mul _)
      (ae_of_all _ fun x => min_le_left _ _)
    exact le_min (mul_nonneg sharpC_nonneg (h.rate_nonneg x)) hκ
  obtain ⟨q, h2, hq⟩ := (((h.cut_limit hκ).eventually_lt_const
    (h1.trans_lt (lt_add_of_pos_right _ (half_pos hε)))).and (eventually_gt_atTop 0)).exists
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h3 := h.average hq hq MeasurableSet.univ (P := fun _ _ => True)
    (ae_of_all _ fun _ _ => Eventually.of_forall fun _ => trivial)
    (by positivity : 0 ≤ q * level M δ)
  simp only [indicator_univ, ite_true] at h3
  have h4 := (blocks_ratio q).mul (h3.add_const (q*δ*(v 1 - v 0)))
  have h5 : 1/(q:ℝ) * ((∫ x, min (pointRisk f q q x) (q * level M δ) ∂unitVol) +
      q*δ*(v 1 - v 0)) < sharpC * (∫ x, rate f x ∂unitVol) + ε := by
    have : 1/(q:ℝ) * ((∫ x, min (pointRisk f q q x) (q * level M δ) ∂unitVol) +
      q*δ*(v 1 - v 0)) = (∫ x, min (pointRisk f q q x) (q * level M δ) ∂unitVol)/q +
        δ*(v 1 - v 0) := by field_simp
    linarith
  filter_upwards [h4.eventually_lt_const h5, eventually_gt_atTop 0] with n h6 hn
  have hN := blocks_pos hq hn
  have hN' : (0:ℝ) < blocks q n := by exact_mod_cast hN
  rw [scaled_eq hn]
  refine le_trans ?_ h6.le
  rw [step_integral (fun J => min (blockRisk f n (blocks q n) (q*q) J) (q * level M δ)) hN]
  refine (div_le_div_of_nonneg_right (h.risk_le (hi n hn) hn hq hq hδ) (by positivity)).trans_eq ?_
  field_simp

end VDens
end OracleCount.JumpRisk
