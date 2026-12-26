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

variable {f v : ℝ → ℝ} {M α β δ κ : ℝ} {n T k J J0 J1 : ℕ}

/-- The cut-off level. -/
def level (M δ : ℝ) : ℝ := (M/δ)^2 + M

theorem level_nonneg (hM : 0 ≤ M) : 0 ≤ level M δ := by unfold level; positivity

/-- The upper bound for n times the risk, in the scale of the theorem. -/
theorem scaled_le {a c : ℝ} (hn : 0 < n) (h : n * a ≤ (n:ℝ)^(1/3:ℝ)*c) :
    (n:ℝ)^(2/3:ℝ) * a ≤ c := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [scaled_eq hn, div_le_iff₀ (by positivity)]
  linarith

namespace VDens
variable (h : VDens f M v)
include h

theorem M_pos : 0 < M := by
  have h1 := h.mass_le zero_le_one
  rw [h.prim_one, prim_zero] at h1
  linarith

/-- A partition of one block with a risk linear in the variation. -/
theorem cut_block (hn : 0 < n) (hT : 0 < T) (hδ : 0 < δ) (hJ : J < blocks T n) :
    Fits (iidLaw (densLaw f) n) f ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n) (T * level M δ +
      T*δ*(blocks T n * (v (((J:ℝ)+1)/blocks T n) - v ((J:ℝ)/blocks T n)))) := by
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
  have hsub : Icc z e ⊆ Icc 0 1 := Icc_subset_Icc hz he
  let τ := M/(T*δ*N)
  have hτ : 0 < τ := by positivity
  refine (cut_fits (d := n*τ^2) hτ hM.le hze (h.mono_v.mono hsub)
    (fun x hx y hy => h.var x (hsub hx) y (hsub hy)) fun a b ha hab hb hf =>
      (h.bin_fit hn (hz.trans ha) hab (hb.trans he) hf).mono ?_).mono ?_
  · exact add_le_add le_rfl ((div_le_iff₀ (sub_pos.mpr hab)).mpr (h.mass_le hab.le))
  have h3 : (n:ℝ) ≤ (N*T)^3 := by
    have h4 := pow_le_pow_left₀ (by positivity) (blocks_mul_ge hT n) 3
    rwa [← Real.rpow_natCast ((n:ℝ)^(1/3:ℝ)), ← Real.rpow_mul hn'.le,
      show (1/3:ℝ)*(3:ℕ) = 1 by norm_num, Real.rpow_one] at h4
  have h5 : n*τ^2*(e-z) ≤ T*(M/δ)^2 := by
    rw [hw]
    calc _ ≤ (N*T)^3*τ^2*(1/N) := by gcongr
      _ = _ := by simp only [τ]; field_simp
  have h6 : M*((v e - v z)/τ) = T*δ*(N*(v e - v z)) := by simp only [τ]; field_simp
  have h8 : M ≤ T*M := le_mul_of_one_le_left hM.le hT'
  simp only [level]
  linarith

/-- The better of the two partitions in one block. -/
theorem block_fit (hn : 0 < n) (hT : 0 < T) (hk : 0 < k) (hδ : 0 < δ) (hJ : J < blocks T n) :
    Fits (iidLaw (densLaw f) n) f ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n)
      (min (blockRisk f n (blocks T n) (T*k) J) (T * level M δ) +
        T*δ*(blocks T n * (v (((J:ℝ)+1)/blocks T n) - v ((J:ℝ)/blocks T n)))) := by
  have hN := blocks_pos hT hn
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set N := blocks T n
  have h0 : 0 ≤ T*δ*(N * (v (((J:ℝ)+1)/N) - v ((J:ℝ)/N))) := by
    have h1 := block_end_le hJ
    have h2 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    have := (abs_nonneg _).trans
      (h.var _ ⟨by positivity, h2.trans h1⟩ _ ⟨by positivity, h1⟩ h2)
    positivity
  rcases le_total (blockRisk f n N (T*k) J) (T * level M δ) with h1 | h1
  · have key (X : Fin n → ℝ) : ∃ C, Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N) C ∧
        lossOf f X C = blockOpt f X N (T*k) J / n := by
      obtain ⟨C, hC, hl⟩ := opt_patch f X hN hm J (T*k)
      rw [node_first, node_end N J hm] at hC
      refine ⟨C, hC, ?_⟩
      change _ = blockOpt f X N (T*k) J at hl
      rw [← hl, mul_div_cancel_left₀ _ hn']
    choose C hC hl using key
    refine ⟨C, ae_of_all _ hC, ?_, ?_⟩
    · simp only [hl]; exact (h.opt_integrable hn hm hJ).div_const _
    · simp only [hl]
      rw [integral_div, mul_div_cancel₀ _ hn', min_eq_left h1]
      exact le_add_of_nonneg_right h0
  · rw [min_eq_right h1]; exact h.cut_block hn hT hδ hJ

/-- All blocks between two numbers. -/
theorem mid_fits (hn : 0 < n) (hT : 0 < T) (hk : 0 < k) (hδ : 0 < δ) (h01 : J0 ≤ J1)
    (h1 : J1 ≤ blocks T n) :
    Fits (iidLaw (densLaw f) n) f ((J0:ℝ)/blocks T n) ((J1:ℝ)/blocks T n)
      (∑ J ∈ Finset.Ico J0 J1, min (blockRisk f n (blocks T n) (T*k) J) (T * level M δ) +
        T*δ*(blocks T n * (v 1 - v 0))) := by
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  refine (fits_blocks h01 fun J _ hJ =>
    h.block_fit hn hT hk hδ (hJ.trans_le h1)).mono ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := Finset.sum_Ico_sub (fun J : ℕ => v ((J:ℝ)/blocks T n)) h01
  simp only [Nat.cast_add, Nat.cast_one] at h2
  rw [h2]
  have h3 : (J0:ℝ)/blocks T n ≤ (J1:ℝ)/blocks T n := by gcongr
  have h4 : (J1:ℝ)/blocks T n ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast h1)
  have h5 : 0 ≤ (J0:ℝ)/blocks T n := by positivity
  have h6 := h.mono_v ⟨h5, h3.trans h4⟩ ⟨zero_le_one, le_rfl⟩ (h3.trans h4)
  have h7 := h.mono_v ⟨le_rfl, zero_le_one⟩ ⟨h5, h3.trans h4⟩ h5
  have h8 := h.mono_v ⟨h5.trans h3, h4⟩ ⟨zero_le_one, le_rfl⟩ h4
  gcongr

/-- The limit for T = k = q large, on a set. -/
theorem cut_limit_on (hκ : 0 ≤ κ) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun q : ℕ =>
      (∫ x, S.indicator (fun x => min (pointRisk f q q x) (q*κ)) x ∂unitVol) / q) atTop
      (𝓝 (∫ x, S.indicator (fun x => min (sharpC * rate f x) κ) x ∂unitVol)) := by
  simp_rw [← integral_div]
  refine tendsto_integral_of_dominated_convergence (fun _ => κ) (fun q => ?_)
    (integrable_const κ) (fun q => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact ((((h.pointRisk_measurable q q).min measurable_const).indicator hS).div_const
      _).aestronglyMeasurable
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have h1 := h.pointRisk_nonneg q q x
      rw [Real.norm_of_nonneg (div_nonneg (le_min h1 (by positivity)) (Nat.cast_nonneg _))]
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) hκ ((min_le_right _ _).trans_eq (mul_comm _ _))
    · rw [indicator_of_notMem hx]; simpa using hκ
  · by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      have h1 := (modelRisk_tendsto (abs_nonneg (deriv f x)) (h.nonneg x)).min
        (tendsto_const_nhds (x := κ))
      rw [mul_comm |deriv f x|] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with q hq
      have hq' : (0:ℝ) < q := by exact_mod_cast hq
      rw [← min_div_div_right hq'.le, mul_div_cancel_left₀ _ hq'.ne']
      rfl
    · simp only [indicator_of_notMem hx, zero_div]; exact tendsto_const_nhds

/-- **The upper bound for the blocks inside [α,β].** -/
theorem mid_upper (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, Fits (iidLaw (densLaw f) n) f
      ((⌈α*blocks q n⌉₊:ℝ)/blocks q n) ((⌊β*blocks q n⌋₊:ℝ)/blocks q n)
      ((n:ℝ)^(1/3:ℝ)*(sharpC * (∫ x in α..β, rate f x) + ε)) := by
  have hV : 0 ≤ v 1 - v 0 := (abs_nonneg _).trans
    (h.var 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one)
  let δ := ε/(2*(v 1 - v 0 + 1))
  have hδ : 0 < δ := by positivity
  have hδV : δ*(v 1 - v 0) ≤ ε/2 := by
    have : δ*(v 1 - v 0 + 1) = ε/2 := by simp only [δ]; field_simp
    linarith
  have hκ := level_nonneg (δ := δ) h.M_pos.le
  have hS := measurableSet_Icc (a := α) (b := β)
  have e1 := integral_part hα hαβ.le hβ (rate f)
  have h1 : ∫ x, (Icc α β).indicator (fun x => min (sharpC * rate f x) (level M δ)) x ∂unitVol ≤
      sharpC * ∫ x in α..β, rate f x := by
    rw [← e1, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
      ((h.rate_integrable.indicator hS).const_mul _) (ae_of_all _ fun x => ?_)
    · exact indicator_nonneg (fun x _ => le_min (mul_nonneg sharpC_nonneg (h.rate_nonneg x)) hκ) x
    · by_cases hx : x ∈ Icc α β
      · simp only [indicator_of_mem hx]; exact min_le_left _ _
      · simp only [indicator_of_notMem hx, mul_zero, le_refl]
  obtain ⟨q, h2, hq⟩ := (((h.cut_limit_on hκ hS).eventually_lt_const
    (h1.trans_lt (lt_add_of_pos_right _ (half_pos hε)))).and (eventually_gt_atTop 0)).exists
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h3 := h.mid_average (α := α) hq hq hβ (by positivity : 0 ≤ q * level M δ)
  have h4 := (blocks_ratio q).mul (h3.add_const (q*δ*(v 1 - v 0)))
  have h5 : 1/(q:ℝ) * ((∫ x, (Icc α β).indicator
      (fun x => min (pointRisk f q q x) (q * level M δ)) x ∂unitVol) + q*δ*(v 1 - v 0)) <
        sharpC * (∫ x in α..β, rate f x) + ε := by
    have : 1/(q:ℝ) * ((∫ x, (Icc α β).indicator
      (fun x => min (pointRisk f q q x) (q * level M δ)) x ∂unitVol) + q*δ*(v 1 - v 0)) =
        (∫ x, (Icc α β).indicator
          (fun x => min (pointRisk f q q x) (q * level M δ)) x ∂unitVol)/q + δ*(v 1 - v 0) := by
      field_simp
    linarith
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hq)
  refine ⟨q, hq, ?_⟩
  filter_upwards [h4.eventually_lt_const h5, eventually_gt_atTop 0,
    (hNt.atTop_mul_const (sub_pos.mpr hαβ)).eventually_ge_atTop 1] with n h6 hn h7
  have hN := blocks_pos hq hn
  have hN' : (0:ℝ) < blocks q n := by exact_mod_cast hN
  have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  simp only [Function.comp] at h7
  have h01 : ⌈α*blocks q n⌉₊ ≤ ⌊β*blocks q n⌋₊ := by
    refine Nat.le_floor ?_
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ α*blocks q n)]
  have h8 : ⌊β*blocks q n⌋₊ ≤ blocks q n :=
    (Nat.floor_le_floor (mul_le_of_le_one_left hN'.le hβ)).trans_eq (Nat.floor_natCast _)
  refine (h.mid_fits hn hq hq hδ h01 h8).mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h6.le ht.le)
  rw [innerBlocks]
  field_simp

/-- **The upper bound.** -/
theorem upper (hi : ∀ n : ℕ, 1 ≤ n → Integrable (oracleLoss f) (iidLaw (densLaw f) n))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
        sharpC * (∫ x, rate f x ∂unitVol) + ε := by
  obtain ⟨q, hq, h1⟩ := h.mid_upper le_rfl zero_lt_one le_rfl hε
  filter_upwards [h1, eventually_gt_atTop 0] with n h2 hn
  have hN : (blocks q n:ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hq hn).ne'
  rw [zero_mul, Nat.ceil_zero, Nat.cast_zero, zero_div, one_mul, Nat.floor_natCast,
    div_self hN, intervalIntegral.integral_of_le zero_le_one] at h2
  obtain ⟨C, c1, c2, c3⟩ := h2
  refine scaled_le hn (le_trans ?_ c3)
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (hi n hn) c2 ?_) (Nat.cast_nonneg n)
  filter_upwards [c1] with X hC
  have hP : FreePartition (C X) := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  exact (oracleLoss_le f X hP).trans_eq (h.histLoss_eq hP X)

end VDens
end OracleCount.JumpRisk
