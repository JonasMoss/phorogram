module

public import JumpRisk.Line.Tail

/-! # The blocks inside a part of [0,1]

The upper bound for [0,1] uses for every block the better of two partitions. Here this is done for
the blocks inside [α,β] only. The bound is the constant times the integral over [α,β]. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open GeneralPilot hiding bias
open SharpRisk

variable {f : ℝ → ℝ} {n J0 J1 : ℕ}

theorem fits_blocks {P : Measure (Fin n → ℝ)} {N : ℕ} {c : ℕ → ℝ} (h01 : J0 ≤ J1)
    (h : ∀ J, J0 ≤ J → J < J1 → Fits P f ((J:ℝ)/N) (((J:ℝ)+1)/N) (c J)) :
    Fits P f ((J0:ℝ)/N) ((J1:ℝ)/N) (∑ J ∈ Finset.Ico J0 J1, c J) := by
  induction J1, h01 using Nat.le_induction with
  | base => simpa using fits_empty P f ((J0:ℝ)/N)
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top hj]
    have h1 := (ih fun J a b => h J a (b.trans j.lt_succ_self)).join (h j hj j.lt_succ_self)
      (by gcongr) (by gcongr; linarith)
    exact_mod_cast h1

/-- The integral over a part of [0,1]. -/
theorem integral_part {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (u : ℝ → ℝ) :
    ∫ x, (Icc α β).indicator u x ∂unitVol = ∫ x in α..β, u x := by
  rw [integral_indicator measurableSet_Icc, unitVol, Measure.restrict_restrict measurableSet_Icc,
    intervalIntegral.integral_of_le hαβ]
  refine setIntegral_congr_set ?_
  have : Ioc α β = Ioc α β ∩ Ioc 0 1 := (inter_eq_left.mpr (Ioc_subset_Ioc hα hβ)).symm
  rw [this]
  exact Ioc_ae_eq_Icc.symm.inter EventuallyEqSet.rfl

/-- The blocks inside [α,β]. -/
def innerBlocks (α β : ℝ) (N : ℕ) : Finset ℕ := Finset.Ico ⌈α*N⌉₊ ⌊β*N⌋₊

/-- The block of a point of [α,β] lies inside [α,β] in the end. -/
theorem ae_inner {T : ℕ} (hT : 0 < T) (α β : ℝ) : ∀ᵐ x ∂unitVol, x ∈ Icc α β →
    ∀ᶠ n in atTop, ⌊(blocks T n:ℝ)*x⌋₊ ∈ innerBlocks α β (blocks T n) := by
  have hNt := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (blocks_atTop hT)
  have hne (c : ℝ) : ∀ᵐ x ∂unitVol, x ≠ c := ae_restrict_of_ae (Measure.ae_ne volume c)
  filter_upwards [hne α, hne β, ae_Ioo] with x h1 h2 h0 hx
  have ha : 0 < x - α := sub_pos.mpr (hx.1.lt_of_ne' h1)
  have hb : 0 < β - x := sub_pos.mpr (hx.2.lt_of_ne h2)
  filter_upwards [(hNt.atTop_mul_const ha).eventually_ge_atTop 1,
    (hNt.atTop_mul_const hb).eventually_ge_atTop 1] with n h3 h4
  simp only [Function.comp] at h3 h4
  rw [innerBlocks, Finset.mem_Ico]
  constructor
  · refine Nat.ceil_le.mpr ?_
    linarith [Nat.lt_floor_add_one ((blocks T n:ℝ)*x)]
  · refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    push_cast
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) (blocks T n)) h0.1.le)]

end OracleCount.JumpRisk.OnLine

namespace OracleCount.JumpRisk.VDens
open GeneralPilot hiding bias
open SharpRisk OnLine

variable {f v : ℝ → ℝ} {M α β δ κ : ℝ} {n T k J J0 J1 : ℕ} (h : VDens f M v)
include h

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
  · obtain ⟨C, hC, iC, bC⟩ := h.cut_block hn hT hδ hJ
    rw [min_eq_right h1]
    exact ⟨fun _ => C, ae_of_all _ fun _ => hC, iC, bC⟩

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

/-- The average over the blocks inside [α,β]. -/
theorem mid_average (hT : 0 < T) (hk : 0 < k) (hβ : β ≤ 1) (hκ : 0 ≤ κ) :
    Tendsto (fun n : ℕ => (∑ J ∈ innerBlocks α β (blocks T n),
      min (blockRisk f n (blocks T n) (T*k) J) κ)/blocks T n) atTop
        (𝓝 (∫ x, (Icc α β).indicator (fun x => min (pointRisk f T k x) κ) x ∂unitVol)) := by
  classical
  have h1 := h.average hT hk (measurableSet_Icc (a := α) (b := β))
    (P := fun n J => J ∈ innerBlocks α β (blocks T n)) (K := κ) (ae_inner hT α β) hκ
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have h2 : ∑ J ∈ innerBlocks α β (blocks T n), min (blockRisk f n (blocks T n) (T*k) J) κ =
      ∑ J ∈ Finset.range (blocks T n), if J ∈ innerBlocks α β (blocks T n) then
        min (blockRisk f n (blocks T n) (T*k) J) κ else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
    intro J hJ
    have h3 : β*blocks T n ≤ blocks T n := mul_le_of_le_one_left hN'.le hβ
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hJ).2.trans_le
      ((Nat.floor_le_floor h3).trans_eq (Nat.floor_natCast _)))
  rw [h2, ← step_integral _ hN]
  refine integral_congr_ae ?_
  filter_upwards [ae_Ioo] with x hx
  by_cases hxS : x ∈ Icc α β
  · rw [indicator_of_mem hxS]; congr
  · rw [indicator_of_notMem hxS, ite_eq_right]
    intro hJ
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp hJ
    have h0 : 0 ≤ (blocks T n:ℝ)*x := mul_nonneg hN'.le hx.1.le
    have h5 := (Nat.ceil_le.mp h3).trans (Nat.floor_le h0)
    have h6 := (Nat.le_floor_iff' (Nat.succ_ne_zero _)).mp (Nat.succ_le_of_lt h4)
    push_cast at h6
    refine hxS ⟨?_, ?_⟩
    · exact le_of_mul_le_mul_right (h5.trans_eq (mul_comm _ _)) hN'
    · exact le_of_mul_le_mul_right (((mul_comm _ _).trans_lt
        (Nat.lt_floor_add_one _)).le.trans h6) hN'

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

end OracleCount.JumpRisk.VDens
