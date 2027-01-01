module

public import SquareRisk.Block.Limit

/-! # Only the values on (0,1] matter

The law, the losses and the slopes of f at points of (0,1) are those of `cut f`, which is f on (0,1]
and 0 elsewhere. So `squareBlock` follows from `slope_block` for `cut f`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {n N m J : ℕ} {l r x d : ℝ}

/-! ### The density set to 0 outside of (0,1] -/

/-- f on (0,1], and 0 elsewhere. -/
def cut (f : ℝ → ℝ) : ℝ → ℝ := (Ioc 0 1).indicator f

theorem cut_eq (hx : x ∈ Ioc (0:ℝ) 1) : cut f x = f x := indicator_of_mem hx f

theorem cut_ae : cut f =ᵐ[unitVol] f :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => cut_eq hx

/-- Integrals over parts of [0,1] do not change. -/
theorem cut_integral (F : ℝ → ℝ → ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    ∫ y in l..r, F (cut f y) y = ∫ y in l..r, F (f y) y := by
  rw [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr]
  exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
    simp only [cut_eq (f := f) ⟨hl.trans_lt hy.1, hy.2.trans hr⟩]

/-- **The density set to 0 outside of (0,1]** has integrable powers on the line. -/
theorem _root_.OracleCount.SquareRisk.QDens.cut (h : QDens f) : LDens (cut f) := by
  have hp {k : ℕ} (hk : k ≠ 0) (hi : Integrable (fun x => f x ^ k) unitVol) :
      Integrable fun x => Block.cut f x ^ k := by
    refine ((integrable_indicator_iff measurableSet_Ioc).mpr hi).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [Block.cut, hx, hk]
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have h2 : MemLp f 2 unitVol := h.four.mono_exponent (by norm_num)
  have h1 : Integrable (fun x => f x ^ 1) unitVol := by
    simpa using h2.integrable (by norm_num)
  refine ⟨h.meas.indicator measurableSet_Ioc, fun x => indicator_nonneg (fun _ _ => h.nonneg _) x,
    by simpa using hp one_ne_zero h1, hp two_ne_zero h2.integrable_sq, hp four_ne_zero ?_, ?_⟩
  · have := h.four.integrable_norm_pow four_ne_zero
    exact this.congr (ae_of_all _ fun x => by simp [abs_of_nonneg (h.nonneg x)])
  · exact (cut_integral (fun u _ => u) le_rfl zero_le_one le_rfl).trans h.mass

theorem cut_law (f : ℝ → ℝ) : densLaw (cut f) = densLaw f :=
  withDensity_congr_ae (cut_ae.mono fun _ hx => congrArg ENNReal.ofReal hx)

theorem cut_prim (hx0 : 0 ≤ x) (hx : x ≤ 1) : prim (cut f) x = prim f x :=
  cut_integral (fun u _ => u) le_rfl hx0 hx

theorem cut_bias (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : bias (cut f) l r = bias f l r := by
  rw [bias, bias, cut_prim hl (hlr.trans hr), cut_prim (hl.trans hlr) hr]
  exact cut_integral (fun u _ => (u - _)^2) hl hlr hr

theorem cut_binLoss (X : Fin n → ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    binLossOf (cut f) X l r = binLossOf f X l r :=
  cut_integral (fun u _ => (u - _)^2) hl hlr hr

theorem cut_opt (X : Fin n → ℝ) (hm : 0 < m) (hJ : J < N) :
    blockOpt (cut f) X N m J = blockOpt f X N m J := by
  refine opt_congr fun i j hij hj => ?_
  rw [blockCost, blockCost, cut_binLoss X (node_nonneg _ _ _ _) (node_mono _ _ _ hij.le)
    (node_le_one hJ hm hj)]

theorem cut_risk (hm : 0 < m) (hJ : J < N) : blockRisk (cut f) n N m J = blockRisk f n N m J := by
  simp only [blockRisk, cut_opt _ hm hJ, cut_law]

theorem cut_oracle (X : Fin n → ℝ) : oracleLoss (cut f) X = oracleLoss f X := by
  simp only [oracleLoss, histLoss_congr_ae cut_ae]

/-- The slopes at points of (0,1) are the same. -/
theorem cut_slopeAt (hx : x ∈ Ioo (0:ℝ) 1) : SlopeAt (cut f) x d ↔ SlopeAt f x d := by
  refine tendsto_congr' ?_
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min x (1-x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hx.1 (sub_pos.mpr hx.2)))
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  have h2 := lt_min_iff.mp hs
  have hs0 : 0 < s := hs0
  rw [cut_eq ⟨hx.1, hx.2.le⟩, cut_integral (fun u y => (u - f x - d*(y-x))^2)
    (by linarith) (by linarith) (by linarith)]

theorem cut_slope (hx : x ∈ Ioo (0:ℝ) 1) : RoughRisk.slope (cut f) x = RoughRisk.slope f x := by
  have e : SlopeAt (cut f) x = SlopeAt f x := funext fun d => propext (cut_slopeAt hx)
  unfold RoughRisk.slope
  rw [e]

end Block

/-- **The best bins of one block have the limit of the model.** -/
theorem squareBlock : SquareBlock := by
  intro f h T k hT hk x hx d hd
  have h1 := Block.slope_block h.cut hT hk ⟨hx.1.le, hx.2⟩ ((Block.cut_slopeAt hx).mpr hd)
  rw [Block.cut_eq ⟨hx.1, hx.2.le⟩] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Block.cut_risk (Nat.mul_pos hT hk)
    (SharpRisk.floor_lt ⟨hx.1.le, hx.2⟩ (SharpRisk.blocks_pos hT hn))

end OracleCount.SquareRisk
