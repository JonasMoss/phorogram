module

public import SquareRisk.Lower.Law

/-! # Values outside of [0,1] do not matter

`cut f` is f on (0,1] and 0 elsewhere. It has the law, the losses and the slopes of f. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Lower
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk

variable {f : ℝ → ℝ} {n : ℕ} {x : ℝ}

/-- f on (0,1], and 0 elsewhere. -/
def cut (f : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator f

theorem cut_eq (hx : x ∈ Ioc (0:ℝ) 1) : cut f x = f x := indicator_of_mem hx f

theorem cut_ae (f : ℝ → ℝ) : cut f =ᵐ[unitVol] f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using cut_eq hx

theorem cut_dens (h : QDens f) : SDens (cut f) where
  meas := h.meas.indicator measurableSet_Ioc
  nonneg x := indicator_nonneg (fun x _ => h.nonneg x) x
  sq a b := by
    have h1 : Integrable (fun x => f x ^ 2) unitVol :=
      (h.four.mono_exponent (p := 2) (by norm_num)).integrable_sq
    have h2 : Integrable ((Ioc (0:ℝ) 1).indicator fun x => f x ^ 2) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr h1
    refine (h2.congr (ae_of_all _ fun x => ?_)).intervalIntegrable
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simp only [cut, indicator_of_mem hx]
    · simp only [cut, indicator_of_notMem hx]; norm_num
  mass := by
    refine Eq.trans ?_ h.mass
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (cut_ae f)

theorem cut_qdens (h : QDens f) : QDens (cut f) where
  meas := (cut_dens h).meas
  nonneg := (cut_dens h).nonneg
  four := (memLp_congr_ae (cut_ae f)).mpr h.four
  mass := (cut_dens h).mass

theorem cut_law (f : ℝ → ℝ) : densLaw (cut f) = densLaw f :=
  withDensity_congr_ae ((cut_ae f).mono fun x hx => by simp only [hx])

theorem cut_loss (f : ℝ → ℝ) : oracleLoss (n := n) (cut f) = oracleLoss f := by
  funext X
  simp only [oracleLoss, histLoss_congr_ae (cut_ae f)]

theorem cut_slopeAt (hx : x ∈ Ioo (0:ℝ) 1) (d : ℝ) : SlopeAt (cut f) x d ↔ SlopeAt f x d := by
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hx.1 (sub_pos.mpr hx.2))] with r hr
  have h1 : r < x := hr.2.trans_le (min_le_left _ _)
  have h2 : r < 1-x := hr.2.trans_le (min_le_right _ _)
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (by linarith [hr.1])] at hy
  have h3 : cut f y = f y := cut_eq ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h4 : cut f x = f x := cut_eq ⟨hx.1, hx.2.le⟩
  simp only [h3, h4]

theorem cut_slope (hx : x ∈ Ioo (0:ℝ) 1) : RoughRisk.slope (cut f) x = RoughRisk.slope f x := by
  have : SlopeAt (cut f) x = SlopeAt f x := funext fun d => propext (cut_slopeAt hx d)
  unfold RoughRisk.slope
  rw [this]

end OracleCount.SquareRisk.Lower
