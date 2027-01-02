module
public import Penalised.FastLocateWeight
import Mathlib.Tactic

/-! The short risk vanishes above the transition and has a relative limit for slowly diverging offsets. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateProbe
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong LocateWeight ScanBlocks
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}
variable {γ : ℝ} {D S : Bins}

def offset (z L : ℕ → ℝ) (i : ℕ) := z i - LossProbe.center (L i)

theorem shift (hL : Tendsto L atTop atTop)
    (hz : Tendsto (fun i => z i/L i) atTop (𝓝 1)) :
    Tendsto (fun i => offset z L i/L i) atTop (𝓝 0) := by
  have hc : Tendsto (fun i => LossProbe.center (L i)/L i) atTop (𝓝 1) := by
    have hlog : Tendsto (fun i => log (L i)/L i) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
    have ht := (hlog.const_mul (5/3:ℝ)).const_add 1
    rw [mul_zero,add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    rw [LossProbe.center,add_div,div_self hi.ne',mul_div_assoc]
  simpa only [offset,sub_div,sub_self] using hz.sub hc

private theorem signal (hL : Tendsto L atTop atTop)
    (h : ∀ᶠ i in atTop, z i ≤ LossProbe.center (L i) + log (L i)/2) :
    Tendsto (fun i => (rare (offset z L i) + 1/L i)/rare (offset z L i))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun i => L i*rare (offset z L i)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp hL)
    filter_upwards [h,hL.eventually (eventually_gt_atTop 0)] with i hi hp
    change (L i)^((3:ℝ)/4) ≤ _
    rw [rpow_def_of_pos hp]
    conv_rhs => lhs; rw [← exp_log hp]
    rw [rare,← exp_add,exp_le_exp,offset]
    linarith
  have hr := ht.inv_tendsto_atTop.const_add 1
  rw [add_zero] at hr
  refine hr.congr (fun i => ?_)
  rw [add_div,div_self (show rare (offset z L i) ≠ 0 from (exp_pos _).ne'),div_div,one_div]
  rfl

variable (r : Row N L h W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hg : 0 ≤ γ) (hx : Tendsto (offset z L) atTop atTop)
include r hf P hg hx

theorem law :
    Tendsto (fun i => (MarkedRisk.risk γ f (fit i) (h i) (L i) -
      rare (offset z L i)*MarkedRisk.amplitude γ f S)/(rare (offset z L i)+1/L i))
      atTop (𝓝 0) := by
  refine MarkedRisk.mean r.reg hf P hg r.power r.obs hx (shift r.reg.level r.price) ?_
  have eq (i) : ScanBlocks.threshold (L i) (offset z L i) 0 = z i := by
    unfold ScanBlocks.threshold offset LossProbe.center
    ring
  simpa only [eq] using r.near

theorem vanish :
    Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i)) atTop (𝓝 0) := by
  have hρ := rare_limit hx
  have hh := (law r hf P hg hx).mul (hρ.add (tendsto_const_nhds (x := (1:ℝ)).div_atTop
    r.reg.level))
  have ht := hh.add (hρ.mul_const (MarkedRisk.amplitude γ f S))
  simp only [zero_mul,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < rare (offset z L i) := exp_pos _
  rw [div_mul_cancel₀ _ (by positivity),sub_add_cancel]

theorem relative (hu : ∀ᶠ i in atTop, z i ≤ LossProbe.center (L i) + log (L i)/2) :
    Tendsto (fun i => MarkedRisk.risk γ f (fit i) (h i) (L i) / rare (offset z L i))
      atTop (𝓝 (MarkedRisk.amplitude γ f S)) := by
  have ht := ((law r hf P hg hx).mul (signal r.reg.level hu)).add_const
    (MarkedRisk.amplitude γ f S)
  rw [zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < rare (offset z L i) := exp_pos _
  field_simp
  exact sub_add_cancel _ _

end OracleCount.Penalised.Extreme.Fast.LocateProbe
