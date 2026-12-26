module
public import Penalised.FastScanSpeed
import Mathlib.Tactic

/-! A uniform bound tending to zero in *score units*. This includes
the change of the fitted penalty when a bin is replaced. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanScoreRate
open MeasureTheory Set Filter Topology Real ScanSampleRate ScanSpeed ScanBlocks

def error (n : ℕ) (L h w x β α b r Z J : ℝ) :=
  let d := ScanSpeed.allowance n L h w β J
  3 * ScanPower.budget α (ScanBlocks.threshold L x 0) (ScanSpeed.height n L w (Z/√b)) (Z*√L)
    (ScanObserved.tolerance L r (Z*√L) d d)

structure Ready (n : ℕ) (L h w β b r Z J : ℝ) : Prop where
  start : 0 < n
  pos : 0 < h
  level : 1 ≤ L
  time : w = h*width L
  small : width L ≤ r
  height : ScanSpeed.height n L w (Z/√b) ∈ Icc 0 (1/2:ℝ)
  cell : ScanSpeed.allowance n L h w β J ≤ 1

variable {N : ℕ → ℕ} {L h w x : ℕ → ℝ} {β b r Z J : ℝ}

theorem zero (reg : Regime atTop N L h w) (hβ : 0 < β)
    (hx : Tendsto (fun i => x i / L i) atTop (𝓝 0)) (hj : 0 ≤ J) (α b r Z : ℝ) :
    Tendsto (fun i => error (N i) (L i) (h i) (w i) (x i) β α b r Z J)
      atTop (𝓝 0) := by
  have hd := allowance_limit reg hβ J
  refine ScanObserved.budget_zero reg.level (ScanBlocks.threshold_ratio reg.level hx 0)
    (height_limit reg _) hd hd ?_ α r Z
  filter_upwards [reg.level.eventually (eventually_ge_atTop 0),reg.pos]
    with i hi hh using allowance_nonneg hi hh.le hj _

theorem ready (reg : Regime atTop N L h w) (hβ : 0 < β)
    (hr : 0 < r) (hz : 0 ≤ Z) (b J : ℝ) :
    ∀ᶠ i in atTop, Ready (N i) (L i) (h i) (w i) β b r Z J := by
  have hw : Tendsto (fun i => width (L i)) atTop (𝓝 0) := by
    refine ((ScanBlocks.width_limit reg.level).div_atTop reg.level).congr' ?_
    filter_upwards [reg.level.eventually (eventually_gt_atTop 0)]
      with i hi using mul_div_cancel_left₀ _ hi.ne'
  filter_upwards [reg.size.eventually (eventually_gt_atTop 0),reg.pos,
    reg.level.eventually (eventually_ge_atTop 1),reg.width_eq,hw.eventually (gt_mem_nhds hr),
    (height_zero reg (Z/√b)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (allowance_zero reg hβ J).eventually (gt_mem_nhds zero_lt_one)] with i hn hh hl ht hs hc hd
  exact ⟨hn,hh,hl,ht,hs.le,⟨by unfold ScanSpeed.height; positivity,hc.le⟩,hd.le⟩


section Scores

variable {n : ℕ} {L h w f₀ α σ y x A B o T g j : ℝ}
    {X : Fin n → ℝ} {W U : Local.Path}

theorem countFloor (hr : Ready n L h w β b r Z J)
    (hb : 0 < b) (hf : b ≤ f₀) :
    Z*√L ≤ ScanSpeed.height n L w (Z/√b) * √((n:ℝ)*(h*width L)*f₀) := by
  have hn := hr.start
  have hw : 0 < w := hr.time.symm ▸ mul_pos hr.pos (exp_pos _)
  rw [← hr.time]
  calc
    _ = ScanSpeed.height n L w (Z/√b) * √((n:ℝ)*w*b) := by
      rw [ScanSpeed.height,sqrt_mul (by positivity : 0 ≤ (n:ℝ)*w)]
      have h₁ := sqrt_pos.mpr hb
      have h₂ : 0 < √((n:ℝ)*w) := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf (by positivity))) hr.height.1

theorem approx (hr : Ready n L h w β b r Z J)
    (ha : 0 ≤ α) (hb : 0 < b) (hf : b ≤ f₀) (hs : |σ| = 1)
    (hr' : 0 < r) (hz : 0 ≤ Z) (hl : A+r ≤ o) (hu : o+T+1/L^6+r ≤ B)
    (hc : ScanObserved.Control (ScanPower.observed X f₀ σ y h) W U A B o T g j L r
      (Z*√L) (ScanSpeed.allowance n L h w β J) (ScanSpeed.allowance n L h w β J))
    (cost : ℝ) :
    ScanTest.Approx (ScanObserved.table X W T α (ScanBlocks.threshold L x 0)
      f₀ σ y h A B o g j L cost) L x o (error n L h w x β α b r Z J) U :=
  ScanObserved.approx hr.start ha (hb.trans_le hf) hs hr.pos hr.height hr' hr.small
    hl hu (by positivity) (countFloor hr hb hf) hc le_rfl cost

end Scores

end OracleCount.Penalised.Extreme.Fast.ScanScoreRate
