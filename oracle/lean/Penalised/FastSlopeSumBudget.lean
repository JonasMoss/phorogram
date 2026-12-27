module
public import Penalised.FastSlopeSumTiling
import Mathlib.Tactic

/-! Aggregate error budget on the width h L⁴ grid under the original sample regime. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumBudget
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}

def fee := 4 + 2*|WienerRepair.price| + 8*(WienerReserve.K+2)

def budget (S : Bins) (h L : ℝ) := fee / L^2 + SlopeSumTiling.remainder S h L

theorem fee_pos : 0 < fee := by
  unfold fee
  linarith [abs_nonneg WienerRepair.price,WienerReserve.one]

theorem scaled (reg : Regime atTop N V H U) (S : Bins) :
    Tendsto (fun i => V i * budget S (H i) (V i)) atTop (𝓝 0) := by
  have hi := ((reg.level.inv_tendsto_atTop.const_mul fee).add
    (((small reg 5).add ((small reg 9).const_mul 32)).const_mul (S.card:ℝ)))
  simp only [mul_zero,add_zero] at hi
  refine hi.congr' ?_
  filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hl
  unfold budget SlopeSumTiling.remainder tileWidth
  simp only [Pi.inv_apply]
  field_simp
  ring

theorem fail (reg : Regime atTop N V H U) :
    ∀ᶠ i in atTop, 1/(N i:ℝ)^20 ≤ (1/(V i)^5)^2 := by
  filter_upwards [reg.level_le,reg.level.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp reg.size).eventually (eventually_ge_atTop (2:ℝ))]
    with i hl hL hn
  change 2 ≤ (N i:ℝ) at hn
  have hq : V i ≤ (N i:ℝ)^2 := by
    nlinarith [log_le_sub_one_of_pos (show 0 < (N i:ℝ) by linarith)]
  rw [div_pow,one_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (by
    simpa only [← pow_mul] using pow_le_pow_left₀ hL.le hq 10)

def span (L r : ℝ) := L^4/r

theorem sized (hl : 4 ≤ L) (hr : 0 < r) (h₁ : 1 ≤ r*L) (h₂ : r ≤ L) :
    8 ≤ span L r ∧ span L r ≤ L^5 := by
  have hL : 0 < L := by linarith
  unfold span
  rw [le_div_iff₀ hr,div_le_iff₀ hr]
  constructor
  · have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) hl 3
    linarith only [mul_le_mul_of_nonneg_right hh hL.le,hL,h₂]
  linarith only [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hL.le 4)]

theorem endpoint (hr : 0 < r) (x h L : ℝ) :
    SlopeBlockModel.coord x h r (0+span L r) = x+tileWidth h L := by
  rw [zero_add]
  unfold SlopeBlockModel.coord span tileWidth
  field_simp

theorem amount (hL : 4 ≤ L) (hr : 0 < r) (h₁ : 1 ≤ r*L) (h₂ : r ≤ L)
    (hp : p ∈ Icc (L/2) (2*L)) (hx : 0 ≤ x) (hx' : x ≤ L) :
    x*(2*span L r*(1/L^4) + p*WienerRepair.price +
      4*p*span L r*(WienerReserve.K+2)*(1/L^5)) + 2*span L r*(1/L^4) ≤
      L^4 * (fee/L^2) := by
  have hl : 0 < L := by linarith
  have hq : 0 < p := by linarith [hp.1]
  have hk : 0 ≤ WienerReserve.K+2 := by linarith [WienerReserve.one]
  have hs := (sized hL hr h₁ h₂).2
  have ht : 0 ≤ span L r := by unfold span; positivity
  refine le_trans (b := L*(2*L^5*(1/L^4) + 2*L*|WienerRepair.price| +
      4*(2*L)*L^5*(WienerReserve.K+2)*(1/L^5)) + 2*L^5*(1/L^4)) ?_ ?_
  · refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add ?_ ?_) ?_) hx) ?_).trans (add_le_add
      (mul_le_mul_of_nonneg_right hx' (by positivity)) le_rfl)
    · gcongr
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hq.le).trans
        (mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _))
    · gcongr; exact hp.2
    · gcongr
  have hh : 2*L ≤ 2*L^2 := by nlinarith
  unfold fee
  field_simp
  nlinarith

end OracleCount.Penalised.Extreme.Fast.SlopeSumBudget
