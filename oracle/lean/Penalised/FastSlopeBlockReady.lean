module
public import Penalised.FastSlopeBlockConfidence
import Mathlib.Tactic

/-! Uniform thresholds under the sample regime for each fixed smooth piece. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockReady
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}

structure Ready (α γ l A s J M β h w L Z : ℝ) (k : ℕ) : Prop where
  level : 1 ≤ L
  cap : L ≤ Z
  span : L^5 ≤ Z
  positive : 0 < h
  small : h ≤ 1
  clock : coarse h Z ≤ 1
  floor : 1 ≤ lower l J*Z
  ceiling : upper A s ≤ Z
  height : A ≤ Z
  deriv : J ≤ Z
  rel : rho l h Z ≤ 1/2
  cutoff : h/L^6 < h*lower l J/4
  width : w ≤ h*lower l J/4
  error : SlopeBlockBudget.bound α γ l A h Z (remainder M β h Z) ≤ 1/L^k

theorem ready (reg : Regime atTop N V H U)
    (hl : 0 < l) (hj : 0 < J) (hβ : 0 < β) (α γ A s M : ℝ) (k : ℕ) :
    ∀ᶠ i in atTop, Ready α γ l A s J M β (H i) (U i) (V i) (capN (N i)) k := by
  have h₀ : 0 < lower l J := radius_pos hl (abs_pos.mpr hj.ne')
  have hz := cap_top reg
  have hq := ((height_rate reg).shift 4).zero
  have he := rapid_bound reg (rapid_remainder reg hβ M) α γ l A
  have ht : Tendsto (fun i => 1/(V i)^6) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_def,Function.comp_def] using ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp
      reg.level).inv_tendsto_atTop
  have hw : Tendsto (fun i => ScanBlocks.width (V i)) atTop (𝓝 0) := by
    have hm := (ScanBlocks.width_limit reg.level).mul reg.level.inv_tendsto_atTop
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Pi.inv_apply]
    field_simp
  filter_upwards [reg.pos,reg.width_eq,reg.h_zero.eventually (gt_mem_nhds zero_lt_one),
    cap_big reg,hq.eventually (gt_mem_nhds zero_lt_one),
    (hz.const_mul_atTop h₀).eventually (eventually_ge_atTop 1),
    hz.eventually (eventually_ge_atTop (upper A s)),hz.eventually (eventually_ge_atTop A),
    hz.eventually (eventually_ge_atTop J),
    (rapid_rho reg l).zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ht.eventually (gt_mem_nhds (show 0 < lower l J/4 by positivity)),
    hw.eventually (gt_mem_nhds (show 0 < lower l J/4 by positivity)),
    (he k).eventually (gt_mem_nhds zero_lt_one)]
    with i hh hu hh' hb hc h₁ h₂ h₃ h₄ hr ht' hw' he'
  have hv := zero_lt_one.trans_le hb.1
  refine ⟨hb.1,hb.2.1,hb.2.2,hh,hh'.le,hc.le,h₁,h₂,h₃,h₄,hr.le,?_,?_,?_⟩
  · simpa only [← mul_div_assoc,mul_one] using mul_lt_mul_of_pos_left ht' hh
  · rw [hu]
    exact (mul_le_mul_of_nonneg_left hw'.le hh.le).trans_eq (by ring)
  refine le_trans ((le_div_iff₀ (pow_pos (hv.trans_le hb.2.1) k)).mpr he'.le) ?_
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ hv.le hb.2.1 k)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockReady
