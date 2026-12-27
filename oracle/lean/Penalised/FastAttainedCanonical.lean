module
public import Penalised.FastAttainedMean
import Mathlib.Tactic

/-! Long-bin expected loss on the ordinary sequence of iid samples. All model and integrability assumptions follow from the row conditions. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedCanonical
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate ScanPooled LocateBudget MarkedPieces AttainedProbability
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ α M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)
variable {D S : Bins} {z : ℕ → ℝ}

theorem dense (reg : Regime atTop id Λ (fun i => (δ i)⁻¹) w) : Dense w := by
  refine ⟨reg.pos_w,reg.level,tendsto_atTop_mono' atTop ?_ reg.dense⟩
  filter_upwards [reg.pos_w,reg.log_top.eventually (eventually_ge_atTop 1)] with n hn hl
  change 1 ≤ log (n:ℝ) at hl
  exact div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hl)
    (le_self_pow₀ hl (by decide : 3 ≠ 0))

theorem long_limit (r : Row id Λ (fun i => (δ i)⁻¹) w z f α E) (hf : H1Density f)
    (P : Conditions f D S b U) (hs : S.Nonempty) (hg : 0 ≤ γ) :
    Tendsto (fun n => MarkedSplit.long γ f (E n) (δ n)⁻¹ (Λ n)) atTop
      (𝓝 (LocateLong.target f γ S/2)) := by
  obtain ⟨m⟩ := AttainedModel.build hf P hs r.power
  obtain ⟨_,H⟩ := model hf P
  have hw := dense r.reg
  let q := fun n => z n/Λ n
  have hre := r.extend hf
  have he : PriceRows (ext f) α w q E := by
    filter_upwards [hre.near,hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hl
    rw [show q n * Λ n = z n from div_mul_cancel₀ _ hl.ne']
    exact hn
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (longLoss γ (ext f) E w n)
      (iidLaw (densLaw (ext f)) n) := by
    filter_upwards [LocateExpected.integrable r hf P hg] with n hn
    rw [hf.law_ext]
    exact (hn (splitAt (δ n) (Λ n))).aestronglyMeasurable
  obtain ⟨hi,ht⟩ := AttainedMean.mean_abs H m hg hw r.reg r.price he hm
  have hx := mean_of_abs H.dens hi ht
  have heq := AttainedModel.allocation_eq hf P hg
  unfold LocateProfile.slope at heq
  rw [heq] at hx
  simpa only [MarkedSplit.long,inv_inv,cut,longLoss,data,hf.law_ext] using hx

end OracleCount.Penalised.Extreme.Fast.AttainedCanonical
