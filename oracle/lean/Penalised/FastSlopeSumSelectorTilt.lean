module
public import Penalised.FastSlopeSumSelectorCount
import Mathlib.Tactic

/-! Uniform tilt cost at any common short-bin surcharge. See
oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSelectorTilt
open MeasureTheory Filter Set ShapeReplace SlopeSumBounds SlopeSumFit SlopeSumMarked
  SlopeSumTrial SlopeSumOffer OuterCode
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ}
  {w α γ h L K p v q x δ : ℝ} {fit : (Fin n → ℝ) → Bins}
variable {D S : Bins} {u l U ε : ℝ} {N : ℕ → ℕ} {V W A : ℕ → ℝ}

theorem patch (J : Site n k f α γ w h L p v x)
    (hk : K ∈ Icc (0:ℝ) L) (q : ℝ) (Y : Fin n → ℝ)
    (hD : Feasible w x (x+tileWidth h L) D) :
    |offer f α γ h L K p v q Y D - offer f α γ h L K p 0 q Y D| ≤ tileWidth h L * L^7 := by
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  have hs (e) (he : e ∈ D) :
      |h * marked α p Y (reward γ f h L K v q Y) e -
        h * marked α p Y (reward γ f h L K 0 q Y) e| ≤ (e.2-e.1)*L^7 := by
    rw [← mul_sub,marked,marked,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hh]
    rcases le_or_gt (e.2-e.1) (h/L^6) with he'|he'
    · rw [(SlopeSumOffer.short hk.1 hl.le γ f v q Y he').1,
        (SlopeSumOffer.short hk.1 hl.le γ f 0 q Y he').1,sub_self,abs_zero,mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (hD.1.proper _ he).2.1.le) (by positivity)
    rw [reward,reward,sub_sub_sub_cancel_right,neg_zero,zero_mul,sub_zero]
    have ht := (div_lt_iff₀ (by positivity : 0 < L^6)).mp he'
    exact (mul_le_mul_of_nonneg_left ((SlopeSumOffer.weight hk.1 J.tilt γ f h L Y e).trans hk.2) hh.le).trans
      (by linarith only [mul_lt_mul_of_pos_right ht hl])
  rw [offer,offer,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hs).trans_eq ?_)
  rw [← Finset.sum_mul,SlopeSumOffer.length hh hl hD]

theorem gap (J : Site n k f α γ w h L p v x) (J₀ : Site n k f α γ w h L p 0 x)
    (hk : K ∈ Icc (0:ℝ) L) (q : ℝ) (Y : Fin n → ℝ) :
    |value f α γ w h L K p v q x Y - value f α γ w h L K p 0 q x Y| ≤
      tileWidth h L * L^7 := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add]
    apply SlopeSumOffer.below J
    intro D hD
    linarith only [(abs_le.mp (patch J hk q Y hD)).2,SlopeSumOffer.above J₀ hk.1 q Y hD]
  rw [sub_le_iff_le_add]
  apply SlopeSumOffer.below J₀
  intro D hD
  linarith only [(abs_le.mp (patch J hk q Y hD)).1,SlopeSumOffer.above J hk.1 q Y hD]

end OracleCount.Penalised.Extreme.Fast.SlopeSumSelectorTilt
