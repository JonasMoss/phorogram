module
public import Penalised.FastSlopeSumResponse
import Mathlib.Tactic

/-! Comparing the tilted clean optimum with the regular optimum without
assuming either supremum is attained. See oracle/notes/response-profile.md,
From regular tiles to the proposed price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongGap
open Set PressureValue SlopeSumBounds SlopeSumFit SlopeSumPatch SlopeSumTrial
  SlopeSumMarked SlopeSumOffer SlopeSumTerminalValue SlopeSumValue

variable {n k : ℕ} {f : ℝ → ℝ} {Y : Fin n → ℝ} {B : Bins}
  {α γ w h L p v x K : ℝ}

/-- The long-bin charge cap is inactive throughout this regular fit. -/
theorem inactive (J : Site n k f α γ w h L p v x)
    (hB : Regular f α γ h L p v x B)
    (hc : ∀ e ∈ B, PressureValue.charge γ f h L Y {e} ≤ h*K) :
    offer f α γ h L K p v L Y B = scoreAt α γ f h L p v Y B := by
  have ha := legal J hB
  have hh := J.safe.small.1
  rw [unchanged ha,offer,Finset.mul_sum,SlopeSumGlue.score_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl,ht,hr⟩ := ha.1.1.proper _ he
  have hi : Bias.Inside e := ⟨J.left.trans hl,ht,hr.trans J.right⟩
  have hn := div_nonneg (SlopeSumClip.cell_nonneg J.safe hi Y) hh.le
  have hu := (div_le_iff₀' hh).mpr (hc e he)
  rw [scoreAt,marked,reward,fee,ite_self,sub_zero,amount,max_eq_right hn,min_eq_right hu]
  field_simp
  ring

/-- At zero tilt every regular fit is a clean competitor. -/
theorem zero (J₀ : Site n k f α γ w h L p 0 x) (hk : 0 ≤ K) (Y : Fin n → ℝ) :
    optimum f α γ h L p 0 x Y ≤ clean f α γ w h L K p 0 x Y := by
  refine SlopeSumValue.below J₀ Y fun B hB => ?_
  have ht := SlopeSumTerminalValue.above J₀ hk Y (legal J₀ hB)
  simpa only [offer,marked,reward,fee,ite_self,neg_zero,zero_mul,sub_zero,add_zero,
    ← ShapeReplace.criterion_sum,scoreAt] using ht

/-- It suffices to control trials at the chosen tilt and surcharge L. -/
theorem upper (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K)
    (ht : ∀ B, Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v L Y)) B →
      Regular f α γ h L p v x B ∧ ∀ e ∈ B, PressureValue.charge γ f h L Y {e} ≤ h*K) :
    clean f α γ w h L K p v x Y ≤ optimum f α γ h L p v x Y := by
  refine (le_value J hk L Y).trans ?_
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨B,hB,hhit⟩ := SlopeSumOffer.approx J hk L Y (lt_min he J.safe.small.1)
  have htrial : Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K v L Y)) B :=
    SlopeSumCap.test J hB fun C hC => (SlopeSumOffer.above J hk L Y hC).trans
      (hhit.trans (add_le_add le_rfl (min_le_right ..)))
  obtain ⟨hr,hc⟩ := ht B htrial
  rw [inactive J hr hc] at hhit
  exact hhit.trans (add_le_add (SlopeSumValue.above J Y hr) (min_le_left ..))

theorem gap (J : Site n k f α γ w h L p v x) (J₀ : Site n k f α γ w h L p 0 x)
    (hk : K ∈ Icc (0:ℝ) L)
    (ht : ∀ t, |t| ≤ 1 → ∀ B,
      Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K t L Y)) B →
      Regular f α γ h L p t x B ∧ ∀ e ∈ B, PressureValue.charge γ f h L Y {e} ≤ h*K) :
    clean f α γ w h L K p v x Y - optimum f α γ h L p v x Y -
      (clean f α γ w h L K p 0 x Y - optimum f α γ h L p 0 x Y) ≤ 0 :=
  sub_nonpos.mpr ((sub_nonpos.mpr (upper J hk.1 (ht v J.tilt))).trans
    (sub_nonneg.mpr (zero J₀ hk.1 Y)))

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongGap
