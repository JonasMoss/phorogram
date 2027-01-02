module
public import Penalised.FastWienerCut
import Mathlib.Tactic

/-! Charge the prescribed boundary to a single Wiener window. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerRepair
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut
open scoped Classical

variable {T H t l r : ℝ} {D : Bins}

def fee (T : ℝ) (W : Path) := 1800*(1+amp (T-3) 6 W ^ 2)
def price := 1800*(1+(√6)^2 * WienerClock.moment 2)

theorem mean_fee (ht : 4 ≤ T) :
    Integrable (fee T) wiener ∧ (∫ W, fee T W ∂wiener) = price := by
  have ha : 0 ≤ T-3 := by linarith
  have hb : (0:ℝ) < 6 := by norm_num
  refine ⟨((integrable_const _).add (amp_int ha hb 2)).const_mul _,?_⟩
  unfold fee price
  rw [integral_const_mul,integral_add (integrable_const _) (amp_int ha hb 2),
    integral_const,probReal_univ,one_smul,amp_avg ha hb]

theorem short (W : Path) (h : Fits l r D) (hl : T-3 ≤ l) (hr : r ≤ T+3) (hlr : l < r)
    (hp : |t| ≤ 1) : |sumCost W t D| ≤ 600*(1+amp (T-3) 6 W ^ 2) := by
  have hn : (D.card:ℝ) ≤ 12 := by
    have hh := Finset.sum_le_sum (s := D) fun e he => (h.2 e he).1
    rw [ShapePatch.sum_length h.1 hlr,Finset.sum_const,nsmul_eq_mul] at hh
    linarith
  have hu (e : Bin) (he : e ∈ D) : |bill W t e| ≤ 50*(1+amp (T-3) 6 W ^ 2) :=
    (abs_bill W e hp).trans (WienerEdge.window (h.2 _ he) (by norm_num)
      (hl.trans (h.1.proper _ he).1) (by linarith [(h.1.proper _ he).2.2]) W)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hu).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem cut (W : Path) (h : Fits 0 (T+H) D) (ht : 4 ≤ T) (hh : 4 ≤ H) (hp : |t| ≤ 1) :
    ∃ A B, Fits 0 T A ∧ Fits T (T+H) B ∧
      sumCost W t A + sumCost W t B ≤ sumCost W t D + fee T W := by
  obtain ⟨a,b,A,B,C,rfl,ha,hb,hl,hm,hr⟩ := middle h ht hh
  obtain ⟨L,hL⟩ := fill ha
  obtain ⟨R,hR⟩ := fill hb
  have ha₀ : 0 ≤ a := by linarith [ha.2]
  have hb₀ : b ≤ T+H := by linarith [hb.2]
  have hal : T-3 ≤ a := by linarith [ha.2]
  have hbr : b ≤ T+3 := by linarith [hb.2]
  refine ⟨_,_,WienerMap.append hl hL ha₀ (by linarith [ha.1]),
    WienerMap.append hR hr (by linarith [hb.1]) hb₀,?_⟩
  rw [WienerMap.add hl hL,WienerMap.add hR hr,
    WienerMap.add hl (WienerMap.append hm hr (by linarith [ha.1,hb.1]) hb₀),WienerMap.add hm hr]
  unfold fee
  linarith only [(abs_le.mp (short W hL hal (by linarith) (by linarith [ha.1]) hp)).2,
    (abs_le.mp (short W hR (T := T) (by linarith) hbr (by linarith [hb.1]) hp)).2,
    (abs_le.mp (short W hm hal hbr (by linarith [ha.1,hb.1]) hp)).1]

end OracleCount.Penalised.Extreme.Fast.WienerRepair
