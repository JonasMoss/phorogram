module
public import Penalised.FastWienerRule
import Mathlib.Tactic

/-! The Brownian tuple objective is the expected cost per length, with the same count as the Gaussian experiment. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerAverage
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule
open scoped Classical

variable {T : ℝ} {m : ℕ} {G : Grid m} {D : Path → Bins}

def totalCost (D : Path → Bins) (t : ℝ) (W : Path) := sumCost W t (D W)

theorem formula (D : Path → Bins) (t : ℝ) (W : Path) :
    totalCost D t W = WienerRule.tally D B₀ W + WienerRule.tally D N₀ W - t*WienerRule.tally D xterm W -
      t^2*WienerRule.tally D Local.noise W := by
  simp [totalCost,WienerCost.expansion,WienerRule.tally,B₀,N₀]

theorem integrable (h : Rule T D) (t : ℝ) : Integrable (totalCost D t) wiener := by
  unfold totalCost
  exact (((h.integrable cb).add (h.integrable cn)).sub ((h.integrable cx).const_mul t)
    |>.sub ((h.integrable cq).const_mul (t^2))).congr (Eventually.of_forall fun W => (formula D t W).symm)

theorem identity (h : Rule T D) (t : ℝ) :
    (∫ W, totalCost D t W ∂wiener) = T*obj (tuple T D) t := by
  simp_rw [formula]
  erw [integral_sub (((h.integrable cb).add (h.integrable cn)).sub
        ((h.integrable cx).const_mul t)) ((h.integrable cq).const_mul _),
    integral_sub ((h.integrable cb).add (h.integrable cn)) ((h.integrable cx).const_mul _),
    integral_add (h.integrable cb) (h.integrable cn),integral_const_mul,integral_const_mul]
  have := zero_lt_one.trans_le h.large
  simp only [obj,B,N,X,Q,tuple,meanTerm]
  field_simp

theorem base (h : Rule T D) : 3/2 ≤ B (tuple T D) + N (tuple T D) := by
  have hp := zero_lt_one.trans_le h.large
  have hv (W : Path) : 3/2*T ≤ totalCost D 0 W := by
    have ha := h.valid W
    have he := ShapePatch.sum_length ha.1 hp
    rw [sub_zero] at he
    calc
      _ = ∑ e ∈ D W, 3/2*(e.2-e.1) := by rw [← Finset.mul_sum,he]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e he'
        have hw := (ha.2 _ he').1
        simp only [bill,cubic,zero_mul,sub_zero]
        linarith only [mul_nonneg (sq_nonneg (e.2-e.1-1)) (by linarith : 0 ≤ e.2-e.1+2)]
  have hh := integral_mono (integrable_const _) (integrable h 0) hv
  rw [integral_const,probReal_univ,one_smul,identity h] at hh
  simp only [obj,zero_mul,sub_zero] at hh
  exact le_of_mul_le_mul_left (by linarith only [hh]) hp

theorem positive (h : Rule T D) : 0 ≤ Q (tuple T D) := by
  refine div_nonneg (integral_nonneg fun W => Finset.sum_nonneg fun e he => ?_) (by linarith [h.large])
  exact div_nonneg (sq_nonneg _) (by linarith [((h.valid W).2 e he).1])

theorem counts (G : Grid m) (t : ℝ) :
    N (tuple (m*G.step) (pick G t)) = PressureGaussian.mean (PressureGrid.rate G) t := by
  have hi : Integrable (fun z => PressureGrid.rate G (t • z)) (RefreshNormal.joint (Fin m)) := by
    obtain ⟨K,hK⟩ := (statistic G).bounded
    exact (integrable_const K).mono' ((statistic G).meas.comp
      (measurable_id.const_smul t)).aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hK _)
  refine Eq.trans ?_ (avg (SurvivalSample.law G) hi)
  simp [N,tuple,meanTerm,WienerRule.tally,N₀,PressureGrid.rate,pick,integral_div]

end OracleCount.Penalised.Extreme.Fast.WienerAverage
