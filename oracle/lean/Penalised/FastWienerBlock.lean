module
public import Penalised.FastWienerTilt
public import Penalised.FastWienerHorizon
import Mathlib.Tactic

/-! Two-sided integrable comparisons for the tilted Wiener block, uniform over its observed cuts. See oracle/notes/response-profile.md, Empirical comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerBlock
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile LongResponse LossTilt WienerTilt
open scoped Classical

variable {n : ℝ} {L p v k c ε : ℝ}

def phi (L p v k : ℝ) := PressureTilt.cost (F pool) L p (v*k)

/-- Bounds for the total cost in units of the normalised spacing. The upper
bound needs just one competitor. Both comparisons use the very same path. -/
theorem sandwich (hn : 4 ≤ n) (hL : 4 ≤ L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2)
    (hk : |k| ≤ c) (he : 0 < ε) :
    ∃ A B : Path → ℝ, Integrable A wiener ∧ Integrable B wiener ∧
      (∀ W D, Fits 0 n D → A W ≤ adjusted L p v k W D) ∧
      (∀ W, ∃ D, Fits 0 n D ∧ adjusted L p v k W D ≤ B W) ∧
      n*(phi L p v k - ε) ≤ (∫ W, A W ∂wiener) ∧
      (∫ W, B W ∂wiener) ≤ n*(phi L p v k + ε + WienerTilt.penalty L v c*K) +
        factor L p v k*WienerRepair.price := by
  obtain ⟨hl,hq,hc,_,hf,ht⟩ := WienerTilt.range hL hp hv
  obtain ⟨⟨A,ha,ha₁,ha₂⟩,⟨B,hb,hb₁,hb₂⟩⟩ :=
    WienerHorizon.both hn ht (div_pos he hf)
  have hg : 0 ≤ WienerTilt.penalty L v c := by unfold WienerTilt.penalty; positivity
  have hi := (reserve_int n).const_mul (WienerTilt.penalty L v c)
  refine ⟨fun W => factor L p v k * A W,fun W => factor L p v k * B W +
    WienerTilt.penalty L v c * reserve n W,ha.const_mul _,(hb.const_mul _).add hi,?_,?_,?_,?_⟩
  · intro W D hd
    exact (mul_le_mul_of_nonneg_left (ha₂ W D hd) hf.le).trans
      (sub_nonneg.mp (adjust hL hp hv hk W hd).1)
  · intro W
    obtain ⟨D,hd,h⟩ := hb₂ W
    exact ⟨D,hd,by linarith only [(adjust hL hp hv hk W hd).2,
      mul_le_mul_of_nonneg_left h hf.le]⟩
  · rw [integral_const_mul,phi,← WienerTilt.pressure hl hq hc]
    have h := mul_le_mul_of_nonneg_left ha₁ hf.le
    rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hf.ne'] at h
    exact h
  rw [integral_add (hb.const_mul _) hi,integral_const_mul,integral_const_mul,
    phi,← WienerTilt.pressure hl hq hc]
  have hh := mul_le_mul_of_nonneg_left hb₁ hf.le
  rw [mul_add,mul_left_comm (factor L p v k) n,mul_add (factor L p v k),
    mul_div_cancel₀ _ hf.ne'] at hh
  have hn' : (1:ℝ) ≤ n := by linarith
  linarith only [hh,mul_le_mul_of_nonneg_left (mean_le hn') hg]

end OracleCount.Penalised.Extreme.Fast.WienerBlock
