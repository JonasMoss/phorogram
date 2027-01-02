module
public import Penalised.FastWienerInteger
public import Penalised.FastLossTilt
import Mathlib.Tactic

/-! Normalise the signed loss tilt in a block of a slope. See oracle/notes/price-loss-tilt.md, equation (5), and oracle/notes/response-profile.md, Empirical comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerTilt
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile LongResponse LossTilt
open scoped Classical

variable {L p v k c T : ℝ} {D : Bins}

def factor (L p v k : ℝ) := p / spacing L p v k
def penalty (L v c : ℝ) := 4*v^2*c^2/L^2

def adjusted (L p v k : ℝ) (W : Path) (D : Bins) :=
  ∑ e ∈ D, LossTilt.cost L p v k (WienerCost.cubic e + 1 - LongResponse.clock L p (v*k) *
    xterm W e) (Local.noise W e) (LossTilt.q L p v k)

theorem range (hL : 4 ≤ L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2) :
    0 < L ∧ 0 < p ∧ 0 < L+v*k ∧ 0 < spacing L p v k ∧
    0 < factor L p v k ∧ |LongResponse.clock L p (v*k)| ≤ 1 := by
  have h₁ : 0 < p := by linarith
  have hc : L/2 ≤ L+v*k := by linarith [(abs_le.mp hv).1]
  have h₂ : 0 < L+v*k := by linarith
  have hs : 0 < spacing L p v k := Price.root_pos (by positivity) h₂
  refine ⟨by linarith,h₁,h₂,hs,div_pos h₁ hs,?_⟩
  rw [LongResponse.clock,abs_of_nonneg (sqrt_nonneg _)]
  refine sqrt_le_iff.mpr ⟨zero_le_one,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul hc hp (by linarith) h₂.le]

theorem clock_eq (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) :
    LongResponse.clock L p (v*k) = pos (PressureTilt.moved L p (v*k)) := by
  have he : L/((L+v*k)*p) = 1/(p*(1+v*k/L)) := by
    rw [show 1+v*k/L = (L+v*k)/L by field_simp]
    field_simp
  rw [LongResponse.clock,he,sqrt_div zero_le_one,sqrt_one,pos,PressureTilt.moved]

theorem pressure (hL : 0 < L) (hp : 0 < p) (hc : 0 < L+v*k) :
    factor L p v k * F pool (LongResponse.clock L p (v*k)) =
      PressureTilt.cost (F pool) L p (v*k) := by
  rw [PressureTilt.cost,clock_eq hL hp hc]
  congr 1
  have h : 0 < 1+v*k/L := by
    rw [show 1+v*k/L = (L+v*k)/L by field_simp]
    positivity
  have hs : 0 < spacing L p v k := Price.root_pos (by positivity) hc
  apply (pow_left_inj₀ (show 0 ≤ factor L p v k by unfold factor; positivity)
    (by unfold PressureBase.pref PressureBase.root; positivity) (by decide : 3 ≠ 0)).mp
  unfold factor PressureBase.pref
  rw [div_pow,spacing_cube hp hc,mul_pow,mul_pow,← pow_mul,mul_comm (2:ℕ) 3,pow_mul,
    PressureBase.cube (div_pos hp hL),PressureBase.cube h]
  field_simp

theorem adjust (hL : 4 ≤ L) (hp : L/2 ≤ p) (hv : |v*k| ≤ L/2) (hk : |k| ≤ c)
    (W : Path) (h : Fits 0 T D) :
    adjusted L p v k W D - factor L p v k * sumCost W (LongResponse.clock L p (v*k)) D
      ∈ Icc 0 (penalty L v c * reserve T W) := by
  have h₀ : 0 < L := by linarith
  have he (e) (he : e ∈ D) :
      LossTilt.cost L p v k (WienerCost.cubic e+1-LongResponse.clock L p (v*k)*xterm W e)
        (Local.noise W e) (LossTilt.q L p v k) -
      factor L p v k * bill W (LongResponse.clock L p (v*k)) e ∈
        Icc 0 (penalty L v c * mag W e) :=
    cost_bound h₀ hp hv hk _ (Q := Local.noise W e) ⟨div_nonneg (sq_nonneg _)
      (by linarith [(h.2 _ he).1]),(le_abs_self _).trans (basic W e).2.2.2.2⟩
  rw [adjusted,sumCost,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun e he' => (he e he').1,
    (Finset.sum_le_sum fun e he' => (he e he').2).trans ?_⟩
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_mag W h) (by unfold penalty; positivity)

end OracleCount.Penalised.Extreme.Fast.WienerTilt
