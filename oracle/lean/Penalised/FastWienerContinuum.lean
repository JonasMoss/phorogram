module
public import Penalised.FastWienerTheorem
import Mathlib.Tactic

/-! The same pressure is the infimum for arbitrary continuous-cut competitors. Only an integrable upper bound on their cost is needed. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerContinuum
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb WienerMove WienerGrid FlankMesh FlankExample
open scoped Classical

variable {T H t z p : ℝ}

/-- Long blocks with a lower cost bound uniform over every allowed partition,
including partitions chosen after seeing the path. -/
theorem blocks (ht : |t| ≤ 1) :
    ∀ᶠ p : ℝ in atTop, ∃ H : ℝ, 4 ≤ H ∧
      Lower t H (H*(F pool t-(pos p^4)^2) + WienerRepair.price) := by
  filter_upwards [eventually_ge_atTop (125:ℝ),eventually_ge_atTop (WienerClock.moment 8),
    eventually_ge_atTop WienerRepair.price,eventually_ge_atTop (2*K+4),
    FlankMesh.growing.eventually (eventually_ge_atTop 1025)]
    with p hp ha hb hk hlen
  obtain ⟨m,D,G,hg,_,hs⟩ := exists_grid hp
  have h₀ : 0 < p := by linarith
  have h₁ : 1 ≤ p := by linarith
  have hh : p^8 ≤ m*G.step := by
    rw [hg.horizon]
    have hv : 0 < FlankBudget.len p := lt_of_lt_of_le (by norm_num : (0:ℝ)<5) (RigidityScale.large hp)
    exact (div_le_iff₀ hv).mp (Nat.le_ceil _)
  have hT : 4 ≤ m*G.step := by linarith [le_self_pow₀ h₁ (by decide : 8 ≠ 0)]
  have hu : aligned G (1/2) := by
    have := aligned_add G (x := 0) ⟨0,by simp⟩ (FlankMesh.divs hg hlen).1 512
    norm_num at this ⊢
    exact this
  have hl : G.step ≤ 1/p^6 :=
    hs.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by decide)))
  have hm : G.step ≤ 1/2 :=
    hl.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [le_self_pow₀ h₁ (by decide : 6 ≠ 0)]))
  have hv := WienerError.lower hg.full hu hm (by positivity) hl ht hT (WienerNear.moment h₁ ha hg hs)
  have hq := PressureTuple.lower pool (member (picking hg.full (by linarith) t)) t
  exact ⟨_,hT,weaken hv (by linarith only [WienerNear.combine hp hh hb hk,
    mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ m*G.step)])⟩

theorem bound (ht : |t| ≤ 1) (hT : 1 ≤ T) (h : Upper t T z) :
    T*F pool t ≤ z := by
  have hz : Tendsto pos atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have he : Tendsto (fun p => T*(F pool t-(pos p^4)^2)) atTop (𝓝 (T*F pool t)) := by
    simpa using (tendsto_const_nhds (x := F pool t) |>.sub ((hz.pow 4).pow 2)).const_mul T
  refine le_of_tendsto he ?_
  filter_upwards [blocks ht] with p hp
  obtain ⟨H,hH,hb⟩ := hp
  exact versus hb hH ht h hT

def possible (t : ℝ) := {y | ∃ T : ℝ, 1 ≤ T ∧ Upper t T (T*y)}

theorem infimum (ht : |t| ≤ 1) : IsGLB (possible t) (F pool t) := by
  constructor
  · rintro y ⟨T,hT,h⟩
    exact le_of_mul_le_mul_left (bound ht hT h) (zero_lt_one.trans_le hT)
  intro y hy
  apply WienerPool.above
  intro T D h
  have hl : obj (tuple T D) t ∈ possible t := by
    exact ⟨T,h.large,_,WienerAverage.integrable h t,(WienerAverage.identity h t).le,
      fun W => ⟨_,h.valid W,le_rfl⟩⟩
  rw [WienerAverage.identity h t]
  exact mul_le_mul_of_nonneg_left (hy hl) (by linarith [h.large])

end OracleCount.Penalised.Extreme.Fast.WienerContinuum
