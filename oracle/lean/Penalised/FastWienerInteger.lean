module
public import Penalised.FastWienerContinuum
import Mathlib.Tactic

/-! Integrable upper and lower comparisons for every integer horizon, with the same pressure and deterministic boundary constant. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerInteger
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb WienerMove WienerGrid FlankMesh FlankExample
open scoped Classical

variable {m n : ℕ} {G : Grid m} {t δ ε : ℝ}

theorem mesh (hn : 0 < n) (hd : 0 < δ) :
    ∃ (m : ℕ) (G : Grid m), Full G ∧ m*G.step = n ∧ aligned G (1/2) ∧ G.step ≤ 1/2 ∧
      G.step ≤ δ ∧ (∫ W, fine G W ∂wiener) ≤ δ^10 := by
  let M := WienerClock.moment 8
  have hM : 0 ≤ M := integral_nonneg fun _ => by dsimp; positivity
  let w := min (1/2) (min δ (δ^10 / (((n:ℝ)+1)*(M+1))))
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hw (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨G,hg,he,hT⟩ := FlankExample.menu n (j+1) hn
  have hk : G.step = (1/2:ℝ)^(j+1) := by
    rw [div_pow,one_pow,eq_div_iff (by positivity),mul_comm]
    exact he
  have hh : G.step ≤ w := hk.trans_le
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans hj.le)
  have h₁ := (le_min_iff.mp hh).1
  have h₂ := (le_min_iff.mp (le_min_iff.mp hh).2)
  have hu : aligned G (1/2) := by
    refine ⟨2^j,?_⟩
    push_cast
    rw [pow_succ] at he
    linarith only [he]
  refine ⟨_,G,hg,hT,hu,h₁,h₂.1,?_⟩
  rw [fine_avg]
  have h₃ := (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)*(M+1))).mp h₂.2
  have h₄ := pow_le_of_le_one G.pos.le (by linarith : G.step ≤ 1) (by decide : 3 ≠ 0)
  calc
    _ = ((n:ℝ)+G.step)*G.step^3*M := by rw [← hT]; unfold M; ring
    _ ≤ ((n:ℝ)+1)*G.step*(M+1) := by
      have := G.pos
      gcongr <;> linarith
    _ ≤ _ := by linarith only [h₃]

theorem both (hn : 4 ≤ n) (ht : |t| ≤ 1) (he : 0 < ε) :
    Lower t n (n*(F pool t-ε)) ∧
    Upper t n (n*(F pool t+ε) + WienerRepair.price) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hk : 0 < 2*K+4 := by linarith [WienerReserve.one]
  obtain ⟨m,G,hg,hT,hu,hs,hl,hf⟩ := mesh (n := n) (by omega) (div_pos he hk)
  have hw := WienerError.lower hg hu hs (div_pos he hk) hl ht (by linarith) hf
  have h := picking hg (by linarith) t
  have hi := WienerAverage.identity h t
  have hl' := mul_le_mul_of_nonneg_left (PressureTuple.lower pool (member h) t)
    (show 0 ≤ m*G.step by linarith)
  have hh := WienerLimit.finite hw (by linarith) ht
  rw [mul_div_cancel₀ _ hk.ne'] at hw hh
  rw [hT] at hw hh hl' hi h
  refine ⟨weaken hw (by linarith only [hl']),_,WienerAverage.integrable h t,?_,
    fun W => ⟨_,h.valid W,le_rfl⟩⟩
  linarith only [hh,hi]

end OracleCount.Penalised.Extreme.Fast.WienerInteger
