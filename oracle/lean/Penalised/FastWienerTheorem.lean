module
public import Penalised.FastWienerNear
import Mathlib.Tactic

/-! Endpoint trials and the unit pressure increment, with no Brownian hypotheses. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerTheorem
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb WienerMove WienerGrid FlankMesh FlankExample PressureDilation PressureScale
open scoped Classical

/-- Uniform in the amplitude and on all eligible grids with the two size bounds. -/
theorem trial :
    ∀ᶠ p : ℝ in atTop, ∀ {m D L : ℕ} {G : Grid m}, Family G p D L →
      p^8 ≤ m*G.step → G.step ≤ 1/p^30 →
      ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
        Trial pool (tuple (m*G.step) (pick G t)) t (pos p^4) ∧
        N (tuple (m*G.step) (pick G t)) = PressureGaussian.mean (PressureGrid.rate G) t := by
  filter_upwards [WienerNear.near,WienerWide.eventual,eventually_ge_atTop (125:ℝ),
    FlankMesh.growing.eventually (eventually_ge_atTop 1025)]
    with p hn hw hp hk m D L G h hH hd t ht
  have he := FlankMesh.experiment h hk
  have hh : 1 ≤ (m:ℝ)*G.step := by linarith [he.horizon,RigidityScale.large hp]
  exact ⟨⟨member (picking h.full hh t),hn h hH hd t ht,hw he t ht⟩,WienerAverage.counts G t⟩

theorem endpoints {d : ℝ → ℕ} {G : ∀ p, Grid (d p)}
    (h : ∀ᶠ p in atTop, ∃ D L, Family (G p) p D L ∧
      p^8 ≤ d p*(G p).step ∧ (G p).step ≤ 1/p^30) :
    Endpoints pool (fun p => PressureGaussian.mean (PressureGrid.rate (G p))) := by
  filter_upwards [h,trial,eventually_ge_atTop (4:ℝ)] with p hg ht hp
  obtain ⟨_,_,ha,hh,hd⟩ := hg
  obtain ⟨_,h₁,h₂,h₃,_⟩ := PressureWindow.window hp
  have he := (h₁.trans (h₂.trans h₃)).le
  obtain ⟨hs,hc⟩ := ht ha hh hd _ (left_mem_Icc.mpr he)
  obtain ⟨hr,hd'⟩ := ht ha hh hd _ (right_mem_Icc.mpr he)
  exact ⟨_,_,hs,hr,hc,hd'⟩

theorem realized :
    ∃ (d : ℝ → ℕ) (G : ∀ p, Grid (d p)),
      (∀ᶠ p in atTop, ∃ D L, Family (G p) p D L) ∧
      Endpoints pool (fun p => PressureGaussian.mean (PressureGrid.rate (G p))) := by
  obtain ⟨d,G,hg,_⟩ := FlankExample.family
  refine ⟨d,G,?_,endpoints ?_⟩
  · filter_upwards [eventually_ge_atTop (125:ℝ)] with p hp
    obtain ⟨_,h,_⟩ := hg p hp
    exact ⟨_,_,h⟩
  filter_upwards [eventually_ge_atTop (125:ℝ)] with p hp
  obtain ⟨_,h,hd⟩ := hg p hp
  refine ⟨_,_,h,?_,hd.2⟩
  rw [h.horizon]
  have hk : 0 < FlankBudget.len p := lt_of_lt_of_le (by norm_num : (0:ℝ)<5) (RigidityScale.large hp)
  exact (div_le_iff₀ hk).mp (Nat.le_ceil _)

/-- The compact Brownian pool satisfies the shape condition required by the empirical reduction. -/
theorem shape : Shape (F pool) (j pool) := by
  obtain ⟨_,_,hm,he⟩ := realized
  exact FlankTheorem.shape hm he

theorem jump :
    ∀ᶠ p : ℝ in atTop, 0 ≤ √p * (j pool (p+1) - j pool p) ∧
      √p * (j pool (p+1) - j pool p) ≤ 720 * p^(-(1:ℝ)/2500) + 184 * pool.K * pos p := by
  obtain ⟨_,_,hm,he⟩ := realized
  exact FlankTheorem.jump hm he

theorem unit_increment :
    Tendsto (fun p => √p * (j pool (p+1) - j pool p)) atTop (𝓝 0) :=
  shape.unit

end OracleCount.Penalised.Extreme.Fast.WienerTheorem
