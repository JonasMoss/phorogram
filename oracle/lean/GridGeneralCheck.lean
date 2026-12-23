import GridGeneral

/-! Audit of the theorems on critical grids.
Run with `lake env lean oracle/lean/GridGeneralCheck.lean`. -/

open OracleCount OracleCount.GridGeneral OracleCount.SharpRisk OracleCount.GeneralPilot
open MeasureTheory Set Filter
open scoped Topology

#print axioms modelRisk_subadd
#print axioms gridC_tendsto
#print axioms gridC_scale
#print axioms cell_limit
#print axioms cell_average
#print axioms grid_block_lower
#print axioms endErr_mean
#print axioms grid_critical_risk
#print axioms grid_pilot_risk
#print axioms through_add_around
#print axioms psi_mem
#print axioms site_limit
#print axioms site_two
#print axioms flat_site
#print axioms grid_critical_count

variable {f : ℝ → ℝ} {G : ℕ → ℕ} {l : ℝ}

/-- The risk on a critical grid, for every density in H¹[0,1]. -/
example (h : H1Density f) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1/l))) :=
  grid_critical_risk h hl hG

/-- The two extreme counts have the same limit. -/
example (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    let Ψ := l * ∫ x in (0:ℝ)..1, {x | deriv f x ≠ 0}.indicator
      (fun x => psi (deriv f x ^ 2 / (l^3 * f x))) x
    Tendsto (fun n : ℕ => ∫ X, |gridMinOf f (G n) X / (n:ℝ)^(1/3:ℝ) - Ψ| ∂sampleLaw f n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ X, |gridMaxOf f (G n) X / (n:ℝ)^(1/3:ℝ) - Ψ| ∂sampleLaw f n)
      atTop (𝓝 0) :=
  grid_critical_count h hz hl hG

example {θ : ℝ} (hθ : 0 < θ) : psi θ ∈ Ioc (0:ℝ) 1 := psi_mem hθ

/-! ### Nonuniform grids -/
#print axioms placed_critical_risk
#print axioms placed_risk
#print axioms placed_uniform
#print axioms placed_weak_duality
#print axioms placed_optimal
#print axioms placed_risk_indep
#print axioms score_placement
#print axioms mixed_l1
#print axioms uniform_loss
#print axioms best_placement
#print axioms exists_best
#print axioms sharpC_lt_phi
#print axioms placement_glb

/-- Knots with density (1-ε) f^{1/3}|f'|^{2/3}/J + ε. -/
example {ε : ℝ} (h : H1Density f) (hl : 0 < l) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hJ : 0 < ∫ x in (0:ℝ)..1, f x ^ (1/3:ℝ) * |deriv f x| ^ (2/3:ℝ))
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    let ρ := mixed (fun x => f x ^ (1/3:ℝ) * |deriv f x| ^ (2/3:ℝ)) ε
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, SharpRisk.knotLoss f X (placed ρ (G n)) ∂sampleLaw f n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * ρ x)))) :=
  placed_critical_risk h h0 hl (score_placement h hJ h1) hG
