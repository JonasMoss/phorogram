module
public import Penalised.FastFlankAllowance
import Mathlib.Tactic

/-! A uniform bound for the finite Gaussian scale derivative from the mesh and horizon alone. See oracle/notes/response-tubes.md, Finite Gaussian score bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankTheorem
open Real Set Filter Topology PressureGrid PressureSlope RigidityTheorem FlankBudget SurvivalGrid SurvivalMenu FlankMesh FlankScales FlankAllowance PressureScore
open scoped Classical

theorem input :
    ∀ᶠ p : ℝ in atTop, ∀ {m D L : ℕ} {G : Grid m}, Family G p D L →
    ∀ t ∈ Icc (pos (p+2)) (pos (p-1)), ∃ N K J : ℕ,
      FlankFinite.Input G 1 p t (SurvivalScale.threshold p) (FlankAllowance.allowance p) 4
        (SurvivalScale.budget p) L N K J := by
  filter_upwards [eventually_ge_atTop (125:ℝ),growing.eventually (eventually_ge_atTop 1025),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),SurvivalScale.setup]
    with p hp hk hl hsetup m D L G h t ht
  have he := FlankMesh.experiment h hk
  have hH : 2050 ≤ m*G.step := le_trans (by change 2050 ≤ 2*len p; linarith) he.horizon
  have h₀ := hsetup t ht h.full (divs h hk).1 hH
  obtain ⟨N,K,J,hc⟩ := FlankScales.choose hp hk h
  have hr : 0 < SurvivalDyadic.radius G J := by
    have := G.pos
    unfold SurvivalDyadic.radius
    positivity
  have ha : SurvivalDyadic.radius G J ≤ 1/8 := by
    linarith [hc.small,mul_le_mul_of_nonneg_right hk hr.le]
  exact ⟨N,K,J,he,hc.grid,hc.positive,group_size h hk,hc.width,hc.length,ht,h₀,
    ⟨h₀.threshold,h₀.positive,ha,SurvivalScale.curvature (by linarith) ht.1 hr
      (FlankScales.curvature hp hk hc),SurvivalScale.chord h₀⟩,
    (SurvivalScale.exact_threshold (by linarith)).ge,FlankAllowance.size h hc hp hk hl⟩

theorem correlation :
    ∀ᶠ p : ℝ in atTop, ∀ {m D L : ℕ} {G : Grid m}, Family G p D L →
    ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
      |corr (PressureGrid.rate G) t| ≤ 15*p^(-(1:ℝ)/2500) := by
  filter_upwards [input,FlankFinite.correlation zero_le_one,
    RefreshPowers.logs FlankAllowance.factor (7/2) (show 0 < exponent by unfold exponent; norm_num)]
    with p hi hc hu m D L G h t ht
  obtain ⟨_,_,_,hf⟩ := hi h t ht
  exact hc hf (by rw [show (1:ℝ)/2500 = exponent/5 by unfold exponent; norm_num]; exact hu)

/-- The derivative is for the winning count per unit length. The price interval
and the family of grids are both uniform in the displayed estimate. -/
theorem derivative :
    ∀ᶠ p : ℝ in atTop, ∀ {m D L : ℕ} {G : Grid m}, Family G p D L →
    ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
      DifferentiableAt ℝ (PressureGaussian.mean (PressureGrid.rate G)) t ∧
      |t * deriv (PressureGaussian.mean (PressureGrid.rate G)) t| ≤ 15*p^(-(1:ℝ)/2500) := by
  filter_upwards [correlation,eventually_gt_atTop (0:ℝ)] with p hc hp m D L G h t ht
  have hpos := (show 0 < pos (p+2) by unfold pos; positivity).trans_le ht.1
  obtain ⟨hd,he⟩ := PressureScore.identity (PressureGrid.statistic G) hpos
  exact ⟨hd,by rw [he]; exact hc h t ht⟩

variable {d : ℝ → ℕ} {G : ∀ p, Grid (d p)}

theorem experiments (h : ∀ᶠ p in atTop, ∃ D L, Family (G p) p D L) :
    RefreshPowers.Experiments G := by
  refine ⟨exponent,by unfold exponent; constructor <;> norm_num,FlankAllowance.factor,7/2,?_⟩
  filter_upwards [h,input,FlankFinite.witness zero_le_one] with p hp hi hw
  obtain ⟨_,_,hg⟩ := hp
  refine ⟨hg.full.half,?_⟩
  intro t ht
  obtain ⟨_,_,_,hf⟩ := hi hg t ht
  exact hw hf

open PressureTuple PressureScale

theorem shape (h : ∀ᶠ p in atTop, ∃ D L, Family (G p) p D L) {R : Pool}
    (he : Endpoints R (fun p => PressureGaussian.mean (PressureGrid.rate (G p)))) :
    Shape (F R) (j R) :=
  PressureGrid.of_grid G he (experiments h).correlation

end OracleCount.Penalised.Extreme.Fast.FlankTheorem
