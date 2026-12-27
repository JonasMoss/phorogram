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

/-- A uniform quantitative comparison of the two mean counts per unit length,
with no assumptions on a Brownian pool. See oracle/notes/response-tubes.md,
From the derivative to the pressure. -/
theorem counts :
    ∀ᶠ p : ℝ in atTop, ∀ {m D L : ℕ} {A : Grid m}, Family A p D L →
      let g := PressureGaussian.mean (PressureGrid.rate A)
      p * |g (pos (p-1)) - g (pos (p+2))| ≤ 180 * p^(-(1:ℝ)/2500) := by
  filter_upwards [derivative,eventually_ge_atTop (4:ℝ)] with p ht hp m D L A h
  let g := PressureGaussian.mean (PressureGrid.rate A)
  have h₀ : 0 < p := by linarith
  obtain ⟨ha,hab,hbc,hcd,_,hac,hspan,_,_⟩ := PressureWindow.window hp
  have had := hab.trans (hbc.trans hcd)
  obtain ⟨x,hx,heq⟩ := exists_deriv_eq_slope g had
    (fun t h' => (ht h t h').1.continuousAt.continuousWithinAt)
    (fun t h' => (ht h t (Ioo_subset_Icc_self h')).1.differentiableWithinAt)
  have hi := (ht h x (Ioo_subset_Icc_self hx)).2
  have hx₀ := ha.trans hx.1
  have hd := sub_pos.mpr had
  rw [heq,abs_mul,abs_div,abs_of_pos hx₀,abs_of_pos hd,← mul_div_assoc,div_le_iff₀ hd] at hi
  have hq : p * (pos (p-1) - pos (p+2)) ≤ 12*x := by
    have hw := congrArg (fun y => y*pos p) (PressureWindow.sq h₀)
    linarith only [hw,mul_le_mul_of_nonneg_left hspan h₀.le,hac,hx.1]
  apply le_of_mul_le_mul_left _ hx₀
  linarith only [mul_le_mul_of_nonneg_left hi h₀.le,
    mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ p^(-(1:ℝ)/2500))]

/-- A quantitative slope jump given only the two endpoint trials on this family. -/
theorem jump (h : ∀ᶠ p in atTop, ∃ D L, Family (G p) p D L) {R : Pool}
    (he : Endpoints R (fun p => PressureGaussian.mean (PressureGrid.rate (G p)))) :
    ∀ᶠ p in atTop, 0 ≤ √p * (j R (p+1) - j R p) ∧
      √p * (j R (p+1) - j R p) ≤ 720 * p^(-(1:ℝ)/2500) + 184 * R.K * pos p := by
  filter_upwards [h,he,counts,eventually_ge_atTop (4:ℝ)] with p hg ht hc hp
  obtain ⟨_,_,ha⟩ := hg
  obtain ⟨s,r,hs,hr,h₁,h₂⟩ := ht
  obtain ⟨hl,hu⟩ := PressureCount.jump hp hs hr
  rw [h₁,h₂] at hu
  exact ⟨hl,by linarith only [hu,hc ha]⟩

end OracleCount.Penalised.Extreme.Fast.FlankTheorem
