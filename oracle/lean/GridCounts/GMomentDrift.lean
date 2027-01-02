module
public import GridCounts.GMomentBridge
public import GridCounts.GMomentTransfer
public import GridCounts.GMomentFee
public import GridCounts.CostWindow
public import GridCounts.CostVisitMoment
public import GridCounts.CostGrid
public import GridCounts.VisitGaps
public import KernelSlope.UniformDensity
import Mathlib.Tactic

/-! # Uniform second moment in the drifted Gaussian problem B

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). Use the same
linear target in both fits, and allow the affine correction to the
Gaussian mass from the empirical bridge. The cheaper sample price
then bounds the Gaussian count by three times the sample budget.
-/

open Asymptotics Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ}
  {a R D β₀ : ℝ}

theorem moment_mesh (hg : SampleRegime cubeTime G) (R : ℝ) :
    ∀ᶠ n in atTop, 2*R ≤ cubeTime n ∧ cubeTime n * (G n/cubeTime n) ≤ (n:ℝ) := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2*R),hg.root,hg.size,hg.many.eventually_ge_atTop 1]
    with n hr hT hG hn
  rw [mul_div_cancel₀ _ hT.ne']
  exact ⟨hr,(one_le_div hG).mp hn⟩

/-- Uniform in the center, the grid window, the slope and the signed
price. The product law is the grid marginal at a fixed slope. -/
theorem drift_second_of_rates (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : SampleRegime cubeTime G)
    (hgrid : (fun n => (G n/cubeTime n)^((4:ℝ)/5)*log (G n/cubeTime n)) =o[atTop] cubeTime)
    (hsmall : ∀ H : ℝ, ∀ᶠ n in atTop, H*(G n/cubeTime n)*
      stepRate (G n/cubeTime n) 1 (log (n:ℝ)/cubeTime n) (stepOmega 0 n) ≤ 1/2)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hb : 0 ≤ β₀) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      ∀ {k : ℕ} {l r x s β : ℝ} {t : Fin (k+1) → Icc l r},
        WindowGrid T Λ x R t → 0 < k → |s| ≤ D → |β| ≤ β₀ →
        binMoment ((normalProduct (gridDrift f T x s t) (gridVariance f T t)).map gridPath)
          Λ s (β*Λ^(-(6:ℝ)/5)) 2 ≤ B := by
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  obtain ⟨F,hF⟩ := visit_density_slope hf
  obtain ⟨C,hC,K,hK,hcouple⟩ := moment_bridge hf' hF hR
  obtain ⟨H,hH,hctrl⟩ := step_control hD hR hC.le (show 0 ≤ β₀+1 by positivity)
  obtain ⟨B,hB,hbudget⟩ := step_budget_moment hf.continuousOn hp hg
    hgrid hD hF.nonneg hb hR
  refine ⟨9*B+K,by positivity,?_⟩
  filter_upwards [hcouple,hbudget,moment_mesh hg R,hg.root,hg.size,
    hg.fine.eventually_ge_atTop 1,eventually_gt_atTop 0,
    hsmall H,
    (stepOmega_tendsto 0).eventually (gt_mem_nhds zero_lt_one)]
    with n hcouple' hbudget' hmesh hT hgn hΛ hn hsmall homega
  intro T Λ k l r x s β t ht hk hs hβ
  obtain ⟨hlr,hw⟩ := ht.length_bound hk
  obtain ⟨hi,hb'⟩ := hbudget' (a := l) ht.left hlr.le ht.right (hF.restrict ht.left ht.right) hw
  obtain ⟨Ω,mΩ,μ,hμ,X,Z,E,hX,hZ,hpZ,he,hE,hgood⟩ := hcouple' ht.left hlr.le ht.right hw
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr hμ
  rw [← hpZ.drift_law hf' ht s, Measure.map_map (measurable_driftPath ..) hZ]
  refine moment_transfer ht hk hΛ (ht.cells_le hmesh.1 hmesh.2) hX
    ((measurable_driftPath ..).comp hZ) hi hb' he hE ?_
  have hq : BoundedSlope l r D (stepLine f x s) := by
    have hd : Differentiable ℝ (stepLine f x s) := fun v => (stepLine_deriv f x s v).differentiableAt
    refine ⟨hD,hd.continuous.continuousOn,hd.differentiableOn,fun v _ => ?_⟩
    rwa [(stepLine_deriv f x s v).deriv]
  have ho := stepOmega_nonneg (le_refl 0) n
  have hdq := (step_line_slopes (x := x) f hq hs ho
    (fun v _ => by rw [(stepLine_deriv f x s v).deriv,sub_self,abs_zero]; exact ho)).2
  have hu := div_nonneg (Real.log_natCast_nonneg n) hT.le
  filter_upwards [hgood,hX.quasiMeasurePreserving.ae (step_budget_ae f n l (G n))] with ω hω hx
  intro hω'
  obtain ⟨c,hclose⟩ := hω hω'
  obtain ⟨y,j,hy,hy',hopt,hc⟩ := moment_fee hf' hT (cubeTime_cube n) hgn ht hk (Z ω) s β c
  exact hc.trans (StepControl.window
    (hctrl hT (cubeTime_cube n) hΛ hlr.le hw hu homega.le hq hq hdq hclose)
    hn hT hΛ hH.le hu ho hsmall hlr hq hx hβ hy hy' (Or.inr hopt)).1

/-- Polynomial grids below the Theorem 2 exponent. -/
theorem drift_second (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : SampleRegime cubeTime G)
    (ha : a < 7/11) (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hb : 0 ≤ β₀) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      ∀ {k : ℕ} {l r x s β : ℝ} {t : Fin (k+1) → Icc l r},
        WindowGrid T Λ x R t → 0 < k → |s| ≤ D → |β| ≤ β₀ →
        binMoment ((normalProduct (gridDrift f T x s t) (gridVariance f T t)).map gridPath)
          Λ s (β*Λ^(-(6:ℝ)/5)) 2 ≤ B :=
  drift_second_of_rates hf hp hg (step_grid_small hg ha hG)
    (step_small_price hg ha hG (le_refl 0)) hR hD hb

end OracleCount.GridCone
