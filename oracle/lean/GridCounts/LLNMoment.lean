module
public import GridCounts.LLNWindow
public import GridCounts.LLNGrid
public import GridCounts.CostEvent
import Mathlib.Tactic

/-! # Two second moments for a window with a random slope

For oracle/notes/ratio-one-general.md §5, Step 4. On the observed data
we use the visit budget outside the strong approximation failure set.
At the same slope on an independent path we use the fixed-slope bound.
Neither estimate requires a rate in the two-window comparison.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ}
  {C A R D β₀ : ℝ}

def LLNMoment (f : ℝ → ℝ) (n : ℕ) (Λ R C A D β₀ B : ℝ) : Prop :=
  ∀ (w : CountWindow (cubeTime n) Λ R)
    {J : Measure (LocalPoints × w.Path)} [IsProbabilityMeasure J]
    {S : (Fin n → ℝ) → ℝ} {β : ℝ},
    StrongWindow f n w.l w.r C (A/cubeTime n) (A/cubeTime n) J →
    (∃ U, MeasurableSet U ∧ (iidLaw (densLaw f) n).real U ≤ 8/(n:ℝ) ∧
      ∀ X ∉ U, |S X| ≤ D) → |β| ≤ β₀ →
    ∃ E, MeasurableSet E ∧ (stepData f n J).real E ≤ (A+8)/cubeTime n ∧
      (∫ z in Eᶜ, w.count f β (z.2,S z.1) ^ 2 ∂stepData f n J) ≤ B ∧
      ∀ z ∉ E, (∫ v, w.count f β (v,S z.1) ^ 2 ∂J.snd) ≤ B

private theorem restricted_second {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → Ω'} {F : Ω → ℝ} {V : Ω' → ℝ}
    {E : Set Ω} {B : ℝ} (hX : MeasurePreserving X μ ν)
    (hi : Integrable (fun x => V x ^ 2) ν) (hb : (∫ x, V x ^ 2 ∂ν) ≤ B)
    (hE : MeasurableSet E) (hn : ∀ z, 0 ≤ F z) (h : ∀ z ∉ E, F z ≤ 3*V (X z)) :
    (∫ z in Eᶜ, F z ^ 2 ∂μ) ≤ 9*B := by
  have hi' : Integrable (fun z => V (X z) ^ 2) μ := hX.integrable_comp_of_integrable hi
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi'.const_mul 9).integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem hE.compl] with z hz
    exact (pow_le_pow_left₀ (hn z) (h z hz) 2).trans_eq (by ring)
  refine (setIntegral_le_integral (hi'.const_mul 9)
    (.of_forall fun _ => mul_nonneg (by norm_num) (sq_nonneg _))).trans ?_
  rw [integral_const_mul]
  rw [← hX.map_eq] at hi hb
  rw [integral_map hX.aemeasurable hi.aestronglyMeasurable] at hb
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem lln_moment (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hR : 0 < R) (hC : 0 < C) (A : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ β₀) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, LLNMoment f n (G n/cubeTime n) R C A D β₀ B := by
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  obtain ⟨F,hF⟩ := visit_density_slope hf
  have hgrid := log_grid_small (by norm_num : (1:ℝ) ≤ 11/10) hg.regime hg.rate
  obtain ⟨B,hB,hbudget⟩ := step_budget_moment hf.continuousOn hp hg.regime
    hgrid hD hF.nonneg hb hR.le
  obtain ⟨B',hB',hideal⟩ := drift_second_of_rates hf hp hg.regime hgrid hg.small_price hR.le hD hb
  obtain ⟨H,hH,hctrl⟩ := step_control hD hR.le hC.le (show 0 ≤ β₀+1 by positivity)
  refine ⟨9*B+B',by positivity,?_⟩
  filter_upwards [hbudget,hideal,hg.regime.root,hg.regime.size,hg.fine.eventually_ge_atTop 1,
    eventually_gt_atTop 0,hg.small_price H,
    (stepOmega_tendsto 0).eventually (gt_mem_nhds zero_lt_one),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1]
    with n hbudget' hideal' hT hgn hΛ hn hsmall homega hn'
  intro w J hJ S β hj hU hβ
  obtain ⟨U,hmU,hpU,hS⟩ := hU
  obtain ⟨hlr,hw⟩ := w.grid.length_bound w.pos
  obtain ⟨E,hE,hμ,he⟩ := hj.cost_event hf' hn w.grid.left w.grid.right w.l (G n) hmU
  refine ⟨E,hE,hμ.trans ?_,?_,?_⟩
  · rw [add_div]
    have ht : cubeTime n ≤ (n:ℝ) := Real.rpow_le_self_of_one_le hn' (by norm_num)
    exact add_le_add le_rfl (hpU.trans (div_le_div_of_nonneg_left (by norm_num) hT ht))
  · obtain ⟨hi,hb'⟩ := hbudget' (a := w.l) w.grid.left hlr.le w.grid.right
      (hF.restrict w.grid.left w.grid.right) hw
    have hX : MeasurePreserving Prod.fst (stepData f n J) (iidLaw (densLaw f) n) :=
      ⟨measurable_fst,stepData_fst f n J⟩
    refine le_trans (restricted_second hX hi hb' hE
      (fun z => w.count_nonneg f β (z.2,S z.1)) ?_) (le_add_of_nonneg_right hB'.le)
    intro z hz
    obtain ⟨hzU,heq,hclose⟩ := he z hz
    rw [mul_div_assoc] at hclose
    let q := stepLine f w.x (S z.1)
    have hq : BoundedSlope w.l w.r D q := by
      have hd : Differentiable ℝ q := fun v => (stepLine_deriv f w.x (S z.1) v).differentiableAt
      refine ⟨hD,hd.continuous.continuousOn,hd.differentiableOn,fun v _ => ?_⟩
      unfold q
      rw [(stepLine_deriv f w.x (S z.1) v).deriv]
      exact hS z.1 hzU
    have ho := stepOmega_nonneg (le_refl 0) n
    have hdq : BoundedSlope w.l w.r (stepOmega 0 n) (q-q) := by
      rw [sub_self]
      exact ⟨ho,continuousOn_const,differentiableOn_const _,fun _ _ => by simpa using ho⟩
    have hu := div_nonneg (log_natCast_nonneg n) hT.le
    obtain ⟨y,j,hy,hy',hopt,hc⟩ :=
      moment_fee hf' hT (cubeTime_cube n) hgn w.grid w.pos z.2 (S z.1) β 0
    simp only [zero_mul,add_zero] at hopt
    exact hc.trans (StepControl.window
      (hctrl hT (cubeTime_cube n) hΛ hlr.le hw hu homega.le hq hq hdq hclose)
      hn hT hΛ hH.le hu ho hsmall hlr hq heq hβ hy hy' (Or.inr hopt)).1
  · intro z hz
    rw [w.integral_count_pow hj.gaussian hf']
    exact (hideal' w.grid w.pos (hS _ (he z hz).1) hβ).trans
      (le_add_of_nonneg_left (by positivity))

end OracleCount.GridCone
