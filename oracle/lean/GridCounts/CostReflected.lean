module
public import GridCounts.CostStatement
public import GridCounts.CostGrid
public import GridCounts.VisitGaps
import Mathlib.Tactic

/-! # Window cost comparison for the reflected Gaussian pilot

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
On the two grid ranges the price comparison controls all counts on
the good event using the sample maximum from Lemma 2. The same
conditional path kernel also gives agreement with the ideal pair.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem reflected_window_cost {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0}
    {G b : ℕ → ℝ} {d ζ R β₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hlip : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1)) (hb : FifthRange b)
    (hg : SampleRegime cubeTime G) (hd : d < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^d)
    (hz : 0 < ζ) (hR : 0 < R) (hβ : 0 ≤ β₀) :
    ReflectedCost f b G ζ R β₀ := by
  have hp' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t := fun t ht => (hp t ht).le
  have hf' := smooth_h1_density hf hp'
  obtain ⟨C,hC,hpath⟩ := pilot_path_uniform hf hp hb.bandwidth.1 (local_bandwidth hb.bandwidth.2)
  obtain ⟨D,hD,A,hA,hpilot⟩ := step_pilot_slopes hf hp' hlip hb hz hR
  obtain ⟨H,hH,hcost⟩ := step_control hD hR.le hC.le (show 0 ≤ β₀+1 by positivity)
  obtain ⟨F,hF⟩ := visit_density_slope hf
  obtain ⟨B,hB,hbudget⟩ := step_budget_moment hf.continuousOn hp hg
    (step_grid_small hg hd hG) hD hF.nonneg hβ hR.le
  refine ⟨C,hC,D,hD,A,hA,3*H,by positivity,B,hB,fun ε he => ?_⟩
  have he' : 0 < ε/2 := half_pos he
  have hε := half_le_self he.le
  have htail : Tendsto (fun n : ℕ => 8/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hg.root,hg.fine.eventually_ge_atTop 1,
    hpath hz hR.le he',hpilot,hbudget,step_small_price hg hd hG hA H,
    htail.eventually (gt_mem_nhds he')] with n hn ht hL hJ ho hK hs ht'
  intro a x l r hx hl hlr hr h₁ h₂
  have hl' := hz.le.trans hl
  have hr' := hr.trans (sub_le_self _ hz.le)
  have hw : cubeTime n*(r-l) ≤ 2*R := by
    rw [← le_div_iff₀' ht,mul_div_assoc]
    linarith only [h₁,h₂]
  obtain ⟨hi,hbound⟩ := hK (a := a) hl' hlr.le hr' (hF.restrict hl' hr') hw
  obtain ⟨J,hprob,hj,_,hag⟩ := hJ hx hl' hlr.le hr' h₁ h₂
  obtain ⟨hω,bad,hbad,hμ,hg'⟩ := ho
  obtain ⟨E,hE,hm,hgood⟩ := hj.cost_event hf' hn hl' hr' a (G n) hbad
  refine ⟨hi,hbound,J,hprob,⟨hj.record,hj.gaussian,?_⟩,?_,E,hE,?_,?_⟩
  · obtain ⟨V,hV,hv,hv'⟩ := hj.bound
    exact ⟨V,hV,hv.trans hε,hv'.trans hε⟩
  · intro χ hχ
    obtain ⟨P,hP,hp₁,hp₂,hp₃⟩ := hag χ hχ
    exact ⟨P,hP,hp₁,hp₂,hp₃.trans hε⟩
  · exact hm.trans ((add_le_add le_rfl (hμ.trans (le_of_lt ht'))).trans_eq (add_halves ε))
  · intro z hz' χ hχ
    obtain ⟨hb',heq,hclose⟩ := hgood z hz'
    obtain ⟨hg₁,hq,hgq⟩ := hg' z.1 hb' hx hχ hl hlr.le hr h₁ h₂
    have hu := div_nonneg (Real.log_natCast_nonneg n) ht.le
    rw [mul_div_assoc] at hclose
    intro β y k
    exact StepControl.window (hcost ht (cubeTime_cube n) hL hlr.le hw hu hω hg₁ hq hgq hclose)
      hn ht hL hH.le hu (stepOmega_nonneg hA n) hs hlr hg₁ heq

end OracleCount.GridCone
