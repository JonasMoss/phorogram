module

public import PseudoRegular.RunExcess
import Mathlib.Tactic

/-! Transfer the oracle's L¹ and expected loss limits to the fitted histogram. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot
open BudgetPilot (Rule)

variable {B : Rule} {f : ℝ → ℝ} {K : ℕ → ℕ} {c : ℕ → ℝ}

/-- The target may vary with n, as it does for oscillating subcritical caps. -/
structure Tracks (B : Rule) (f : ℝ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ) : Prop where
  integrable : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n)
  l1 : Tendsto (fun n : ℕ => ∫ X,
    |(n:ℝ)^(2/3:ℝ) * histLoss f X (B n (K n) X) - c n| ∂sampleLaw f n) atTop (𝓝 0)
  mean : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    (∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) - c n) atTop (𝓝 0)

theorem Tracks.converges {C : ℝ} (ht : Tracks B f K (fun _ => C)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 C) := by
  simpa only [sub_add_cancel,zero_add] using ht.mean.add_const C

theorem UniformFit.transfer (hu : UniformFit B f) (h : H1Density f)
    (hk : ∀ᶠ n in atTop, 0 < K n)
    (ho : Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ)*runLoss f X (K n) - c n|
      ∂sampleLaw f n) atTop (𝓝 0)) : Tracks B f K c := by
  have := h.prob
  obtain ⟨hi,he⟩ := hu.selected (k := fun n _ => K n) (fun _ => measurable_const)
    (hk.mono fun _ hn _ => hn)
  have hfit : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n) := by
    filter_upwards [hi,hk,eventually_gt_atTop 0] with n hn hp hn'
    simpa only [runExcess,Pi.add_def,sub_add_cancel] using hn.add (runLoss_int h hn' hp)
  let D (n : ℕ) (X : Fin n → ℝ) := (n:ℝ)^(2/3:ℝ) * histLoss f X (B n (K n) X) - c n
  have hl : Tendsto (fun n => ∫ X, |D n X| ∂sampleLaw f n) atTop (𝓝 0) := by
    have hh := he.add ho
    rw [zero_add] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [hi,hfit,hk,eventually_gt_atTop 0] with n hd hf hp hn
    let r := (n:ℝ)^(2/3:ℝ)
    have hr : 0 ≤ r := by unfold r; positivity
    have h1 := hd.const_mul r
    have h2 := (((runLoss_int h hn hp).const_mul r).sub (integrable_const (c n))).abs
    refine (integral_mono ((hf.const_mul r).sub (integrable_const (c n))).abs
      (h1.add h2) fun X => ?_).trans_eq ?_
    · change |r * histLoss f X (B n (K n) X) - c n| ≤
        r * runExcess B f n (K n) X + |r * runLoss f X (K n) - c n|
      refine (abs_sub_le _ (r * runLoss f X (K n)) _).trans ?_
      rw [← mul_sub]
      exact add_le_add (abs_of_nonneg (mul_nonneg hr (hu.bound n _ hp X).1)).le le_rfl
    · rw [integral_add' h1 h2,integral_const_mul]
      rfl
  refine ⟨hfit,hl,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hfit,hl.eventually_lt_const hε] with n hf hn
  unfold D at hn
  have hu' := abs_integral_le_integral_abs.trans_lt hn
  rw [integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hu'
  rwa [Real.dist_eq,sub_zero]

end OracleCount.PseudoRegular
