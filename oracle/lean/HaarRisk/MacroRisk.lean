module
public import HaarRisk.PiecewiseLimit
public import HaarRisk.MenuBound
public import HaarRisk.PrefixRecovery
import Mathlib.Tactic

/-! Insensitivity to initial splits for fixed H¹ signals. The hypotheses specify
coupled Gaussian realizations on the nodal approximations. No uniform lower
bound on the density or assumption on the optimal layout is used. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Finset ℝ} {X : ℝ → ℝ → Ω → ℝ} {f P : ℝ → ℝ}
    {F : SplitField ν S} {A : ℝ → ℝ → ℝ}

/-- The process X has the original clock. For each fine approximation we
couple a piecewise homogeneous process Y with a small difference clock.
Only the coupling for a single mesh at a time is needed. -/
structure NodalCoupling (μ : Measure Ω) (F : SplitField ν S) (P f : ℝ → ℝ)
    (X : ℝ → ℝ → Ω → ℝ) (A : ℝ → ℝ → ℝ) : Prop where
  clock : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m)
  mass : ∀ m, 1 ≤ m → A m 1-A m 0 ≤ 1/m
  approx : ∀ᶠ J : ℕ in atTop, ∃ Y C R B K, ∃ H : ℝ → ℝ → ℝ,
    Piecewise μ F P (nodal J f) (deriv (nodal J f)) Y C R B K ∧
    ∀ m, 1 ≤ m → GaussianClock μ (fun t ω => X m t ω-Y m t ω) (H m) ∧
      H m 1-H m 0 ≤ (∫ x in (0:ℝ)..1, (√(ext f x)-nodalNoise J f x)^2)/m

theorem h1_fixed_regret (hf : H1Density f) (hp : FieldProfile F P)
    (h : NodalCoupling μ F P f X A) (T : Tree) (ht : T.Allowed (fractionCuts S) 0 1) :
    Tendsto (fun m => ∫ ω, layoutRegret (fractionCuts S) (ext f) X T m ω ∂μ)
      atTop (𝓝 0) := by
  have hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1 := fun p h => F.interior ⟨p,h⟩
  obtain ⟨_,_,hvalid⟩ := fraction_balance S hs
  have hv := (hvalid T 0 1 zero_lt_one ht).zero_balance
  obtain ⟨E,hsub,hfull,het,hfree,γ,hγ,hforce⟩ := prefix_menu hv ht
  obtain ⟨η,hη,hη',hb⟩ := sub_menu_band hp.cut hs hsub hfull
  have ha : Tendsto (fun m => A m 1-A m 0) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ (eventually_atTop.mpr ⟨1,h.mass⟩)
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    rw [← (h.clock m hm).second zero_le_one]
    exact integral_nonneg fun _ => sq_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he' : 0 < ε/6 := by positivity
  obtain ⟨J,⟨Y,C,R,B,K,H,hy,hd⟩,hE,hD⟩ := (h.approx.and
    ((nodal_mean_menu μ hf hη hη' hb he').and
      (nodal_mean_transfer μ hf S hp.cut hs he'))).exists
  obtain ⟨_,hl,ha'⟩ := hy.limits hp
  filter_upwards [eventually_ge_atTop (1:ℝ),
    prefix_recovery hf.dens.toSignal h.clock ha hη hb hsub hγ hforce hv he',
    hl.sandwich hy.signal hp.cut hs hy.clock ha' ht he'] with m hm hr hlim
  have h₁ := (abs_le.mp (hE m hm _ _ _ _ _ (h.clock m hm) (hy.clock m hm)
    (hd m hm).1 (h.mass m hm) (hd m hm).2)).2
  have h₂ := (abs_le.mp (hD m hm _ _ _ _ _ (h.clock m hm) (hy.clock m hm)
    (hd m hm).1 (h.mass m hm) (hd m hm).2)).1
  have h₃ : meanValue μ E (nodal J f) (Y m) m ≤
      ∫ ω, layout (fractionCuts S) (nodal J f) Y T m ω ∂μ :=
    integral_mono (oracle_integrable _ _ _ (hy.clock m hm).measurable
      ((hy.clock m hm).integrable_sq 0 1)) (layout_int (hy.clock m hm) hv)
        (menu_le_layout _ _ hv het hfree m)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (regret_nonneg (ext f) X hv ht m))]
  unfold layoutRegret
  rw [integral_sub (layout_int (h.clock m hm) hv) (oracle_integrable _ _ _
    (h.clock m hm).measurable ((h.clock m hm).integrable_sq 0 1))]
  change (∫ ω, layout (fractionCuts S) (ext f) X T m ω ∂μ) -
    meanValue μ (fractionCuts S) (ext f) (X m) m < ε
  linarith only [he,hr,h₁,h₂,h₃,hlim.1,hlim.2]

/-- A common integrable upper bound for the excess cost of *every* coarse
layout, including a layout selected using the realization of X itself. -/
theorem h1_macro_regret (hf : H1Density f) (hp : FieldProfile F P)
    (h : NodalCoupling μ F P f X A) {a : ℝ} (ha : 0 < a) :
    ∃ E : ℝ → Ω → ℝ, (∀ m, 1 ≤ m → Integrable (E m) μ) ∧
      Tendsto (fun m => ∫ ω, E m ω ∂μ) atTop (𝓝 0) ∧
      ∀ m ω, ∀ T : Tree, T.Allowed (fractionCuts S) 0 1 →
        (∀ e ∈ T.bins 0 1, a ≤ e.2-e.1) →
        0 ≤ layoutRegret (fractionCuts S) (ext f) X T m ω ∧
          layoutRegret (fractionCuts S) (ext f) X T m ω ≤ E m ω :=
  uniform_of_fixed (fun p h => F.interior ⟨p,h⟩) h.clock (h1_fixed_regret hf hp h) ha

end OracleCount.HaarRisk
