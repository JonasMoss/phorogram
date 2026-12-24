module
public import HaarRisk.Localization
public import HaarRisk.Piecewise
import Mathlib.Tactic

/-! Localization at a finite set of coefficient changes. A field profile
is shared by all homogeneous blocks, including all their legal rescalings. -/
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Finset ℝ} {X : ℝ → ℝ → Ω → ℝ} {f g P : ℝ → ℝ}
    {F : SplitField ν S} {R A : ℝ → ℝ → ℝ} {B : Finset ℝ} {K : ℝ}

structure FieldProfile (F : SplitField ν S) (P : ℝ → ℝ) : Prop where
  cut : S.Nonempty
  fourth : Integrable (fun ω => F.Z ω ^ 4) ν
  siblings : ∃ p : S, ∀ x, (∫ ω, F.best (x+log p.val) (F.left p ω) *
      F.best (x+log (1-p.val)) (F.right p ω) ∂ν) =
        F.risk (x+log p.val) * F.risk (x+log (1-p.val))
  periods : ∀ s ∈ AddSubgroup.closure (logSteps S), ∀ x, P (x+s) = P x
  limit : Tendsto (fun x => F.risk x-P x) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
theorem SplitField.has_profile (F : SplitField ν S) (p : S)
    (h4 : Integrable (fun ω => F.Z ω ^ 4) ν)
    (hc : ∀ x, (∫ ω, F.best (x+log p.val) (F.left p ω) *
      F.best (x+log (1-p.val)) (F.right p ω) ∂ν) =
        F.risk (x+log p.val) * F.risk (x+log (1-p.val))) :
    ∃ P, Continuous P ∧ FieldProfile F P := by
  obtain ⟨P,hc',hp,ht⟩ := F.exists_profile ⟨p,p.property⟩
  exact ⟨P,hc',⟨⟨p,p.property⟩,h4,⟨p,hc⟩,hp,ht⟩⟩

omit [IsProbabilityMeasure μ] in
theorem Piecewise.limits (h : Piecewise μ F P f g X A R B K) (hp : FieldProfile F P) :
    ∃ M, BlockLimit μ (fractionCuts S) f X R B M ∧
      Tendsto (fun m => A m 1-A m 0) atTop (𝓝 0) := by
  obtain ⟨p,hc⟩ := hp.siblings
  refine ⟨_,h.blockLimit p hp.fourth hc hp.periods hp.limit
    (lt_min (F.interior p).1 (sub_pos.mpr (F.interior p).2)) (min_le_left _ _) (min_le_right _ _),?_⟩
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := K)).div_atTop tendsto_id)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    rw [← (h.clock m hm).second zero_le_one]
    exact integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    have hr : reachable (fractionCuts S) (0,1) :=
      ⟨.leaf,zero_lt_one,trivial,by simp [Tree.bins]⟩
    simpa using h.increments m hm _ hr

theorem piecewise_localization (h : Piecewise μ F P f g X A R B K) (hp : FieldProfile F P) :
    Tendsto (fun m => meanValue μ (fractionCuts S) f (X m) m - (R m 1-R m 0))
      atTop (𝓝 0) ∧
    ∀ T : Tree, T.Allowed (fractionCuts S) 0 1 →
      Tendsto (fun m => ∫ ω, layoutRegret (fractionCuts S) f X T m ω ∂μ) atTop (𝓝 0) := by
  obtain ⟨_,hl,ha⟩ := h.limits hp
  have hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1 := fun p h => F.interior ⟨p,h⟩
  exact ⟨hl.mean_limit h.signal hp.cut hs h.clock ha,
    fun _ => hl.fixed_regret h.signal hp.cut hs h.clock ha⟩

end OracleCount.HaarRisk
