module

public import HaarRisk.SelfAverage
public import HaarRisk.SplitMoment
public import HaarRisk.PhaseShift
import Mathlib.Tactic

/-! # The limiting profile in L¹ and the cost of committing to a finite shape

Optimizing after a fixed finite set of initial splits has vanishing mean
regret. This part needs only child marginal laws. For L¹ convergence to the
profile we also require uncorrelated sibling optima for one split. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

/-- All the internal splits of the first shape are preserved. -/
inductive Shape.Extends {S : Finset ℝ} : Shape S → Shape S → Prop where
  | leaf (T : Shape S) : Extends .leaf T
  | fork {L R U V : Shape S} (p : S) (hl : Extends L U) (hr : Extends R V) :
      Extends (.fork p L R) (.fork p U V)

namespace SplitField
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset ℝ}
  (F : SplitField μ S)

/-- Force the given finite prefix, then optimize freely at its leaves. -/
def commit (x : ℝ) (ω : Ω) : Shape S → ℝ
  | .leaf => F.best x ω
  | .fork p L R => p.val * commit (x+log p.val) (F.left p ω) L +
      (1-p.val) * commit (x+log (1-p.val)) (F.right p ω) R

theorem best_le_commit (x : ℝ) (ω : Ω) (T : Shape S) : F.best x ω ≤ F.commit x ω T := by
  induction T generalizing x ω with
  | leaf => exact le_rfl
  | fork p L R ih jh =>
    rw [commit]
    exact (F.best_split x p ω).trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _) (F.interior p).1.le)
      (mul_le_mul_of_nonneg_left (jh _ _) (sub_nonneg.mpr (F.interior p).2.le)))

private theorem approx_commit {ε : ℝ} (hε : 0 < ε) (x : ℝ) (ω : Ω) (T : Shape S) :
    ∃ U : Shape S, T.Extends U ∧ F.cost x ω U < F.commit x ω T + ε := by
  induction T generalizing x ω with
  | leaf =>
    obtain ⟨U,hU⟩ := exists_lt_of_ciInf_lt
      (show F.best x ω < _ from lt_add_of_pos_right _ hε)
    exact ⟨U,.leaf _,hU⟩
  | fork p L R ih jh =>
    obtain ⟨U,hu,hU⟩ := ih (x+log p.val) (F.left p ω)
    obtain ⟨V,hv,hV⟩ := jh (x+log (1-p.val)) (F.right p ω)
    refine ⟨.fork p U V,.fork p hu hv,?_⟩
    rw [cost,commit]
    linarith only [mul_lt_mul_of_pos_left hU (F.interior p).1,
      mul_lt_mul_of_pos_left hV (sub_pos.mpr (F.interior p).2)]

theorem commit_eq_inf (x : ℝ) (ω : Ω) (T : Shape S) :
    F.commit x ω T = ⨅ U : {U : Shape S // T.Extends U}, F.cost x ω U.val := by
  have hle {T U : Shape S} (he : T.Extends U) : F.commit x ω T ≤ F.cost x ω U := by
    induction he generalizing x ω with
    | leaf => exact F.best_le x ω _
    | fork p _ _ ih jh =>
      rw [commit,cost]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (F.interior p).1.le)
        (mul_le_mul_of_nonneg_left (jh _ _) (sub_nonneg.mpr (F.interior p).2.le))
  obtain ⟨U,hu,-⟩ := F.approx_commit one_pos x ω T
  have : Nonempty {U : Shape S // T.Extends U} := ⟨⟨U,hu⟩⟩
  refine le_antisymm (le_ciInf fun U => hle U.property) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨V,hv,hV⟩ := F.approx_commit hε x ω T
  exact lt_of_le_of_lt (ciInf_le (f:=fun U : {U : Shape S // T.Extends U} => F.cost x ω U.val)
    ⟨F.commit x ω T,forall_mem_range.mpr (fun U => hle U.property)⟩ ⟨V,hv⟩) hV

variable [IsProbabilityMeasure μ]

theorem commit_int (x : ℝ) (T : Shape S) : Integrable (fun ω => F.commit x ω T) μ := by
  induction T generalizing x with
  | leaf => exact F.best_int x
  | fork p L R ih jh =>
    have h₁ := ih (x+log p.val)
    have h₂ := jh (x+log (1-p.val))
    simp only [commit]
    exact ((((F.leftLaw p).integrable_comp h₁.aestronglyMeasurable).mpr h₁).const_mul _).add
      ((((F.rightLaw p).integrable_comp h₂.aestronglyMeasurable).mpr h₂).const_mul _)

theorem commit_fork_mean (x : ℝ) (p : S) (L R : Shape S) :
    (∫ ω, F.commit x ω (.fork p L R) ∂μ) =
      p.val * (∫ ω, F.commit (x+log p.val) ω L ∂μ) +
      (1-p.val) * ∫ ω, F.commit (x+log (1-p.val)) ω R ∂μ := by
  have aux (y : ℝ) (T : Shape S) (φ : Ω → Ω) (hp : MeasurePreserving φ μ μ) :
      Integrable (fun ω => F.commit y (φ ω) T) μ ∧
      (∫ ω, F.commit y (φ ω) T ∂μ) = ∫ ω, F.commit y ω T ∂μ := by
    have hi := F.commit_int y T
    refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
    have hm : AEStronglyMeasurable (fun ω => F.commit y ω T) (μ.map φ) :=
      hp.map_eq.symm ▸ hi.aestronglyMeasurable
    exact (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])
  obtain ⟨iL,eL⟩ := aux (x+log p.val) L _ (F.leftLaw p)
  obtain ⟨iR,eR⟩ := aux (x+log (1-p.val)) R _ (F.rightLaw p)
  simp only [commit]
  rw [integral_add (iL.const_mul _) (iR.const_mul _),integral_const_mul,integral_const_mul,eL,eR]

theorem risk_shifts (p : S) :
    Tendsto (fun x => F.risk (x+log p.val)-F.risk x) atTop (𝓝 0) ∧
    Tendsto (fun x => F.risk (x+log (1-p.val))-F.risk x) atTop (𝓝 0) := by
  obtain ⟨P,_,hp,ht⟩ := F.exists_profile ⟨p,p.property⟩
  have aux (a : ℝ) (ha : -a ∈ logSteps S) :
      Tendsto (fun x => F.risk (x+a)-F.risk x) atTop (𝓝 0) := by
    have ha' : a ∈ AddSubgroup.closure (logSteps S) := by
      simpa using (AddSubgroup.closure (logSteps S)).neg_mem (AddSubgroup.subset_closure ha)
    have h := (ht.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).sub ht
    simpa only [Function.comp_apply,id_eq,hp a ha',sub_sub_sub_cancel_right,sub_zero] using h
  exact ⟨aux _ ⟨p,p.property,Or.inl rfl⟩,aux _ ⟨p,p.property,Or.inr rfl⟩⟩

/-- No joint-law assumption is needed to force any fixed finite prefix. -/
theorem commit_regret (_hS : S.Nonempty) (T : Shape S) :
    Tendsto (fun x => ∫ ω, F.commit x ω T - F.best x ω ∂μ) atTop (𝓝 0) := by
  simp_rw [integral_sub (F.commit_int _ _) (F.best_int _)]
  change Tendsto (fun x => (∫ ω, F.commit x ω T ∂μ) - F.risk x) atTop (𝓝 0)
  induction T with
  | leaf => simp [commit,risk]
  | fork p L R ih jh =>
    obtain ⟨hl,hr⟩ := F.risk_shifts p
    have hL := (ih.comp (tendsto_atTop_add_const_right atTop (log p.val) tendsto_id)).add hl
    have hR := (jh.comp (tendsto_atTop_add_const_right atTop (log (1-p.val)) tendsto_id)).add hr
    have h := (hL.const_mul p.val).add (hR.const_mul (1-p.val))
    simp only [add_zero,mul_zero,Function.comp_apply,id_eq] at h
    refine h.congr fun x => ?_
    rw [F.commit_fork_mean]
    ring

theorem profile_l1_of_limit (p : S)
    (h4 : Integrable (fun ω => F.Z ω ^ 4) μ)
    (hc : ∀ x, (∫ ω, F.best (x+log p.val) (F.left p ω) *
      F.best (x+log (1-p.val)) (F.right p ω) ∂μ) =
        F.risk (x+log p.val) * F.risk (x+log (1-p.val)))
    {P : ℝ → ℝ} (ht : Tendsto (fun x => F.risk x-P x) atTop (𝓝 0)) :
    Tendsto (fun x => ∫ ω, |F.best x ω-P x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨hl,hr⟩ := F.risk_shifts p
  have h := (F.self_average p (F.best_sq_int h4) (F.best_sq_bounded h4 ⟨p,p.property⟩)
    hc hl hr).add ht.abs
  simp only [abs_zero,add_zero] at h
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun x => ?_) h
  have hi (c : ℝ) : Integrable (fun ω => |F.best x ω-c|) μ :=
    ((F.best_int x).sub (integrable_const c)).abs
  have h' := integral_mono (hi (P x))
    ((hi (F.risk x)).add (integrable_const |F.risk x-P x|))
    (fun ω => abs_sub_le (F.best x ω) (F.risk x) (P x))
  rwa [integral_add' (hi _) (integrable_const _),integral_const,probReal_univ,one_smul] at h'

/-- Convergence to a deterministic continuous profile in mean absolute error. -/
theorem profile_l1 (p : S) (h4 : Integrable (fun ω => F.Z ω ^ 4) μ)
    (hc : ∀ x, (∫ ω, F.best (x+log p.val) (F.left p ω) *
      F.best (x+log (1-p.val)) (F.right p ω) ∂μ) =
        F.risk (x+log p.val) * F.risk (x+log (1-p.val))) :
    ∃ P : ℝ → ℝ, Continuous P ∧
      (∀ a ∈ AddSubgroup.closure (logSteps S), ∀ x, P (x+a) = P x) ∧
      Tendsto (fun x => ∫ ω, |F.best x ω-P x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨P,hP,hp,ht⟩ := F.exists_profile ⟨p,p.property⟩
  exact ⟨P,hP,hp,F.profile_l1_of_limit p h4 hc ht⟩

end SplitField
end OracleCount.HaarRisk
