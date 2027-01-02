module
public import Penalised.FastOuterCode
public import Penalised.FastOuterTable
import Mathlib.Tactic

/-! Each row of the physical exterior table is indexed by two anchor
locations and a partition code. Only the skip value requires a measurable
modification, taken under the law of the exterior sample. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterParams
open MeasureTheory Real Set OuterCode OuterFrame ScanWinShift

abbrev Param := ℝ × ℝ × Code

variable {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ} {X : Ξ → Fin n → ℝ}
  {s t l r A B : Ξ → ℝ} {c : Ξ → Code} {w y h τ ρ α z v σ a L ξ : ℝ}

theorem allowed_meas (w y h τ ρ : ℝ) (hA : Measurable A) (hB : Measurable B)
    (hc : Measurable c) :
    MeasurableSet {i | Allowed w y h τ ρ (A i) (B i) (decode (c i))} := by
  have he (i : Ξ) : Allowed w y h τ ρ (A i) (B i) (decode (c i)) ↔
      Valid w (decode (c i)) ∧ (y+h*A i,y+h*B i) ∈ decode (c i) ∧
      -3*ρ ≤ A i ∧ B i ≤ 3*ρ ∧ A i+ρ/2 ≤ 0 ∧ τ+ρ/2 ≤ B i :=
    ⟨fun H => ⟨H.frame.valid,H.frame.span,H.left,H.right,H.before,H.after⟩,
     fun ⟨u,f,x₁,x₂,x₃,x₄⟩ => ⟨⟨u,f⟩,x₁,x₂,x₃,x₄⟩⟩
  simp only [he]
  refine (valid_of_meas hc measurable_const).inter
    ((mem_of_meas hc ?_).inter ((measurableSet_le measurable_const hA).inter
    ((measurableSet_le hB measurable_const).inter
    ((measurableSet_le (hA.add_const _) measurable_const).inter
    (measurableSet_le measurable_const hB)))))
  fun_prop

theorem cdf_meas (hX : Measurable X) (ht : Measurable t) :
    Measurable fun i => leftCDF (X i) (t i) := by
  unfold leftCDF
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun j _ => ?_) _
  exact Measurable.ite (measurableSet_lt ((measurable_pi_apply j).comp hX) ht)
    measurable_const measurable_const

theorem deviation_meas (v σ y h a L : ℝ) (hX : Measurable X) (ht : Measurable t) :
    Measurable fun i => ScanObserved.deviation
      (ScanPower.observed (X i) v σ y h) a L (t i) := by
  have h₁ := cdf_meas hX (show Measurable fun i => y+h*t i by fun_prop)
  have h₂ := cdf_meas hX (measurable_const (a := y))
  unfold ScanObserved.deviation ScanPower.observed
  fun_prop

theorem outside_meas (α z v : ℝ) (hX : Measurable X) (hl : Measurable l)
    (hr : Measurable r) (hc : Measurable c) :
    Measurable fun i => outside α z v (X i) (l i) (r i) (decode (c i)) := by
  unfold outside
  refine ((criterion_of_meas α measurable_const hX hc).sub ?_).div_const _
  simp only [criterion,penalty,Finset.sum_singleton]
  have hm := mass_meas hX hl hr
  have hh := height_meas hX hl hr
  exact (measurable_const.mul ((hr.sub hl).mul ((phi_meas α).comp hh))).sub
    (measurable_const.mul ((hh.pow_const α).mul (measurable_const.sub hm)))

theorem affine_meas (α z v : ℝ) (hX : Measurable X) (hl : Measurable l)
    (hr : Measurable r) :
    Measurable fun i => ScanPower.affine α z v (X i) (l i) (r i) := by
  have hm := mass_meas hX hl hr
  unfold ScanPower.affine ScanPower.tangent
  fun_prop

theorem cost_meas (y h α z v σ a L : ℝ) (hX : Measurable X)
    (hA : Measurable A) (hB : Measurable B) (hc : Measurable c) :
    Measurable fun i => (OuterTable.row (X i) y h α z v σ a L (A i) (B i) (decode (c i))).D := by
  have hl : Measurable fun i => y+h*A i := by fun_prop
  have hr : Measurable fun i => y+h*B i := by fun_prop
  exact ((outside_meas α z v hX hl hr hc).add (affine_meas α z v hX hl hr)).sub_const (2*z)

/-- Jointly measurable physical table, with a supplied measurable skip score. -/
def params (w y h τ ρ α z v σ a L ξ : ℝ) (hX : Measurable X) (hs : Measurable s) :
    ScanWinMeas.Params (fun i => OuterTable.mk (X i) w y h τ ρ α z v σ a L ξ (s i)) Param where
  clock := measurable_const
  endpoint := measurable_const
  trend := measurable_const
  skip := hs
  domain := {q | Allowed w y h τ ρ q.2.1 q.2.2.1 (decode q.2.2.2)}
  feasible := allowed_meas w y h τ ρ measurable_snd.fst measurable_snd.snd.fst
    measurable_snd.snd.snd
  anchor := fun q => OuterTable.row (X q.1) y h α z v σ a L q.2.1 q.2.2.1 (decode q.2.2.2)
  left := measurable_snd.fst
  right := measurable_snd.snd.fst
  u := deviation_meas v σ y h a L (hX.comp measurable_fst) measurable_snd.fst
  w := deviation_meas v σ y h a L (hX.comp measurable_fst) measurable_snd.snd.fst
  cost := cost_meas y h α z v σ a L (hX.comp measurable_fst) measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd
  mem := by
    intro i e
    constructor
    · rintro ⟨A,B,F,hf,he⟩
      obtain ⟨p,rfl⟩ := decode_surjective F
      exact ⟨(A,B,p),hf,he⟩
    rintro ⟨⟨A,B,p⟩,hf,he⟩
    exact ⟨A,B,decode p,hf,he⟩

theorem skip_modification (μ : Measure Ξ) [SFinite μ] (hX : Measurable X)
    (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hb : y+h*τ ≤ 1)
    (ha : 0 ≤ α) (z v : ℝ) :
    ∃ s : Ξ → ℝ, Measurable s ∧
      (fun i => OuterSkip.best w y (y+h*τ) α z v (X i)) =ᵐ[μ] s := by
  obtain ⟨F,hF,he⟩ := OuterSkip.best_modification (μ := μ.map X) hw hw' hy hb ha v
    decode_surjective (skip_meas w y (y+h*τ)) (criterion_meas α z n)
  exact ⟨F ∘ X,hF.comp hX,ae_of_ae_map hX.aemeasurable he⟩

/-- A measurable parametrization of a version of the full table. All
anchors are unchanged for every sample. -/
theorem full_modification (μ : Measure Ξ) [SFinite μ] (hX : Measurable X)
    (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hb : y+h*τ ≤ 1)
    (ha : 0 ≤ α) (ρ z v σ a L ξ : ℝ) :
    ∃ D : Ξ → Table, Nonempty (ScanWinMeas.Params D Param) ∧
      (fun i => OuterTable.full (X i) w y h τ ρ α z v σ a L ξ) =ᵐ[μ] D := by
  obtain ⟨s,hs,he⟩ := skip_modification μ hX hw hw' hy hb ha z v
  refine ⟨_,⟨params w y h τ ρ α z v σ a L ξ hX hs⟩,?_⟩
  filter_upwards [he] with i hi
  exact congrArg (OuterTable.mk (X i) w y h τ ρ α z v σ a L ξ) hi

end OracleCount.Penalised.Extreme.Fast.OuterParams
