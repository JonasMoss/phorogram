module
public import HaarRisk.RecursiveModel
import Mathlib.Tactic

/-! A second moment bound without independence. Jensen's inequality gives
the same delay inequality for the second moment as for the mean. -/
open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.SplitField

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Finset ℝ} (F : SplitField μ S)

omit [IsProbabilityMeasure μ] in
private theorem leaf_sq (x : ℝ) (ω : Ω) : F.best x ω ^ 2 ≤
    2*(exp (2*x)/12)^2 + 2*exp (-x)^2 * F.Z ω ^ 4 := by
  have h := pow_le_pow_left₀ (F.best_nonneg x ω) (F.best_le x ω .leaf) 2
  rw [cost] at h
  nlinarith only [h,sq_nonneg (exp (2*x)/12 - exp (-x)*F.Z ω^2)]

theorem best_sq_int (h4 : Integrable (fun ω => F.Z ω ^ 4) μ) (x : ℝ) :
    Integrable (fun ω => F.best x ω ^ 2) μ := by
  refine ((integrable_const (2*(exp (2*x)/12)^2)).add
    (h4.const_mul (2*exp (-x)^2))).mono' ((F.best_meas x).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact F.leaf_sq x ω

theorem best_sq_bounded (h4 : Integrable (fun ω => F.Z ω ^ 4) μ) (hne : S.Nonempty) :
    ∃ M : ℝ, ∀ᶠ x in atTop, (∫ ω, F.best x ω ^ 2 ∂μ) ≤ M := by
  let g := fun x => ∫ ω, F.best x ω ^ 2 ∂μ
  have law : DelayLaw (logSteps S) g := by
    apply F.delay_of_split hne
    intro x p
    have aux (y : ℝ) (φ : Ω → Ω) (hp : MeasurePreserving φ μ μ) :
        Integrable (fun ω => F.best y (φ ω)^2) μ ∧
        (∫ ω, F.best y (φ ω)^2 ∂μ) = g y := by
      have hi := F.best_sq_int h4 y
      refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
      have hm : AEStronglyMeasurable (fun ω => F.best y ω ^ 2) (μ.map φ) :=
        hp.map_eq.symm ▸ hi.aestronglyMeasurable
      exact (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])
    obtain ⟨il,el⟩ := aux (x+log p.val) _ (F.leftLaw p)
    obtain ⟨ir,er⟩ := aux (x+log (1-p.val)) _ (F.rightLaw p)
    rw [← el,← er,← integral_const_mul,← integral_const_mul,
      ← integral_add (il.const_mul _) (ir.const_mul _)]
    apply integral_mono (F.best_sq_int h4 x) ((il.const_mul _).add (ir.const_mul _))
    intro ω
    refine (pow_le_pow_left₀ (F.best_nonneg x ω) (F.best_split x p ω) 2).trans ?_
    have hj (a b : ℝ) : (p.val*a+(1-p.val)*b)^2 ≤ p.val*a^2+(1-p.val)*b^2 := by
      nlinarith only [mul_nonneg (mul_nonneg (F.interior p).1.le
        (sub_nonneg.mpr (F.interior p).2.le)) (sq_nonneg (a-b))]
    exact hj _ _
  obtain ⟨W,_,hp⟩ := law.persist
  let c := 2*(exp (2*(0+W))/12)^2
  have hi : Integrable (fun ω => c + 2*F.Z ω^4) μ := (integrable_const c).add (h4.const_mul 2)
  refine ⟨_,eventually_atTop.mpr ⟨0,hp 0 (∫ ω, c + 2*F.Z ω^4 ∂μ) ?_⟩⟩
  intro x hx
  apply integral_mono (F.best_sq_int h4 x) hi
  intro ω
  refine (F.leaf_sq x ω).trans (add_le_add ?_ ?_)
  · unfold c
    gcongr
    exact hx.2
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
    nlinarith [exp_pos (-x)]

end OracleCount.HaarRisk.SplitField
