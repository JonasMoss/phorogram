module

public import PseudoRegular.WindowGapMap
public import PseudoRegular.SegmentLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

/-- Reverse the increments up to time 1, then continue with the negative of
the original motion. This gives a global pre-Brownian motion. -/
theorem reverse_preBrownian (h : IsPreBrownianReal W P) :
    IsPreBrownianReal (fun t ω => W (1-t) ω - W (max t 1) ω) P := by
  have := h.isGaussianProcess.isProbabilityMeasure
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ ?_ ?_
  · apply h.isGaussianProcess.of_isGaussianProcess
    intro t
    refine ⟨{1-t, max t 1},
      { toFun := fun x => x ⟨1-t, by simp⟩ - x ⟨max t 1, by simp⟩
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp; ring }, ?_⟩
    intro ω
    rfl
  · intro t
    rw [integral_sub (h.integrable_eval _) (h.integrable_eval _),
      h.integral_eval, h.integral_eval, sub_zero]
  · intro s t hst
    rw [covariance_fun_sub_fun_sub]
    · have h1 : 1-t ≤ (1-s : ℝ≥0) := tsub_le_tsub_left hst _
      have h2 : 1-s ≤ max t 1 := (tsub_le_self : 1-s ≤ (1 : ℝ≥0)).trans (le_max_right _ _)
      have h3 : 1-t ≤ max s 1 := (tsub_le_self : 1-t ≤ (1 : ℝ≥0)).trans (le_max_right _ _)
      have h4 : max s 1 ≤ max t 1 := max_le_max hst le_rfl
      simp only [h.covariance_fun_eval, min_eq_right h1, min_eq_left h2,
        min_eq_right h3, min_eq_left h4]
      rcases le_total s 1 with hs|hs
      · rw [max_eq_right hs, NNReal.coe_sub hs]
        ring
      · rw [max_eq_left hs, tsub_eq_zero_of_le hs, NNReal.coe_zero]
        ring
    all_goals exact (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- Read the increments from right to left, with new origin at zero. -/
def reverseWindow (x : Path) : Path :=
  ⟨fun t => x (unitInterval.symm t) - x 1,
    (x.continuous.comp unitInterval.continuous_symm).sub continuous_const⟩

theorem reverseWindow_meas : Measurable reverseWindow := by
  refine dense_window_embedding.measurable_comp_iff.mp (Measurable.of_eval fun n => ?_)
  exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

def reversePair (h : IsBrownianReal W P) (z δ : ℝ) (ω : Ω) : ℝ × Path :=
  (z + windowMk h δ (1-δ) ω 1 + windowMk h 0 δ ω 1, reverseWindow (windowMk h δ (1-δ) ω))

theorem reversePair_meas (h : IsBrownianReal W P) (z δ : ℝ) :
    Measurable (reversePair h z δ) :=
  ((measurable_const.add ((ContinuousMap.measurable_eval _).comp
    (windowMk_meas h δ (1-δ)))).add ((ContinuousMap.measurable_eval _).comp
      (windowMk_meas h 0 δ))).prodMk (reverseWindow_meas.comp (windowMk_meas h δ (1-δ)))

theorem reversePair_ae (h : IsBrownianReal W P) (z δ : ℝ) :
    ∀ᵐ ω ∂P, ∀ u : I, (reversePair h z δ ω).1 + (reversePair h z δ ω).2 u =
      z + W (1-(1-δ)*u.val).toNNReal ω := by
  filter_upwards [windowMk_ae h δ (1-δ),windowMk_ae h 0 δ,h.eval_zero_ae_eq_zero] with ω hF hG h0 u
  simp only [reversePair, reverseWindow, ContinuousMap.coe_mk,hF,hG,unitInterval.coe_symm_eq,
    show (1:I).val = 1 from rfl,mul_one,zero_add,Real.toNNReal_zero,h0]
  rw [show δ + (1-δ)*(1-u.val) = 1 - (1-δ)*u.val by ring]
  ring

/-- The reversed centered segment has the law of the segment beginning at zero. -/
theorem reverseWindow_law (h : IsBrownianReal W P) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    P.map (reverseWindow ∘ windowMk h δ (1-δ)) = P.map (windowMk h 0 (1-δ)) := by
  rw [windowMk_law h le_rfl (sub_pos.mpr hδ1)]
  refine segment_law (reverse_preBrownian h.toIsPreBrownianReal) h.toIsPreBrownianReal
    le_rfl (sub_pos.mpr hδ1) (reverseWindow_meas.comp
      (windowMk_meas h δ (1-δ))).aemeasurable (brownianWindow_meas h 0 1) ?_
    (brownianWindow_unit h)
  filter_upwards [windowMk_ae h δ (1-δ)] with ω hω u
  have hle : (1-δ)*u.val ≤ 1 :=
    (mul_le_of_le_one_right (sub_pos.mpr hδ1).le u.property.2).trans (by linarith)
  have hnn : 0 ≤ (1-δ)*u.val := mul_nonneg (sub_pos.mpr hδ1).le u.property.1
  have hle' : ((1-δ)*u.val).toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_mono hle
  have he : (1-(1-δ)*u.val).toNNReal = 1 - ((1-δ)*u.val).toNNReal := by
    ext
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hle), NNReal.coe_sub hle',
      Real.coe_toNNReal _ hnn, NNReal.coe_one]
  simp only [Function.comp_apply,reverseWindow,ContinuousMap.coe_mk,hω,unitInterval.coe_symm_eq,
    show (1:I).val = 1 from rfl, mul_one,zero_add,Real.toNNReal_zero,
    show δ + (1-δ)*(1-u.val) = 1 - (1-δ)*u.val by ring,
    show δ + (1-δ) = 1 by ring, Real.toNNReal_one,he, max_eq_right hle',
    tsub_zero,max_eq_right (zero_le_one : (0:ℝ≥0) ≤ 1)]
  ring

private theorem reverse_indep (h : IsBrownianReal W P) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    IndepFun (windowMk h δ (1-δ)) (fun ω => windowMk h 0 δ ω 1) P := by
  let a := fun i : Bool => if i then 0 else δ
  let d := fun i : Bool => if i then δ else 1-δ
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    cases i <;> simp [d,hδ.le,hδ1.le]
  have hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i := by
    intro i j
    cases i <;> cases j <;> simp [a,d]
  have hi := (windowMk_indep h hd hs).indepFun (by decide : false ≠ true)
  exact hi.comp measurable_id (ContinuousMap.measurable_eval (1 : I))

/-- On every positive cutoff the reversed path is absolutely continuous
relative to independent Gaussian initial height and fresh Brownian increments. -/
theorem reversePair_ac (h : IsBrownianReal W P) (z : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    P.map (reversePair h z δ) ≪ (gaussianReal 0 1).prod (P.map (windowMk h 0 (1-δ))) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let F := windowMk h δ (1-δ)
  let G := fun ω => windowMk h 0 δ ω 1
  let T := fun p : Path × ℝ => (z + p.1 1 + p.2, reverseWindow p.1)
  have ht : Measurable T :=
    ((measurable_const.add ((ContinuousMap.measurable_eval _).comp measurable_fst)).add
      measurable_snd).prodMk (reverseWindow_meas.comp measurable_fst)
  have hf : Measurable F := windowMk_meas h _ _
  have hg : Measurable G := (ContinuousMap.measurable_eval _).comp (windowMk_meas h _ _)
  have hi : P.map (fun ω => (F ω,G ω)) = (P.map F).prod (gaussianReal 0 δ.toNNReal) := by
    rw [(reverse_indep h hδ hδ1).map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    rw [window_endpoint h le_rfl hδ.le]
  change P.map (T ∘ fun ω => (F ω,G ω)) ≪ _
  rw [← Measure.map_map ht (hf.prodMk hg), hi, ← reverseWindow_law h hδ hδ1,
    ← Measure.map_map reverseWindow_meas hf]
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  rw [← Measure.prod_swap,Measure.map_apply measurable_swap hA] at hzero
  have hz : ∀ᵐ x ∂P.map F,
      gaussianReal 0 1 ((fun y => (y, reverseWindow x)) ⁻¹' A) = 0 :=
    ae_of_ae_map reverseWindow_meas.aemeasurable (Measure.measure_ae_null_of_prod_null hzero)
  rw [Measure.map_apply ht hA]
  refine Measure.measure_prod_null_of_ae_null (ht hA) ?_
  filter_upwards [hz] with x hx
  apply gaussianReal_absolutelyContinuous 0 (Real.toNNReal_pos.mpr hδ).ne'
  change volume ((fun y => z + x 1 + y) ⁻¹' ((fun y => (y,reverseWindow x)) ⁻¹' A)) = 0
  rw [measure_preimage_add]
  exact gaussianReal_absolutelyContinuous' 0 one_ne_zero hx

end OracleCount.PseudoRegular
