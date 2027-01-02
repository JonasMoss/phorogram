module

public import PseudoRegular.ThinLevel
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d t N : ℝ}

/-- An interval containing every initial height visiting zero along a given path. -/
def blockCap (v : ℝ × Path) : ℝ :=
  (Icc (-‖v.2‖) ‖v.2‖).indicator (1 : ℝ → ℝ) v.1

theorem blockCap_meas : Measurable blockCap := by
  have hm : MeasurableSet {v : ℝ × Path | v.1 ∈ Icc (-‖v.2‖) ‖v.2‖} :=
    (measurableSet_le measurable_snd.norm.neg measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd.norm)
  exact Measurable.ite hm measurable_const measurable_const

theorem blockCap_nonneg (v : ℝ × Path) : 0 ≤ blockCap v :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem thinVisit_le_blockCap (v : ℝ × Path) : thinVisit (levelK v) ≤ blockCap v := by
  unfold thinVisit
  split
  · next hn =>
    obtain ⟨_,⟨u,hu,rfl⟩⟩ := hn
    change v.1 + v.2 u = 0 at hu
    have ht := v.2.norm_coe_le_norm u
    rw [Real.norm_eq_abs,abs_le] at ht
    have hv : v.1 ∈ Icc (-‖v.2‖) ‖v.2‖ := by constructor <;> linarith
    rw [blockCap,indicator_of_mem hv]
    exact le_rfl
  exact blockCap_nonneg _

theorem blockCap_slice (x : Path) : (∫ y : ℝ, blockCap (y,x)) = 2*‖x‖ := by
  change (∫ y, (Icc (-‖x‖) ‖x‖).indicator (1 : ℝ → ℝ) y) = _
  rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith [norm_nonneg x])]
  ring

theorem blockCap_integrable (h : IsBrownianReal W P) (hd : 0 < d) :
    Integrable blockCap (volume.prod (P.map (windowMk h 0 d))) := by
  have := h.isGaussianProcess.isProbabilityMeasure
  refine (integrable_prod_iff' blockCap_meas.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards with x
    change Integrable ((Icc (-‖x‖) ‖x‖).indicator (1 : ℝ → ℝ)) volume
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (C := (1:ℝ)) isCompact_Icc.measure_lt_top.ne
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (blockCap_nonneg _), blockCap_slice]
  rw [integrable_map_measure (by fun_prop) (windowMk_meas h 0 d).aemeasurable]
  exact ((windowMk_memLp h le_rfl hd 1 (by simp)).integrable le_rfl).norm.const_mul 2

def visitBound (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ :=
  2 * ∫ x, ‖x‖ ∂P.map (brownianWindow W 0 1)

theorem visitBound_nonneg (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    0 ≤ visitBound W P := mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)

theorem blockCap_integral (h : IsBrownianReal W P) (hd : 0 < d) :
    (∫ v, blockCap v ∂volume.prod (P.map (windowMk h 0 d))) =
      visitBound W P * √d := by
  have := h.isGaussianProcess.isProbabilityMeasure
  rw [integral_prod_symm _ (blockCap_integrable h hd), windowMk_law h le_rfl hd]
  simp_rw [blockCap_slice]
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg d)]
  rw [integral_const_mul,integral_const_mul,visitBound]
  ring

theorem thinVisit_levelBlock_integrable (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    Integrable (fun v => thinVisit (levelBlock W v a d)) (volume.prod P) := by
  refine Integrable.congr ?_ (thinVisit_levelBlock_ae h a hd).symm
  refine (brownianBlock_law h ha hd).integrable_comp_of_integrable ?_
  refine (blockCap_integrable h hd).mono'
    (thinVisit_meas.comp levelK_meas).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (thinVisit_nonneg _)]
  exact thinVisit_le_blockCap _

theorem thinVisit_levelBlock_integral (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    (∫ v, thinVisit (levelBlock W v a d) ∂volume.prod P) ≤ visitBound W P * √d := by
  have hm := brownianBlock_law h ha hd
  rw [← blockCap_integral h hd, ← hm.map_eq, integral_map hm.measurable.aemeasurable
    blockCap_meas.aestronglyMeasurable]
  refine integral_mono_ae (thinVisit_levelBlock_integrable h ha hd)
    (hm.integrable_comp_of_integrable (blockCap_integrable h hd)) ?_
  filter_upwards [thinVisit_levelBlock_ae h a hd] with v hv
  rw [hv]
  exact thinVisit_le_blockCap _

end OracleCount.PseudoRegular
