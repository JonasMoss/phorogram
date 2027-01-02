module

public import PseudoRegular.SkeletonFilter
public import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open scoped Topology
local notation "I" => unitInterval
local notation "Path" => C(unitInterval, ℝ)

abbrev blockTimes (j : ℕ) := skeletonTimes (fun _ : Unit => univ) (fun _ => false) j

def blockValues (j : ℕ) (X : Path) (u : blockTimes j) : ℝ := X u.val

theorem blockValues_meas (j : ℕ) : Measurable (blockValues j) :=
  Measurable.of_eval fun u => ContinuousMap.measurable_eval u.val

/-- Fixed-time observation of a bounded path score. Approximation in L¹
is enough since the curve levels will be quantized before testing them. -/
theorem block_approx {μ : Measure Path} [IsFiniteMeasure μ] {X : Path → ℝ} {B : ℝ}
    (hm : AEMeasurable X μ) (hb : 0 ≤ B) (hx : ∀ x, X x ∈ Icc (0:ℝ) B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ f : (blockTimes j → ℝ) → ℝ, Measurable f ∧
      (∀ x, f x ∈ Icc (0:ℝ) B) ∧ (∫ x, |f (blockValues j x) - X x| ∂μ) < ε := by
  let F := skeletonFilter (Y := @id Path) measurable_id (fun _ : Unit => univ) (fun _ => false)
  let Y := hm.mk X
  have hy : Measurable Y := hm.measurable_mk
  have hi : Integrable X μ := integrable_of_le_of_le hm.aestronglyMeasurable
    (Eventually.of_forall fun x => (hx x).1) (Eventually.of_forall fun x => (hx x).2)
    (integrable_const _) (integrable_const _)
  have hm' : Measurable[⨆ j, F j] (@id Path) :=
    skeletonFilter_limit measurable_id (fun _ => isOpen_univ) _
  have ht := (hi.congr hm.ae_eq_mk).tendsto_ae_condExp (ℱ := F)
    (show StronglyMeasurable[⨆ j, F j] Y from (hy.comp hm').stronglyMeasurable)

  let C := fun j x => min B (max 0 (μ[Y | F j] x))
  have hc (j) : Measurable[F j] (C j) :=
    measurable_const.min (measurable_const.max stronglyMeasurable_condExp.measurable)
  have hb' (j x) : C j x ∈ Icc (0:ℝ) B := ⟨le_min hb (le_max_left _ _),min_le_left _ _⟩
  have hg : Tendsto (fun j => ∫ x, |C j x - X x| ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Path ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun j =>
      (((hc j).mono (F.le j) le_rfl).aemeasurable.sub hm).norm.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro j
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_abs]
        exact abs_sub_le_of_nonneg_of_le (hb' j x).1 (hb' j x).2 (hx x).1 (hx x).2
    filter_upwards [ht,hm.ae_eq_mk] with x ht heq
    have ha := ((tendsto_const_nhds (x := B)).min
      ((tendsto_const_nhds (x := (0:ℝ))).max ht)).sub_const (X x)
    simpa only [← heq,max_eq_right (hx x).1,min_eq_right (hx x).2,sub_self,abs_zero] using ha.abs
  filter_upwards [hg.eventually_lt_const he] with j hj
  obtain ⟨f,hf,hg'⟩ := (hc j).exists_eq_measurable_comp (f := blockValues j)
  refine ⟨fun y => min B (max 0 (f y)),measurable_const.min (measurable_const.max hf),
    fun y => ⟨le_min hb (le_max_left _ _),min_le_left _ _⟩,?_⟩
  refine lt_of_eq_of_lt (integral_congr_ae (Eventually.of_forall fun x => ?_)) hj
  change |min B (max 0 ((f ∘ blockValues j) x)) - X x| = _
  rw [← hg', max_eq_right (hb' j x).1,min_eq_right (hb' j x).2]

end OracleCount.PseudoRegular
