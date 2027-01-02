module
public import Penalised.BoundaryFamily
public import H1Counts.Public
import Mathlib.Tactic

/-! Uniform absolute continuity of the derivative energy on repair windows. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

private theorem small_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ S : Set ℝ, μ.real S < d → (∫ t in S, g t ∂μ) ≤ ε := by
  have ht : Tendsto μ (comap μ.real (𝓝 0)) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_comap (f := μ.real) (x := 𝓝 0))
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_zero] using h
  have h := hg.tendsto_setIntegral_nhds_zero (s := id) ht
  obtain ⟨d,hd,hS⟩ := Metric.eventually_nhds_iff.mp
    (eventually_comap.mp (h.eventually_lt_const he))
  refine ⟨d,hd,fun S hs => (hS (y := μ.real S) ?_ S rfl).le⟩
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]

theorem boundary_small {f : ℝ → ℝ} (hf : H1Density f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : ℝ), 0 < w → ∀ Z : Finset ℝ,
    SeparatedCuts w Z → w*Z.card ≤ δ →
    (∑ z ∈ Z, ∫ t in max 0 (z-3*w)..min 1 (z+3*w), (deriv f t)^2) ≤ ε := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hi : Integrable (fun t => deriv f t ^ 2) μ := hf.sq.1
  obtain ⟨d,hd,hs⟩ := small_integral hi he
  refine ⟨d/12,by positivity,?_⟩
  intro w hw Z hz hδ
  let A := fun z => Ioc (max 0 (z-3*w)) (min 1 (z+3*w))
  have hm (z) (_ : z ∈ Z) : MeasurableSet (A z) := measurableSet_Ioc
  have hsub (z) : A z ⊆ Ioc (0:ℝ) 1 :=
    Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
  have hu : (⋃ z ∈ Z, A z) ⊆ Ioc (0:ℝ) 1 := iUnion₂_subset fun z _ => hsub z
  have hp : (↑Z : Set ℝ).PairwiseDisjoint A := by
    intro z h y h' hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h₁ := (max_lt_iff.mp hx.1).2
    have h₂ := (le_min_iff.mp hx.2).2
    have h₃ := (max_lt_iff.mp hy.1).2
    have h₄ := (le_min_iff.mp hy.2).2
    rcases le_abs.mp (hz.2 z h y h' hne) with h|h <;> linarith
  have hvol : μ.real (⋃ z ∈ Z, A z) < d := by
    unfold μ
    rw [measureReal_restrict_apply (Z.measurableSet_biUnion hm),inter_eq_left.mpr hu]
    calc
      _ ≤ ∑ z ∈ Z, volume.real (A z) := measureReal_biUnion_finset_le Z A
      _ ≤ ∑ _z ∈ Z, 6*w := by
        refine Finset.sum_le_sum fun z _ => ?_
        unfold A
        rw [Real.volume_real_Ioc]
        exact max_le (by linarith [min_le_right (1:ℝ) (z+3*w),le_max_right (0:ℝ) (z-3*w)])
          (by positivity)
      _ < d := by rw [Finset.sum_const,nsmul_eq_mul]; linarith
  have h := hs _ hvol
  unfold μ at h
  rw [Measure.restrict_restrict_of_subset hu,
    integral_biUnion_finset Z hm hp (fun z _ => hf.sq.1.mono_set (hsub z))] at h
  apply le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun z hZ => intervalIntegral.integral_of_le ?_
  obtain ⟨hl,hr⟩ := hz.1 z hZ
  exact max_le (le_min (by norm_num) (by linarith)) (le_min (by linarith) (by linarith))

end OracleCount.Penalised
