module
public import HaarRisk.EmpiricalLimit
public import HaarRisk.Dictionary
import Information.Positive
import H1Counts.Public
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

variable {f P : ℝ → ℝ} {S : Finset ℝ} {hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1}

open Information SharpRisk

/-- Both experiments have the same leading constant. Its separation from the
free oracle is uniform in the split locations at each fixed dictionary size. -/
theorem UniformKMT.shared_gap {C c : ℝ} (h : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ S : Finset ℝ, S.Nonempty → (∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) →
      Dense (AddSubgroup.closure (logSteps S) : Set ℝ) →
      ∃ L : ℝ, sharpC + κ/((S.card:ℝ)+1)^10 ≤ L ∧ ∀ f, H1Density f →
        Tendsto (gaussianRisk S f) atTop (𝓝 (L * J f)) ∧
        Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
  have hn : ∃ x ∈ Icc (0:ℝ) 1, density x ≠ 1 := ⟨0,⟨le_rfl,zero_le_one⟩,by norm_num [density]⟩
  have hj : 0 < J density := J_pos density_h1 hn
  obtain ⟨d,hd,hgap⟩ := finite_dictionary_gap density_h1 hn
  refine ⟨d/2/J density,by positivity,?_⟩
  intro S hne hs hS
  obtain ⟨L,_,hl⟩ := gaussian_dense_limit hne hs hS
  have he (f : ℝ → ℝ) (hf : H1Density f) :
      Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      (empirical_transfer hf (h.approximation hC hc hf) hne hs).add ((hl f hf).comp scale_top)
  refine ⟨L,?_,fun f hf => ⟨hl f hf,he f hf⟩⟩
  have hb := ge_of_tendsto (he density density_h1) (hgap S hs).2
  apply (mul_le_mul_iff_left₀ hj).mp
  convert hb using 1
  field_simp

end OracleCount.HaarRisk
