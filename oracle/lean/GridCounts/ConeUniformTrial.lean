module
public import GridCounts.ConeDensityTrial
import Mathlib.Tactic

/-! # A common cutoff for all sampled windows

For oracle/notes/ratio-one-general.md, §3, Lemma 1. A violating choice
at each proposed cutoff would be a sequence of shrinking windows.
The cutoff applies to any number of trials at a given sample size.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Fix the normalized window and density, then the omitted radius.
For all sufficiently small widths and meshes with enough expected counts,
the same coarse bound holds at every allowed location and grid offset. -/
theorem uniform_density_coarse :
    ∃ p : ℝ, 0 < p ∧ ∀ {A B : ℝ}, A < -256 → 257 < B →
      ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {m : ℝ},
      ContinuousOn f (Icc 0 1) → 0 < m → (∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1/10^13 → ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ} {a w r : ℝ} {S : Set ℝ} {g : ℕ → ℝ} {L : ℕ} {u : ℝ},
      0 ≤ a → 0 < w → a+2*w ≤ 1 → r ∈ Icc a (a+w) →
      w ≤ 1/K → K ≤ (N:ℝ)*w → u ≤ 1/K → S.Finite → SpikeGrid S g L u →
      0 < ⌊κ/u⌋₊ ∧ 128*⌊κ/u⌋₊ ≤ L ∧
      (poissonSample (densLaw f) N).real
        {b | ¬ coarseTrial S (Icc A B) g L ⌊κ/u⌋₊
          (relativeCounts (densLaw f) N (√((B-A)/((N:ℝ)*w*f r))) (affineSite A B a w) b)}
        ≤ 1-p := by
  obtain ⟨p,hp,hs⟩ := density_coarse_probability
  refine ⟨p,hp,?_⟩
  intro A B ha hb f _ m hf hm hl κ hk hk'
  by_contra! h
  choose N a w r S g L u ha' hw hb' hr hsmall hmany hmesh hfin hg hbad using
    fun n : ℕ => h ((n:ℝ)+1) (by positivity)
  have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hwin : ShrinkingWindow N a w r := by
    refine ⟨squeeze_zero (fun n => (hw n).le) hsmall hlim,?_,
      Eventually.of_forall (fun n => ⟨ha' n,hw n,hb' n⟩),Eventually.of_forall hr⟩
    exact tendsto_atTop_mono (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (hmany n))
      tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝 0) := squeeze_zero (fun n => (hg n).mesh.le) hmesh hlim
  obtain ⟨n,hn⟩ := (hs ha hb hf hm hl hwin hfin (Eventually.of_forall hg) hu κ hk hk').exists
  exact (hbad n hn.1 hn.2.1).not_ge hn.2.2

end OracleCount.GridCone
