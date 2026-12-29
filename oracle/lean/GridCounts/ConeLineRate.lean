module
public import GridCounts.ConeLine
import Mathlib.Tactic

/-! # Passing the Gaussian rate to all finite horizons at once

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The failure sets
increase with the horizon. Continuity from below holds for outer measure,
so the uncountable quantification over targets and prices causes no loss.
-/

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ → ℝ}

/-- Assume that increments to the right of each deterministic origin
are Brownian. No independence between different horizons is needed. -/
theorem gaussian_line_rate
    (h : ∀ D : ℝ, IsBrownianReal (fun (t : ℝ≥0) ω => Y ω (D+t) - Y ω D) P) :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < u₀ ∧
      ∀ a u L d : ℝ, 0 < u → u ≤ u₀ → 1 ≤ d →
      P.real {ω | ¬ lineSite (Y ω) a u L d} ≤ C * exp (-c*√d) := by
  have := ((h 0).hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C,c,u₀,hC,hc,hu₀,hr⟩ := gaussian_translated_rate (h 0)
  refine ⟨C,c,u₀,hC,hc,hu₀,?_⟩
  intro a u L d hu hf hd
  let bad := fun m : ℕ => {ω | ¬ commonSiteOn (Y ω) a u (L-m) (L+d+m) L d}
  have hmono : Monotone bad := by
    intro i j hij ω hi
    rintro ⟨t,ht,hI,hfit⟩
    apply hi
    refine ⟨t,ht,hI,?_⟩
    intro price x n hl hp hx h0 hn
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact hfit hl hp hx (by linarith) (by linarith)
  have hm (m : ℕ) : P.real (bad m) ≤ C * exp (-c*√d) := by
    refine hr (h (L-m)) Y (fun ω => Y ω (L-m)) a u (L-m) (L+d+m) L d ?_
      hu hf (by simp) (by simp) hd
    intro ω z hz
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hz), add_sub_cancel]
  have hsub : {ω | ¬ lineSite (Y ω) a u L d} ⊆ ⋃ m, bad m := by
    intro ω hw
    by_contra hn
    exact hw (lineSite_of_horizons hu fun m => by_contra fun hh => hn (mem_iUnion.mpr ⟨m,hh⟩))
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) hmono)
  exact (measureReal_mono hsub).trans (le_of_tendsto hlim (Eventually.of_forall hm))

end OracleCount.GridCone
