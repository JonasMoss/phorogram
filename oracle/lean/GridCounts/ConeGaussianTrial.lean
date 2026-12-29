module
public import GridCounts.ConeHits
public import GridCounts.ConeSites
public import GridCounts.ConeBrownianTrial
import Mathlib.Tactic

/-! # One finite Gaussian lattice trial

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Move the window to time
zero by stationarity, then use the uniform sampled trial and the central
mesh covering. The two extra guard anchors lie outside the spike.
-/

open Set MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- One success probability and one mesh threshold work for every offset,
starting time and positive guard length. -/
theorem gaussian_block_failure (h : IsBrownianReal W P) :
    ∃ p u₀ : ℝ, 0 < p ∧ 0 < u₀ ∧ u₀ ≤ 1/10^11 ∧
      ∀ a u b R : ℝ, 0 < u → u ≤ u₀ → 0 < R → 256+R ≤ b →
      P.real (windowMk h (b+(-256-R)) ((257+R)-(-256-R)) ⁻¹'
        blockHit (localSites a u b R) (-256-R) (257+R))ᶜ ≤ 1-p := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,u₀,κ,hp,hu₀,_,ht⟩ := brownian_trial h
  refine ⟨p,min u₀ (1/10^11),hp,lt_min hu₀ (by norm_num),min_le_right _ _,?_⟩
  intro a u b R hu hf hR hb
  let A := -256-R
  let B := 257+R
  let S := localSites a u b R
  have ha : A < -256 := by unfold A; linarith
  have hr : 257 < B := by unfold B; linarith
  have hd : 0 < B-A := by linarith
  have hs : S ⊆ Icc A B := inter_subset_right
  have hm := (blockHit_meas (localSites_countable a u b R) A B).compl
  have he : P.map (windowMk h (b+A) (B-A)) = P.map (windowMk h (-A+A) (B-A)) := by
    rw [windowMk_law h (show 0 ≤ b+A by unfold A; linarith) hd,
        windowMk_law h (show 0 ≤ -A+A by linarith) hd]
  change P.real (windowMk h (b+A) (B-A) ⁻¹' (blockHit S A B)ᶜ) ≤ _
  rw [measureReal_def, ← Measure.map_apply (windowMk_meas _ _ _) hm, he,
    Measure.map_apply (windowMk_meas _ _ _) hm]
  have d := local_spikeGrid a b hR hu (le_min_iff.mp hf).2
  refine le_trans ?_ (ht ha hr (le_min_iff.mp hf).1 d)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [blockHit_ae h (b := -A) (by linarith : A < 0) (by linarith : 0 < B) hs]
    with ω hw
  have hadd (z : ℝ) : -A+z = z-A := by ring
  simp only [hadd] at hw ⊢
  intro hfail
  by_contra hno
  obtain ⟨hc,hn⟩ := not_or.mp hno
  apply hfail
  apply hw.mpr
  exact (trialWalk_central W A d (local_cover a b hu)).finish (not_not.mp hc) hn
    (fun _ _ _ _ hz hout => False.elim (hout (hs hz)))

/-- Moving the left endpoint on a two-sided path may change the process
used to sample a window. Its block probabilities are unchanged. -/
theorem block_law_eq {V : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P)
    (hv : IsBrownianReal V P) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    {E : Set C(unitInterval, ℝ)} (he : MeasurableSet E) :
    P.real (windowMk h a d ⁻¹' E) = P.real (windowMk hv a d ⁻¹' E) := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (windowMk_meas _ _ _) he,
    ← Measure.map_apply (windowMk_meas _ _ _) he, windowMk_law hv ha hd]
  exact congrArg ENNReal.toReal (congrArg (fun μ : Measure C(unitInterval,ℝ) => μ E)
    (segment_law h.toIsPreBrownianReal hv.toIsPreBrownianReal ha hd
      (windowMk_meas h a d).aemeasurable (brownianWindow_meas hv 0 1)
      (windowMk_ae h a d) (brownianWindow_unit hv)))

end OracleCount.GridCone
