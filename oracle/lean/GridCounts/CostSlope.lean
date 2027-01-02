module
public import GridCounts.CostSlopeBase
public import GridCounts.LocalReflected
public import KernelSlope.OscFifth
public import KernelSlope.Uniform
import Mathlib.Tactic

/-! # The reflected pilot and its linear approximation in each window

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1). Combine
the uniform slope and oscillation events from §1 with the cutoff
estimate in §4. One event works for all interior windows and cutoffs.
-/

open MeasureTheory Set Filter Real
open scoped NNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {L : ℝ≥0} {b : ℕ → ℝ} {ζ R : ℝ}

/-- Discard samples outside the unit interval at zero cost in probability. -/
theorem step_support (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ) :
    ∃ Z : Set (Fin n → ℝ), MeasurableSet Z ∧ (iidLaw (densLaw f) n).real Z = 0 ∧
      ∀ X ∉ Z, ∀ i, X i ∈ Icc (0:ℝ) 1 := by
  have hs : ∀ᵐ t ∂densLaw f, t ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have h : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ∈ Icc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae
        (hs.mono fun _ ht => Ioc_subset_Icc_self ht)
  obtain ⟨Z,hZ,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨Z,hm,by simp [measureReal_def,h0],fun _ hx => by_contra fun hu => hx (hZ hu)⟩

theorem step_pilot_slopes (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hz : 0 < ζ) (hR : 0 < R) :
    ∃ D ≥ (0:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ n in atTop, stepOmega A n ≤ 1 ∧
      ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ 8/(n:ℝ) ∧
        ∀ X ∉ bad, ∀ {x l r : ℝ} {χ : ℝ → ℝ},
          x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ → ζ ≤ l → l ≤ r → r ≤ 1-ζ →
          x-R/cubeTime n ≤ l → r ≤ x+R/cubeTime n →
          let g := kernelPilot (b n) X
          let q := stepLine f x (cutSlope χ (b n) x X)
          BoundedSlope l r D g ∧ BoundedSlope l r D q ∧ BoundedSlope l r (stepOmega A n) (g-q) := by
  obtain ⟨M,hM,hg⟩ := kernel_uniform_slope hf hp hb.bandwidth.1 hb.bandwidth.2
  obtain ⟨A,hA,ho⟩ := hb.oscillation hf hp hl hz hR
  refine ⟨M+1,by positivity,A,hA,?_⟩
  filter_upwards [hg hz zero_lt_one,ho,
    reflected_cutoff_error hz hb.bandwidth.1 hb.log_small hb.bandwidth.2,
    hb.bandwidth.1.eventually self_mem_nhdsWithin,eventually_gt_atTop 0,
    (stepOmega_tendsto A).eventually (gt_mem_nhds zero_lt_one)]
    with n hg' ho' hcut hpos hn hsmall
  have ht : 0 < cubeTime n := by unfold cubeTime; positivity
  obtain ⟨U,hu,hpu,hu'⟩ := hg'
  obtain ⟨V,hv,hpv,hv'⟩ := ho'
  obtain ⟨Z,hmZ,hz0,hZ⟩ := step_support f n
  refine ⟨hsmall.le,U ∪ V ∪ Z,(hu.union hv).union hmZ,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hz0,add_zero]
    exact (measureReal_union_le _ _).trans ((add_le_add hpu hpv).trans_eq (by ring))
  intro X hX x l r χ hx hc hl' _ hr' hw₁ hw₂
  have htr := hcut hx hc X (hZ X (fun h => hX (.inr h)))
  have hbound := (hu' X (fun h => hX (.inl (.inl h)))).1
  have hstrip : Icc ζ (1-ζ) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hz.le (sub_le_self _ hz.le)
  have hw : Ioo l r ⊆ Icc ζ (1-ζ) := Ioo_subset_Icc_self.trans (Icc_subset_Icc hl' hr')
  have hd := kernelPilot_contDiff (show 0 < b n from hpos) X
  have hg'' : BoundedSlope l r (M+1) (kernelPilot (b n) X) :=
    ⟨by positivity,hd.continuous.continuousOn,(hd.differentiable one_ne_zero).differentiableOn,
      fun t htt => (hbound t (hstrip (hw htt))).trans (le_add_of_nonneg_right zero_le_one)⟩
  refine ⟨hg'',step_line_slopes f hg'' ?_ (stepOmega_nonneg hA n) ?_⟩
  · have hle : 1/(n:ℝ)^10 ≤ 1 :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ A*√(log (n:ℝ))/cubeTime n)).trans hsmall.le
    rw [abs_sub_comm] at htr
    linarith only [htr,hle,hbound x (hstrip hx),
      abs_sub_abs_le_abs_sub (cutSlope χ (b n) x X) (deriv (kernelPilot (b n) X) x)]
  · intro t htt
    have ht' : |t-x| ≤ R/cubeTime n := abs_le.mpr ⟨by linarith [htt.1],by linarith [htt.2]⟩
    have hdist : cubeTime n*|t-x| ≤ 2*R :=
      ((le_div_iff₀' ht).mp ht').trans (by linarith)
    have hosc := hv' X (fun h => hX (.inl (.inr h))) ht t (hw htt) x hx hdist
    exact (abs_sub_le _ _ _).trans (add_le_add hosc htr)

end OracleCount.GridCone
