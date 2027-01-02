module
public import GridCounts.RatioAccurate
public import GridCounts.RatioWeighted
public import GridCounts.TieOracle
import Mathlib.Tactic

/-! # Simultaneous reference estimates for both targets

For oracle/notes/ratio-one-general.md §5, Theorem 1. The same
couplings, windows and reference means serve the two fits. Only
the reflected fit uses a cutoff, chosen after the window radius
and interior strip are fixed.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}
  {a : ℝ} {L : ℝ≥0} {G : ℕ → ℝ} {R δ ζ₀ ε η : ℝ}

theorem ratio_windows (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : SampleRegime cubeTime G) (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hR : 0 < R) (hδ : 0 < δ) (hz : 0 < ζ₀) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {ι : Type} [Fintype ι]
      (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R),
      (Fintype.card ι : ℝ) ≤ cubeTime n →
      (∀ i j, i ≠ j → 1/cubeTime n ≤ |(w i).x-(w j).x|) →
      (∀ i, (w i).x ∈ Icc ζ₀ (1-ζ₀)) →
      (∀ i, ζ₀ ≤ (w i).l ∧ (w i).r ≤ 1-ζ₀) →
      (∀ i, δ ≤ |deriv f (w i).x|) →
      (∀ i, (w i).l ∈ latticeSites 0 (1/G n)) →
      (iidLaw (densLaw f) n).real {X | ¬ WindowAccurate f (G n) w f (3*ε) X} ≤ 3*η ∧
      (iidLaw (densLaw f) n).real
        {X | ¬ WindowAccurate f (G n) w (kernelPilot (b n) X) (3*ε) X} ≤ 3*η := by
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  obtain ⟨D,hD⟩ := visit_density_slope hf
  have hu := (tie_fifth_rates hf (fun _ h => (hp _ h).le) hl hb hg ha hG hz hR).1
  obtain ⟨ζ,hζ,C,hC,A,hA,hlln⟩ := ratio_weighted_lln hf hp (lln_grid_of_tie hg.fine hu)
    hb.bandwidth.1 hb.log_small hb.bandwidth.2 hR hD.nonneg hε hη hz
  have ho := (oracle_gap hf hp hl hg.fine hu hζ.1 hR).2 C hC A hA _ (mul_pos hε hη)
  have hp' := (fifth_gap hf hp hl hb hg ha hG hζ.1 hR).2 C hC A hA _ (mul_pos hε hη)
  have ha' : a < 7/11 := by linarith
  obtain ⟨ρ,hρ,hmo⟩ := uniform_window_means hf hp hl hg ha' hG hR.le hδ (le_refl 0) hε
  have hmp := reflected_means hf hp hl hg ha' hG hb hζ.1 hR.le hδ (le_refl 0) ε hε
  have h8 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 8
  filter_upwards [ho,hp',hmo,hmp,hlln,hg.root,h8.eventually (gt_mem_nhds hη)]
    with n ho' hp'' hmo' hmp' hlln' ht h8'
  intro ι _ w hc hsep hx hw hδ' hleft
  have hx' (i) : (w i).x ∈ Icc ζ (1-ζ) :=
    ⟨hζ.2.trans (hx i).1,(hx i).2.trans (sub_le_sub_left hζ.2 _)⟩
  have hinterior (i) : (w i).x ∈ Ioo (0:ℝ) 1 :=
    ⟨hz.trans_le (hx i).1,(hx i).2.trans_lt (sub_lt_self _ hz)⟩
  have hlow (i) := hζ.2.trans (hw i).1
  have hupp (i) := (hw i).2.trans (sub_le_sub_left hζ.2 _)
  obtain ⟨⟨e⟩,hrisk⟩ := hlln' w hc hsep hx'
  obtain ⟨hfixed,hcut⟩ := hrisk e
  constructor
  · have hfl := hfixed (fun i => deriv f (w i).x) (fun i => hD.bound _ (hinterior i))
    refine e.accurate (g := fun _ => f) hf' ht hε hη hc hleft ?_ hfl ?_
    · exact fun i => ho' (hx' i) (hlow i) (hupp i) (w i).grid (w i).pos (e.strong i) rfl
    · refine ⟨∅,MeasurableSet.empty,by simpa using hη.le,fun _ _ i => ?_⟩
      exact hmo' (hinterior i) (hδ' i) (by simpa using hρ.le)
  · choose χ hχ _ using fun i => smooth_local_cutoff hζ.1 (w i).x
    refine e.accurate (g := kernelPilot (b n)) hf' ht hε hη hc hleft ?_ (hcut χ hχ) ?_
    · exact fun i => hp'' (hx' i) (hlow i) (hupp i) (w i).grid (w i).pos (e.strong i)
        ⟨χ i,hχ i,rfl⟩
    · obtain ⟨bad,hm,hpbad,hmn⟩ := hmp'
      exact ⟨bad,hm,hpbad.trans (le_of_lt h8'),fun X hX i => hmn X hX (hx' i) (hχ i) (hδ' i)⟩

end OracleCount.GridCone
