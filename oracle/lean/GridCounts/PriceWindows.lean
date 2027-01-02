module
public import GridCounts.PriceAccurate
public import GridCounts.PriceWeightedLimit
import Mathlib.Tactic

/-! # A price bracket for every sample window fit

For oracle/notes/ratio-one-general.md §5, conclusions of Theorems 2
and 3. Use the same window experiment for the oracle and the reflected
pilot. The outer probability bound on the original sample requires
no choice of a measurable minimizer.
-/

open Real Set MeasureTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {R δ ζ₀ h ε η : ℝ}

private theorem CountExperiment.price_accurate {n : ℕ} {G C A D H ω : ℝ}
    {ι : Type} [Fintype ι] {w : ι → CountWindow (cubeTime n) (G/cubeTime n) R}
    (a : CountExperiment f n C A w) {g : (Fin n → ℝ) → ℝ → ℝ} {S : ι → (Fin n → ℝ) → ℝ}
    {E : ι → Set ((Fin n → ℝ) × (∀ i, (w i).Path))}
    {bad : Set ((Fin n → ℝ) × (∀ i, (w i).Path))} {U : Set (Fin n → ℝ)}
    (hf : H1Density f) (hΛ : 1 ≤ G/cubeTime n) (hH : 0 ≤ H) (hh : 0 < h) (hε : 0 < ε)
    (hc : Fintype.card ι ≤ cubeTime n) (hl : ∀ i, (w i).l ∈ latticeSites 0 (1/G))
    (hb : a.law.real bad ≤ η/2) (hu : MeasurableSet U)
    (hp : (iidLaw (densLaw f) n).real U ≤ η/2)
    (hgood : ∀ z ∉ bad, a.PriceGood D H ω h (h*(ε/4)/2) (ε/4) E g S z)
    (hm : ∀ X ∉ U, ∀ i, WindowMeans f (cubeTime n) (G/cubeTime n) (w i).x R (S i X) (2*h) (ε/4)) :
    (iidLaw (densLaw f) n).real {X | ¬ PriceAccurate f G w (g X) h ε X} ≤ η := by
  have hU : a.law.real (Prod.fst ⁻¹' U) ≤ η/2 := by
    rw [← map_measureReal_apply measurable_fst hu,a.sample.map_eq]
    exact hp
  rw [ratio_outer (iidLaw (densLaw f) n)
    (jointStepKernel (l := fun i => (w i).l) (r := fun i => (w i).r) n a.J)]
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add hb hU).trans_eq (add_halves η)))
  refine ENNReal.toReal_mono (measure_ne_top a.law _) (measure_mono_ae ?_)
  filter_upwards [a.sample.quasiMeasurePreserving.ae (step_budget_ae f n 0 G)] with z he
  intro hn
  by_contra hw
  have h₁ : z ∉ bad := fun hz => hw (.inl hz)
  have h₂ : z.1 ∉ U := fun hz => hw (.inr hz)
  apply hn
  simpa only [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using
    a.price_accurate_of_bounds hf hΛ hH hh (by positivity : 0 < ε/4) hc hl z he
      (hm _ h₂) (hgood z h₁)

theorem price_windows {b : ℕ → ℝ} {a : ℝ} {L : ℝ≥0} {G : ℕ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : SampleRegime cubeTime G) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a)
    (hR : 0 < R) (hδ : 0 < δ) (hz : 0 < ζ₀) (hh : 0 < h) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {ι : Type} [Fintype ι]
      (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R),
      (Fintype.card ι : ℝ) ≤ cubeTime n →
      (∀ i j, i ≠ j → 1/cubeTime n ≤ |(w i).x-(w j).x|) →
      (∀ i, (w i).x ∈ Icc ζ₀ (1-ζ₀)) →
      (∀ i, ζ₀ ≤ (w i).l ∧ (w i).r ≤ 1-ζ₀) →
      (∀ i, δ ≤ |deriv f (w i).x|) →
      (∀ i, (w i).l ∈ latticeSites 0 (1/G n)) →
      (iidLaw (densLaw f) n).real {X | ¬ PriceAccurate f (G n) w f h ε X} ≤ η ∧
      (iidLaw (densLaw f) n).real
        {X | ¬ PriceAccurate f (G n) w (kernelPilot (b n) X) h ε X} ≤ η := by
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  have hg' : LLNGrid G := by
    refine ⟨hg.fine,?_⟩
    have hg₀ := (hg.size.and hG).mono fun _ hn => And.intro hn.1.le hn.2
    simpa only [cubeTime,mul_div_assoc] using
      (osc_grid_scale hg₀ (by norm_num : (0:ℝ) < 11/10) (by linarith) (by linarith)).2.1
  have he : 0 < ε/4 := by positivity
  have hβ : 0 ≤ 2*h := by positivity
  obtain ⟨ζ,hζ,C,_,A,_,hprice⟩ := price_weighted_good hf hp hl hb hg' hR hh
    (by positivity : 0 < h*(ε/4)/2) he (half_pos hη) hz
  obtain ⟨ρ,hρ,hmo⟩ := uniform_window_means hf hp hl hg ha hG hR.le hδ hβ he
  have hmp := reflected_means hf hp hl hg ha hG hb hζ.1 hR.le hδ hβ _ he
  have h8 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 8
  filter_upwards [hprice,hmo,hmp,hg.fine.eventually_ge_atTop 1,h8.eventually_le_const (half_pos hη)]
    with n hprice' hmo' hmp' hΛ h8'
  intro ι _ w hc hsep hx hw hδ' hleft
  have hx' (i) : (w i).x ∈ Icc ζ (1-ζ) :=
    ⟨hζ.2.trans (hx i).1,(hx i).2.trans (sub_le_sub_left hζ.2 _)⟩
  have hinterior (i) : (w i).x ∈ Ioo (0:ℝ) 1 :=
    ⟨hz.trans_le (hx i).1,(hx i).2.trans_lt (sub_lt_self _ hz)⟩
  have hw' (i) := And.intro (hζ.2.trans (hw i).1) ((hw i).2.trans (sub_le_sub_left hζ.2 _))
  obtain ⟨⟨e⟩,hrisk⟩ := hprice' w hc hsep hx' hw'
  choose χ hχ _ using fun i => smooth_local_cutoff hζ.1 (w i).x
  obtain ⟨E,D,_,H,hH,ω,_,bad,hbad,hgood⟩ := hrisk e χ hχ
  obtain ⟨U,hu,hU,hmean⟩ := hmp'
  constructor
  · refine e.price_accurate hf' hΛ hH.le hh hε hc hleft hbad hu (hU.trans h8')
      (fun z hz' => (hgood z hz').1) ?_
    exact fun _ _ i => hmo' (hinterior i) (hδ' i) (by simpa using hρ.le)
  · refine e.price_accurate hf' hΛ hH.le hh hε hc hleft hbad hu (hU.trans h8')
      (fun z hz' => (hgood z hz').2) ?_
    exact fun X hX i => hmean X hX (hx' i) (hχ i) (hδ' i)

end OracleCount.GridCone
