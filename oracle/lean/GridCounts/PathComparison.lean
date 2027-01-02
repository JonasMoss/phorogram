module
public import GridCounts.PathJoint
public import GridCounts.PathPoisson
public import GridCounts.PathCompletion
public import GridCounts.PathBridge
public import GridCounts.PathGaussian
import Mathlib.Tactic

/-! # From an empirical bridge to Poisson counts and Gaussian increments

For oracle/notes/ratio-one-general.md, §4. Each desired marginal dominates
the corresponding empirical marginal multiplied by one minus the window
mass. Complete the two marginals together, paying this mass only once.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} {X : Ω → Fin n → ℝ}
  {l r T d e : ℝ}

theorem path_clock_zero (hf : H1Density f) (hl : 0 ≤ l) : 0 ≤ probClock f l :=
  prim_zero.symm.trans_le (hf.dens.mono hl)

omit [IsProbabilityMeasure μ] in
theorem path_bridge_scaled (hf : H1Density f) (hw : IsBrownianReal W μ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hp : (densLaw f).real (Ico l r) < 1)
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc l r) (T : ℝ) :
    ENNReal.ofReal (1-(densLaw f).real (Ico l r)) •
      μ.map (fun ω => pathScale T (bridgeVector W (probClock f l) (probClock f ∘ u) ω)) ≤
      μ.map (fun ω i => √T *
        (W (probClock f (u i)).toNNReal ω - W (probClock f l).toNNReal ω)) := by
  rw [path_mass hf hl hlr hr] at hp ⊢
  let a := probClock f l
  let v := probClock f ∘ u
  have hb : probClock f r ≤ 1 := (hf.dens.mono hr).trans_eq hf.dens.prim_one
  have h := path_bridge_domination hw (path_clock_zero hf hl) (hf.dens.mono hlr) hb hp v
    (fun i => ⟨hf.dens.mono (hu i).1,hf.dens.mono (hu i).2⟩)
  have hM : AEMeasurable (fun ω i => W (v i).toNNReal ω - W a.toNNReal ω) μ :=
    .of_eval fun _ => (hw.toIsPreBrownianReal.aemeasurable _).sub
      (hw.toIsPreBrownianReal.aemeasurable _)
  have hs := measurable_pathScale (ι := ι) T
  change ENNReal.ofReal (1-(probClock f r-a)) • μ.map (bridgeVector W a v) ≤
    μ.map (fun ω i => W (v i).toNNReal ω - W a.toNNReal ω) at h
  have h' := Measure.map_mono h hs
  rw [Measure.map_smul _ hs.aemeasurable,
    hs.aemeasurable.map_map_of_aemeasurable (bridgeVector_ae hw a v),
    hs.aemeasurable.map_map_of_aemeasurable hM] at h'
  exact h'

theorem path_comparison (hf : H1Density f) (hn : 0 < n) (ht : 0 < T)
    (hc : T^3 = (n:ℝ)) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hp : (densLaw f).real (Ico l r) < 1) (u : ι → ℝ) (hu : ∀ i, u i ∈ Icc l r)
    (hX : MeasurePreserving X μ (iidLaw (densLaw f) n)) (hw : IsBrownianReal W μ)
    (hk : μ.real {ω | ∃ t ∈ Icc (0:ℝ) 1, d < |bridgeError f (X ω) (fun s => W s ω) t|} ≤ e) :
    ∃ J : Measure (LocalPoints × (ι → ℝ)), IsProbabilityMeasure J ∧
      J.fst = (poissonSample (densLaw f) n).map (localRecord (Ico l r)) ∧
      J.snd = μ.map (fun ω i => √T *
        (W (probClock f (u i)).toNNReal ω - W (probClock f l).toNNReal ω)) ∧
      J.real (pathMiss (densLaw f) n T l u (2*d/T)) ≤ e + (densLaw f).real (Ico l r) := by
  have := hf.prob
  obtain ⟨M,hM,hm1,hm2,hmiss⟩ := path_empirical_joint hf hn ht hc hl hr u hu hX hw hk
  have hP : IsProbabilityMeasure ((poissonSample (densLaw f) n).map (localRecord (Ico l r))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_localRecord measurableSet_Ico).aemeasurable).mpr
      inferInstance
  have hQ : IsProbabilityMeasure (μ.map (fun ω i => √T *
        (W (probClock f (u i)).toNNReal ω - W (probClock f l).toNNReal ω))) :=
    (Measure.isProbabilityMeasure_map_iff
      (path_gaussian_meas hw (probClock f ∘ u) (probClock f l) T)).mpr inferInstance
  have h1 := path_poisson_dom (P := densLaw f) hn (measurableSet_Ico (a := l) (b := r))
  have h2 := path_bridge_scaled hf hw hl hlr hr hp u hu T
  rw [← hm1] at h1
  rw [← hm2] at h2
  obtain ⟨J,hJ,hj1,hj2,hje⟩ := path_completion measureReal_nonneg hp.le h1 h2
  exact ⟨J,hJ,hj1,hj2,(hje _ (measurableSet_pathMiss ..)).trans (add_le_add_left hmiss _)⟩

end OracleCount.GridCone
