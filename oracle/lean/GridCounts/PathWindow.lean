module
public import GridCounts.PathComparison
public import GridCounts.PathRecover
public import GridCounts.PathDenseBound
public import GridCounts.PathContinuous
public import GridCounts.PathGaussianIncrements
import Mathlib.Tactic

/-! # Coupling on the whole window

For oracle/notes/ratio-one-general.md, §4. A single continuous Gaussian
path works at all times. Its law is specified on every countable grid.
The measurable error event is exact for every finite point configuration.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open GeneralPilot

abbrev WindowPath (l r : ℝ) := C(↥(Icc l r),ℝ)

/-- Every countable restriction has the centred Gaussian law with clock T F. -/
def WindowGaussian (f : ℝ → ℝ) (l r T : ℝ) (G : Measure (WindowPath l r)) : Prop :=
  ∀ {ι : Type} [Countable ι] (u : ι → Icc l r),
    PathGaussian (fun i => probClock f (u i).val) (probClock f l) T
      (G.map (fun g i => g (u i)))

/-- On realizable point records this is exactly the uniform error event. -/
def WindowError (P : Measure ℝ) (n : ℕ) (l r T ρ : ℝ)
    (E : Set (LocalPoints × WindowPath l r)) : Prop :=
  MeasurableSet E ∧ ∀ (w : Batch) (g : WindowPath l r), (localRecord (Ico l r) w,g) ∈ E ↔
    ∃ x : Icc l r, ρ < |windowPath P n T l (localRecord (Ico l r) w) x.val - g x|

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} {X : Ω → Fin n → ℝ}
  {l r T d e : ℝ}

theorem path_window_comparison (hf : H1Density f) (hn : 0 < n) (ht : 0 < T)
    (hc : T^3 = (n:ℝ)) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hp : (densLaw f).real (Ico l r) < 1)
    (hX : MeasurePreserving X μ (iidLaw (densLaw f) n)) (hw : IsBrownianReal W μ)
    (hk : μ.real {ω | ∃ t ∈ Icc (0:ℝ) 1, d < |bridgeError f (X ω) (fun s => W s ω) t|} ≤ e) :
    ∃ (J : Measure (LocalPoints × WindowPath l r)) (E : Set (LocalPoints × WindowPath l r)),
      IsProbabilityMeasure J ∧ J.fst = (poissonSample (densLaw f) n).map (localRecord (Ico l r)) ∧
      WindowGaussian f l r T J.snd ∧ WindowError (densLaw f) n l r T (2*d/T) E ∧
      J.real E ≤ e + (densLaw f).real (Ico l r) := by
  obtain ⟨s,hds,h0,hs⟩ := path_dense hlr
  let u := fun i => (s i).val
  obtain ⟨M,hM,hm1,hm2,hm⟩ := path_comparison hf hn ht hc hl hlr hr hp u
    (fun i => (s i).property) hX hw hk
  obtain ⟨V,hV,hv⟩ := path_continuous (l := l) (r := r) (T := T) hf hw
  let F := fun g : WindowPath l r => fun i => g (s i)
  have hF : MeasurableEmbedding F := hs
  have hG : M.snd = (μ.map V).map F := by
    rw [hm2,Measure.map_map hF.measurable hV]
    apply Measure.map_congr
    filter_upwards [hv] with ω hω
    exact funext fun i => (hω (s i)).symm
  obtain ⟨J,hJ,hj1,hj2,hj⟩ := path_recover hF hG
  let H := Prod.map (id : LocalPoints → LocalPoints) F
  have hH : Measurable H := measurable_id.prodMap hF.measurable
  have hE := measurableSet_pathMiss (densLaw f) n T l u (2*d/T)
  refine ⟨J,H ⁻¹' pathMiss (densLaw f) n T l u (2*d/T),hJ,hj1.trans hm1,?_,
    ⟨hE.preimage hH,?_⟩,?_⟩
  · intro ι _ v
    have hmeas : Measurable (fun g : WindowPath l r => fun i => g (v i)) :=
      Continuous.measurable (by fun_prop)
    have heq : J.snd.map (fun g i => g (v i)) = μ.map (fun ω i => √T *
        (W (probClock f (v i).val).toNNReal ω - W (probClock f l).toNNReal ω)) := by
      rw [hj2,Measure.map_map hmeas hV]
      apply Measure.map_congr
      filter_upwards [hv] with ω hω
      exact funext fun i => hω (v i)
    rw [heq]
    exact path_gaussian hw (path_clock_zero hf hl) (fun i => hf.dens.mono (v i).property.1) ht
  · intro w g
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨s i,hi⟩
    · rintro ⟨x,hx⟩
      by_contra h
      exact hx.not_ge (path_dense_bound hf hl hr hds h0 w g
        (fun i => le_of_not_gt (fun hi => h ⟨i,hi⟩)) x)
  · rw [← map_measureReal_apply hH hE]
    exact hj ▸ hm

end OracleCount.GridCone
