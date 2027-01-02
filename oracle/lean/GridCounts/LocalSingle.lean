module
public import GridCounts.LocalLimit
import Mathlib.Tactic

/-! # One window and its own pilot slope

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Project the
two-window comparison to its first record and first score. For a
single Gaussian slope take an empty second window with a center
at the farther end of the allowed interval.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def singleGap (P : Measure ℝ) (n : ℕ) (A : Set ℝ) (S : (Fin n → ℝ) → ℝ) (e : ℝ) : Prop :=
  ∀ E : Set (LocalPoints × ℝ), MeasurableSet E →
    |(iidLaw P n).real {X | (localRecord A (draw n X),S X) ∈ E} -
      (((poissonSample P n).map (localRecord A)).prod ((iidLaw P n).map S)).real E| ≤ e

theorem idealGap.single {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ}
    {A B : Set ℝ} {S : (Fin n → ℝ) → ScorePair} {e : ℝ}
    (h : idealGap P n A B S e) (hb : MeasurableSet B) (hs : Measurable S) :
    singleGap P n A (Prod.fst ∘ S) e := by
  intro E he
  have := (Measure.isProbabilityMeasure_map_iff (μ := iidLaw P n) hs.aemeasurable).mpr
    inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := poissonSample P n)
    (measurable_localRecord hb).aemeasurable).mpr inferInstance
  have hπ : (poissonPair P n A B).map Prod.fst = (poissonSample P n).map (localRecord A) :=
    measurePreserving_fst.map_eq
  have hm : Measurable (Prod.map (Prod.fst : LocalPair → LocalPoints) (Prod.fst : ScorePair → ℝ)) :=
    measurable_fst.prodMap measurable_fst
  have hf := Measure.map_prod_map (poissonPair P n A B) ((iidLaw P n).map S)
    measurable_fst measurable_fst
  rw [hπ, Measure.map_map measurable_fst hs] at hf
  rw [hf,map_measureReal_apply hm he]
  exact h _ (he.preimage hm)

theorem measurable_cutSlope {χ : ℝ → ℝ} (hm : Measurable χ) (b x : ℝ) (n : ℕ) :
    Measurable (cutSlope χ b x (n := n)) := by
  have := measurable_localGaussianScore hm b x
  unfold cutSlope
  fun_prop

theorem gaussian_single_window {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {b : ℕ → ℝ} {ζ R ε : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hb : Tendsto b atTop (𝓝[>] 0)) (htb : Tendsto (fun n => cubeTime n * b n) atTop atTop)
    (hz : 0 < ζ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {x : ℝ} {A : Set ℝ} {χ : ℝ → ℝ},
      x ∈ Icc ζ (1-ζ) → MeasurableSet A → (∀ t ∈ A, |x-t| ≤ R/cubeTime n) →
      LocalCutoff ζ x χ → singleGap (densLaw f) n A (cutSlope χ (b n) x) ε := by
  filter_upwards [gaussian_local_windows hf hp hb htb hz hR he] with n hn
  intro x A χ hx ha hA hc
  have hz' : ζ ≤ 1/2 := by linarith [hx.1,hx.2]
  have hx' : x ∈ Icc (ζ/2) (1-ζ/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ Icc (ζ/2) (1-ζ/2), ζ/2 ≤ |x-y| := by
    rcases le_total (1/2 : ℝ) x with h|h
    · exact ⟨ζ/2,⟨le_rfl,by linarith⟩,(by linarith : ζ/2 ≤ x-ζ/2).trans (le_abs_self _)⟩
    · exact ⟨1-ζ/2,⟨by linarith,le_rfl⟩,(by linarith : ζ/2 ≤ -(x-(1-ζ/2))).trans (neg_le_abs _)⟩
  obtain ⟨ψ,hψ,_⟩ := smooth_local_cutoff hz y
  have w : SeparatedWindows ζ (R/cubeTime n) x y A ∅ :=
    ⟨hx',hy,hxy,ha,MeasurableSet.empty,hA,by simp⟩
  exact (hn w hc hψ).single MeasurableSet.empty
    ((measurable_cutSlope hc.meas _ _ _).prodMk (measurable_cutSlope hψ.meas _ _ _))

end OracleCount.GridCone
