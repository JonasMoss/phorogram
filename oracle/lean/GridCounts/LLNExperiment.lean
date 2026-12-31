module
public import GridCounts.LLNLaw
public import GridCounts.LLNSlope
public import GridCounts.LLNPair
import Mathlib.Tactic

/-! # All window counts on a common sample

For oracle/notes/ratio-one-general.md §5, Step 4. Each coupling is
chosen before the scores and prices. Conditional path draws are
independent given the records, with the original sample retained.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope
open GeneralPilot

structure CountExperiment (f : ℝ → ℝ) (n : ℕ) (C A : ℝ) {ι : Type*} {Λ R : ℝ}
    (w : ι → CountWindow (cubeTime n) Λ R) where
  J : ∀ i, Measure (LocalPoints × (w i).Path)
  prob : ∀ i, IsProbabilityMeasure (J i)
  strong : ∀ i, @StrongWindow f n (w i).l (w i).r C (A/cubeTime n) (A/cubeTime n)
    (J i) (prob i)

attribute [instance] CountExperiment.prob

theorem count_experiments {f : ℝ → ℝ} {R : ℝ} (hf : H1Density f) (hR : 0 < R) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ n in atTop, ∀ {ι : Type*} {Λ : ℝ}
      (w : ι → CountWindow (cubeTime n) Λ R), Nonempty (CountExperiment f n C A w) := by
  obtain ⟨C,hC,A,hA,h⟩ := tie_coupling hf hR
  refine ⟨C,hC,A,hA,?_⟩
  filter_upwards [h] with n hn
  intro ι Λ w
  have hex (i : ι) := hn (w i).grid.left ((w i).grid.length_bound (w i).pos).1.le
    (w i).grid.right ((w i).grid.length_bound (w i).pos).2
  choose J hp hj using hex
  exact ⟨⟨J,hp,hj⟩⟩

namespace CountExperiment

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ}
  {C A R Λ ζ D e K : ℝ} {ι : Type*} [Fintype ι]
  {w : ι → CountWindow (cubeTime n) Λ R} (a : CountExperiment f n C A w)
  {S : ι → (Fin n → ℝ) → ℝ}

abbrev law : Measure ((Fin n → ℝ) × (∀ i, (w i).Path)) :=
  jointStepData (l := fun i => (w i).l) (r := fun i => (w i).r) f n a.J

theorem sample : MeasurePreserving Prod.fst a.law (iidLaw (densLaw f) n) :=
  jointStepData_sample (l := fun i => (w i).l) (r := fun i => (w i).r) f n a.J

theorem window (i : ι) :
    MeasurePreserving (fun z => (z.1,z.2 i)) a.law (stepData f n (a.J i)) :=
  jointStepData_window (l := fun i => (w i).l) (r := fun i => (w i).r) f n a.J i

/-- The random count minus the Gaussian mean evaluated at the observed slope. -/
def fluctuation (S : ι → (Fin n → ℝ) → ℝ) (β : ι → ℝ) (i : ι)
    (z : (Fin n → ℝ) × (∀ i, (w i).Path)) : ℝ :=
  centered (a.J i).snd ((w i).count f (β i)) (z.2 i,S i z.1)

def clipped (S : ι → (Fin n → ℝ) → ℝ) (β : ι → ℝ) (K : ℝ) (i : ι)
    (z : (Fin n → ℝ) × (∀ i, (w i).Path)) : ℝ :=
  centered (a.J i).snd (fun v => min ((w i).count f (β i) v) K) (z.2 i,S i z.1)

theorem far (hf : ContinuousOn f (Icc 0 1)) (hs : LLNSlopes f n R ζ D e w S)
    (hz : 0 < ζ) (hK : 0 < K) (β : ι → ℝ) (i j : ι) (hij : ζ ≤ |(w i).x-(w j).x|) :
    |∫ z, a.clipped S β K i z * a.clipped S β K j z ∂a.law| ≤ 2*K^2*e := by
  have hne : i ≠ j := by
    rintro rfl
    simp only [sub_self,abs_zero] at hij
    exact hz.not_ge hij
  let F := fun k (v : (w k).Path × ℝ) => min ((w k).count f (β k) v) K
  have hm (k) : Measurable (F k) := ((w k).measurable_count hf _).min measurable_const
  have hn (k v) : 0 ≤ F k v := le_min ((w k).count_nonneg ..) hK.le
  have hb (k v) : F k v ≤ K := min_le_right _ _
  have hS := (hs.meas i).prodMk (hs.meas j)
  have h := (hs.pair i j hij).centered_pair hS (a.strong i) (a.strong j) hK
    (hm i) (hn i) (hb i) (hm j) (hn j) (hb j)
  have hp (k : ι) : Measurable (fun z : (Fin n → ℝ) × (∀ i, (w i).Path) =>
      (localRecord (Ico (w k).l (w k).r) (draw n z.1),z.2 k)) :=
    ((measurable_localRecord measurableSet_Ico).comp
      ((measurable_draw n).comp measurable_fst)).prodMk ((measurable_pi_apply k).comp measurable_snd)
  have ht := ((hp i).prodMk (hp j)).prodMk (hS.comp measurable_fst)
  simp only [Function.comp_apply] at ht
  rw [← jointStepData_pair (l := fun i => (w i).l) (r := fun i => (w i).r) f n a.J hne hS,
    integral_map ht.aemeasurable] at h
  · exact h
  · exact Measurable.aestronglyMeasurable
      (((measurable_centered (a.J i).snd (hm i)).comp
        (measurable_fst.fst.snd.prodMk measurable_snd.fst)).mul
       ((measurable_centered (a.J j).snd (hm j)).comp
        (measurable_fst.snd.snd.prodMk measurable_snd.snd)))

end CountExperiment
end OracleCount.GridCone
