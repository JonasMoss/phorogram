module
public import GridCounts.LLNFinite
public import GridCounts.LLNParameters
import Mathlib.Tactic

/-! # The window law of large numbers

For oracle/notes/ratio-one-general.md §5, Step 4. Fix the spatial cutoff
before taking the sample limit. The constant in the deviation bound is
independent of the cutoff. A subsequent limit can remove the cutoff in
comparisons of statistics that do not depend on it.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G b : ℕ → ℝ}
  {R c D β₀ C A : ℝ}

/-- The tolerance in the pair comparison may be chosen after the
probability tolerance, uniformly over finite families, prices and scores. -/
theorem lln_limit (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hR : 0 < R) (hc : 0 < c) (hD : 0 ≤ D) (hb : 0 ≤ β₀) (hC : 0 < C) (hA : 0 < A) :
    ∃ L > (0:ℝ), ∀ ζ η ε : ℝ, 0 < ζ → 0 < η → 0 < ε → ∃ e > (0:ℝ),
      ∀ᶠ n in atTop, ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
        (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R) {d : ℝ},
        0 < d → d ≤ ζ → c ≤ Fintype.card ι * d →
        (∀ i j, i ≠ j → d ≤ |(w i).x-(w j).x|) →
        ∀ (a : CountExperiment f n C A w) {S : ι → (Fin n → ℝ) → ℝ} {β : ι → ℝ},
          LLNSlopes f n R ζ D e w S → (∀ i, |β i| ≤ β₀) → a.risk S β η ≤ L*ζ/η^2+ε := by
  obtain ⟨B,hB,hm⟩ := lln_moment hf hp hg hR hC A hD hb
  obtain ⟨L,hL,h⟩ := lln_parameters hB hc hA hR
    (log_grid_limit (by norm_num : (1:ℝ) ≤ 11/10) hg.fine hg.rate)
  refine ⟨L,hL,?_⟩
  intro ζ η ε hz hη hε
  obtain ⟨K,hK,e,he,ht⟩ := h ζ η ε hz hη hε
  refine ⟨e,he,?_⟩
  filter_upwards [ht,hm,hg.fine.eventually_ge_atTop 1] with n ht' hm' hΛ
  intro ι _ _ w d hd hd' hlen hsep a S β hs hβ
  exact (a.finite_bound hf.continuousOn hΛ hs hβ hB hm' hK he hη hz hd hc hlen hsep).trans
    (ht' d hd hd')

/-- Step 4 on the common law of all the paths. The two estimates
allow the same couplings and any deterministic vector of signed prices. -/
def WindowLLN (f : ℝ → ℝ) (b G : ℕ → ℝ) (R c D β₀ : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ L > (0:ℝ), ∀ ζ η ε : ℝ, 0 < ζ → 0 < η → 0 < ε →
    ∀ᶠ n in atTop, ∀ {ι : Type} [Fintype ι] [Nonempty ι]
      (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R) {d : ℝ},
      0 < d → d ≤ ζ → c ≤ Fintype.card ι * d →
      (∀ i j, i ≠ j → d ≤ |(w i).x-(w j).x|) → (∀ i, (w i).x ∈ Icc ζ (1-ζ)) →
      Nonempty (CountExperiment f n C A w) ∧
      ∀ (a : CountExperiment f n C A w) (β : ι → ℝ), (∀ i, |β i| ≤ β₀) →
        (∀ s : ι → ℝ, (∀ i, |s i| ≤ D) → a.risk (fun i _ => s i) β η ≤ L*ζ/η^2+ε) ∧
        (∀ χ : ι → ℝ → ℝ, (∀ i, LocalCutoff ζ (w i).x (χ i)) →
          a.risk (fun i => cutSlope (χ i) (b n) (w i).x) β η ≤ L*ζ/η^2+ε)

theorem window_lln (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hb : Tendsto b atTop (𝓝[>] 0))
    (hlog : Tendsto (fun n => b n * log (n:ℝ)) atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => (n:ℝ)*b n^3/log (n:ℝ)) atTop atTop)
    (hR : 0 < R) (hc : 0 < c) (hD : 0 ≤ D) (hβ : 0 ≤ β₀) :
    WindowLLN f b G R c D β₀ := by
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  obtain ⟨C,hC,A,hA,ha⟩ := count_experiments hf' hR
  obtain ⟨M,hM,hr⟩ := lln_reflected_slopes hf hp hb hlog hnb hR
  obtain ⟨L,hL,h⟩ := lln_limit hf hp hg hR hc (add_nonneg hD hM) hβ hC hA
  refine ⟨C,hC,A,hA,L,hL,?_⟩
  intro ζ η ε hz hη hε
  obtain ⟨e,he,ht⟩ := h ζ η ε hz hη hε
  filter_upwards [ha,ht,hr ζ e hz he,
    lln_fixed_slopes (D := D+M) hf.continuousOn hR hz he] with n ha' ht' hr' hs'
  intro ι _ _ w d hd hd' hlen hsep hx
  refine ⟨ha' w,fun a β hβ' => ⟨fun s hs => ?_,fun χ hχ => ?_⟩⟩
  · exact ht' w hd hd' hlen hsep a
      (hs' w hx s (fun i => (hs i).trans (le_add_of_nonneg_right hM))) hβ'
  have hS := hr' w hx χ hχ
  refine ht' w hd hd' hlen hsep a ⟨hS.meas,?_,hS.pair⟩ hβ'
  intro i
  obtain ⟨U,hm,hu,hs⟩ := hS.small i
  exact ⟨U,hm,hu,fun X hX => (hs X hX).trans (le_add_of_nonneg_left hD)⟩

end OracleCount.GridCone
