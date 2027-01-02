module
public import GridCounts.LLNLimit
import Mathlib.Tactic

/-! # The limsup formulation of the window estimate

For oracle/notes/ratio-one-general.md §5, Step 4. The number, locations
and paths of the windows may change with n. Requiring a realization
only eventually avoids postulating grid cells at small sample sizes.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} {b G : ℕ → ℝ} {R c D β₀ C A : ℝ}

/-- The centering is the independent Gaussian mean from (5.3), even
though the actual path and score need not be independent. -/
theorem CountExperiment.fluctuation_eq {n : ℕ} {ι : Type*} {Λ : ℝ}
    {w : ι → CountWindow (cubeTime n) Λ R} (a : CountExperiment f n C A w)
    (hf : H1Density f) (S : ι → (Fin n → ℝ) → ℝ) (β : ι → ℝ) (i : ι)
    (z : (Fin n → ℝ) × (∀ i, (w i).Path)) :
    let s := S i z.1
    let T := cubeTime n
    a.fluctuation S β i z = (w i).count f (β i) (z.2 i,s) -
      binMoment ((normalProduct (gridDrift f T (w i).x s (w i).t)
        (gridVariance f T (w i).t)).map gridPath) Λ s (β i*Λ^(-(6:ℝ)/5)) 1 := by
  intro s T
  rw [← (w i).integral_count_pow (a.strong i).gaussian hf]
  simp only [pow_one]
  rfl

/-- A deviation probability at one sample size, for either score rule. -/
def WindowRisk (f : ℝ → ℝ) (b G : ℕ → ℝ) (R c D β₀ C A ζ η : ℝ) (n : ℕ) (p : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R) (d : ℝ),
    0 < d ∧ d ≤ ζ ∧ c ≤ Fintype.card ι * d ∧
    (∀ i j, i ≠ j → d ≤ |(w i).x-(w j).x|) ∧ (∀ i, (w i).x ∈ Icc ζ (1-ζ)) ∧
    ∃ (a : CountExperiment f n C A w) (β : ι → ℝ), (∀ i, |β i| ≤ β₀) ∧
      ((∃ s : ι → ℝ, (∀ i, |s i| ≤ D) ∧ p = a.risk (fun i _ => s i) β η) ∨
       (∃ χ : ι → ℝ → ℝ, (∀ i, LocalCutoff ζ (w i).x (χ i)) ∧
         p = a.risk (fun i => cutSlope (χ i) (b n) (w i).x) β η))

theorem WindowLLN.limsup (h : WindowLLN f b G R c D β₀) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ L > (0:ℝ),
      ∀ ζ : ℝ, 0 < ζ →
      (∀ᶠ n in atTop, ∀ {ι : Type} [Fintype ι] [Nonempty ι]
        (w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R) {d : ℝ},
        0 < d → d ≤ ζ → c ≤ Fintype.card ι * d →
        (∀ i j, i ≠ j → d ≤ |(w i).x-(w j).x|) → (∀ i, (w i).x ∈ Icc ζ (1-ζ)) →
        Nonempty (CountExperiment f n C A w)) ∧
      ∀ η : ℝ, 0 < η → ∀ p : ℕ → ℝ,
        (∀ᶠ n in atTop, WindowRisk f b G R c D β₀ C A ζ η n (p n)) →
        Filter.limsup p atTop ≤ L*ζ/η^2 := by
  obtain ⟨C,hC,A,hA,L,hL,hu⟩ := h
  refine ⟨C,hC,A,hA,L,hL,fun ζ hz => ⟨?_,?_⟩⟩
  · filter_upwards [hu ζ 1 1 hz one_pos one_pos] with n hn
    intro ι _ _ w d hd hd' hl hs hx
    exact (hn w hd hd' hl hs hx).1
  intro η hη p hp
  have h₀ : ∀ᶠ n in atTop, 0 ≤ p n := by
    filter_upwards [hp] with n hn
    obtain ⟨ι,_,_,w,d,_,_,_,_,_,a,β,_,hcase⟩ := hn
    rcases hcase with ⟨_,_,he⟩ | ⟨_,_,he⟩ <;> rw [he] <;> exact measureReal_nonneg
  refine le_of_forall_pos_le_add fun ε he => limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ h₀) ?_
  filter_upwards [hp,hu ζ η ε hz hη he] with n hn ht
  obtain ⟨ι,_,_,w,d,hd,hd',hlen,hs,hx,a,β,hβ,hcase⟩ := hn
  obtain ⟨h₁,h₂⟩ := (ht w hd hd' hlen hs hx).2 a β hβ
  rcases hcase with ⟨s,h,heq⟩ | ⟨χ,h,heq⟩
  · rw [heq]
    exact h₁ s h
  · rw [heq]
    exact h₂ χ h

end OracleCount.GridCone
