module
public import GridCounts.LLNExperiment
public import GridCounts.LLNMoment
public import GridCounts.LLNTail
public import GridCounts.LLNAverage
import Mathlib.Tactic

/-! # A finite bound on the centered window average

For oracle/notes/ratio-one-general.md §5, Step 4. Clip both the observed
count and the statistic inside its fixed-slope mean. Use the product
estimate for far pairs and remove the clipping at first-moment cost.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

namespace CountExperiment

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ}
  {C A R Λ ζ D e K B β₀ η c d : ℝ} {ι : Type*} [Fintype ι]
  {w : ι → CountWindow (cubeTime n) Λ R} (a : CountExperiment f n C A w)
  {S : ι → (Fin n → ℝ) → ℝ} {β : ι → ℝ}

private theorem clip_lift {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace γ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure γ} [IsProbabilityMeasure P] {Q : Measure α} [IsProbabilityMeasure Q]
    {proj : Ω → γ} {Z : γ → α} {S : γ → ℝ} {F : α × ℝ → ℝ} {M δ : ℝ} {E : Set γ}
    (ha : MeasurePreserving proj μ P) (hZ : Measurable Z) (hS : Measurable S)
    (hF : Measurable F) (hn : ∀ v, 0 ≤ F v) (hb : ∀ v, F v ≤ M)
    (hK : 0 < K) (hB : 0 ≤ B) (hE : MeasurableSet E) (he : P.real E ≤ δ)
    (hp : (∫ z in Eᶜ, F (Z z,S z)^2 ∂P) ≤ B)
    (hq : ∀ z ∉ E, (∫ v, F (v,S z)^2 ∂Q) ≤ B) :
    let U := fun z => centered Q F (Z (proj z),S (proj z))
    let W := fun z => centered Q (fun v => min (F v) K) (Z (proj z),S (proj z))
    Measurable W ∧ Integrable (fun z => W z ^ 2) μ ∧ Integrable (fun z => U z - W z) μ ∧
      (∫ z, W z ^ 2 ∂μ) ≤ 4*B+K^2*δ ∧ (∫ z, |U z-W z| ∂μ) ≤ 2*B/K+2*M*δ := by
  intro U W
  let G := fun v => min (F v) K
  have hY := hZ.prodMk hS
  have hG : Measurable G := hF.min measurable_const
  have hn' (v) : 0 ≤ G v := le_min (hn v) hK.le
  have hb' (v) : G v ≤ K := min_le_right _ _
  have hU := (measurable_centered Q hF).comp hY
  have hW := (measurable_centered Q hG).comp hY
  have hi : Integrable U μ := by
    refine (integrable_const M).mono' (hU.comp ha.measurable).aestronglyMeasurable ?_
    exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_centered_le Q hF hn hb _
  have hi' : Integrable W μ := by
    refine (integrable_const K).mono' (hW.comp ha.measurable).aestronglyMeasurable ?_
    exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_centered_le Q hG hn' hb' _
  have hm' : Measurable W := hW.comp ha.measurable
  refine ⟨hm',?_,hi.sub hi',?_⟩
  · refine (integrable_const (K^2)).mono' (hm'.pow_const 2).aestronglyMeasurable ?_
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_centered_le Q hG hn' hb' _) 2
  obtain ⟨h₁,h₂⟩ := centered_clip_bounds hZ hS hF hn hb hK hB hE he hp hq
  rw [← ha.map_eq,integral_map ha.aemeasurable] at h₁
  · rw [← ha.map_eq,integral_map ha.aemeasurable] at h₂
    · exact ⟨h₁,h₂⟩
    · exact (hU.sub hW).abs.aestronglyMeasurable
  · exact (hW.pow_const 2).aestronglyMeasurable

theorem clip_bounds (hf : ContinuousOn f (Icc 0 1)) (hΛ : 1 ≤ Λ)
    (hs : LLNSlopes f n R ζ D e w S) (hβ : ∀ i, |β i| ≤ β₀)
    (hB : 0 < B) (hm : LLNMoment f n Λ R C A D β₀ B) (hK : 0 < K) (i : ι) :
    Measurable (a.clipped S β K i) ∧
    Integrable (fun z => a.clipped S β K i z ^ 2) a.law ∧
    Integrable (fun z => a.fluctuation S β i z - a.clipped S β K i z) a.law ∧
    (∫ z, a.clipped S β K i z ^ 2 ∂a.law) ≤ 4*B+K^2*((A+8)/cubeTime n) ∧
    (∫ z, |a.fluctuation S β i z-a.clipped S β K i z| ∂a.law) ≤
      2*B/K+2*(2*R*Λ)*((A+8)/cubeTime n) := by
  obtain ⟨E,hE,hp,h₁,h₂⟩ := hm (w i) (a.strong i) (hs.small i) (hβ i)
  exact clip_lift (Q := (a.J i).snd) (a.window i) measurable_snd
    ((hs.meas i).comp measurable_fst) ((w i).measurable_count hf (β i))
    ((w i).count_nonneg f _) ((w i).count_le hΛ f _) hK hB.le hE hp h₁ h₂

/-- The deviation probability for the original counts, without clipping. -/
def risk (S : ι → (Fin n → ℝ) → ℝ) (β : ι → ℝ) (η : ℝ) :=
  a.law.real {z | η < |(∑ i, a.fluctuation S β i z) / Fintype.card ι|}

theorem finite_bound [Nonempty ι] (hf : ContinuousOn f (Icc 0 1)) (hΛ : 1 ≤ Λ)
    (hs : LLNSlopes f n R ζ D e w S) (hβ : ∀ i, |β i| ≤ β₀)
    (hB : 0 < B) (hm : LLNMoment f n Λ R C A D β₀ B) (hK : 0 < K)
    (he : 0 < e) (hη : 0 < η) (hz : 0 < ζ) (hd : 0 < d) (hc : 0 < c)
    (hlen : c ≤ Fintype.card ι * d) (hsep : ∀ i j, i ≠ j → d ≤ |(w i).x-(w j).x|) :
    a.risk S β η ≤
      ((4*B + K^2*((A+8)/cubeTime n))*((2*ζ+d)/c) + 2*K^2*e)/(η/2)^2 +
        (2*B/K + 2*(2*R*Λ)*((A+8)/cubeTime n))/(η/2) := by
  have h := a.clip_bounds hf hΛ hs hβ hB hm hK
  have hu := lln_average_transfer (P := a.law) (x := fun i => (w i).x)
    (Z := a.clipped S β K) (U := a.fluctuation S β) (half_pos hη)
    (show 0 ≤ 2*K^2*e by positivity) hz hd hc hlen hsep
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.2.1)
    (a.far hf hs hz hK β) (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
  exact hu

end CountExperiment
end OracleCount.GridCone
