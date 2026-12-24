module

public import SlopeRule.CosRule

/-! # Consistency in probability is enough

`guard X s` is the slope s if it is within distance 1 of the cosine slope, and the cosine slope
otherwise. If the squared error of s tends to zero in probability, that of `guard X s` has a bound
whose mean tends to zero, so `data_cap` applies (`guarded_sharp`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f : ℝ → ℝ} {n : ℕ}

open Classical in
/-- The slope s, replaced by the cosine slope if the two are far apart. -/
def guard {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ → ℝ :=
  if sqDist s (cosSlope (lowFreq n) X) ≤ 1 then s else cosSlope (lowFreq n) X

/-- If p n η → 0 for every η > 0, the same holds for some η n → 0. -/
theorem exists_diagonal {p : ℕ → ℝ → ℝ} (h1 : ∀ n η, p n η ≤ 1)
    (hp : ∀ η, 0 < η → Tendsto (fun n => p n η) atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧ ∀ n, p n (η n) ≤ η n := by
  classical
  let Q (n K : ℕ) : Prop := p n (1 / ((K:ℝ) + 1)) ≤ 1 / ((K:ℝ) + 1)
  let k (n : ℕ) : ℕ := Nat.findGreatest (Q n) n
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    have h0 : (0:ℝ) < 1 / ((K:ℝ) + 1) := by positivity
    filter_upwards [(hp _ h0).eventually_le_const h0, eventually_ge_atTop K] with n h2 h3
    exact Nat.le_findGreatest h3 h2
  refine ⟨fun n => 1 / ((k n : ℝ) + 1), fun n => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk, fun n => ?_⟩
  have h0 : Q n 0 := by simpa [Q] using h1 n 1
  exact Nat.findGreatest_spec (P := Q n) (Nat.zero_le n) h0

/-- The guarded slope is consistent in mean. -/
theorem guard_consistent (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    (hp : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0)) :
    ∃ E : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, ∀ X, sqDist (guard X (s n X)) (deriv f) ≤ E n X) ∧
      (∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n)) ∧
      Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) := by
  have hprob := sampleLaw_prob h
  obtain ⟨E, e1, e2, e3⟩ := cosSlope_consistent h
  obtain ⟨η, h0, hη, hle⟩ := exists_diagonal
    (p := fun n η => (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)})
    (fun n η => measureReal_le_one) hp
  let A (n : ℕ) : Set (Fin n → ℝ) :=
    toMeasurable (sampleLaw f n) {X | η n < sqDist (s n X) (deriv f)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_toMeasurable _ _
  have hAp (n : ℕ) : (sampleLaw f n).real (A n) ≤ η n := by
    refine le_of_eq_of_le ?_ (hle n)
    simp only [A, measureReal_def, measure_toMeasurable]
  have i1 (n : ℕ) : Integrable ((A n).indicator fun _ => (2:ℝ)) (sampleLaw f n) :=
    (integrable_const 2).indicator (hA n)
  refine ⟨fun n X => η n + 2 * E n X + (A n).indicator (fun _ => 2) X, ?_, ?_, ?_⟩
  · filter_upwards [e1] with n hE X
    have hc : MemLp (cosSlope (lowFreq n) X) 2 unitVol := sinePoly_memLp _ _
    have k0 := sqDist_nonneg (cosSlope (lowFreq n) X) (deriv f)
    have k1 := hE X
    have k2 : 0 ≤ (A n).indicator (fun _ => (2:ℝ)) X := indicator_nonneg (fun _ _ => zero_le_two) X
    have k3 := h0 n
    unfold guard
    split_ifs with hd
    · by_cases hX : η n < sqDist (s n X) (deriv f)
      · have hXA : X ∈ A n := subset_toMeasurable _ _ hX
        rw [indicator_of_mem hXA]
        linarith [sqDist_tri (hs n X) hc (deriv_memLp h)]
      · linarith
    · linarith
  · filter_upwards [e2] with n hE
    exact ((integrable_const _).add (hE.const_mul 2)).add (i1 n)
  · have hl : Tendsto (fun n => η n + 2 * (∫ X, E n X ∂sampleLaw f n) + 2 * η n) atTop (𝓝 0) := by
      simpa using (hη.add (e3.const_mul 2)).add (hη.const_mul 2)
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [e1] with n hE
      refine integral_nonneg fun X => ?_
      have k1 := (sqDist_nonneg (cosSlope (lowFreq n) X) (deriv f)).trans (hE X)
      have k2 : 0 ≤ (A n).indicator (fun _ => (2:ℝ)) X :=
        indicator_nonneg (fun _ _ => zero_le_two) X
      have k3 := h0 n
      change 0 ≤ η n + 2 * E n X + (A n).indicator (fun _ => (2:ℝ)) X
      positivity
    · filter_upwards [e2] with n hE
      have j1 : Integrable (fun X => η n + 2 * E n X) (sampleLaw f n) :=
        (integrable_const _).add (hE.const_mul 2)
      rw [integral_add j1 (i1 n), integral_add (integrable_const _) (hE.const_mul 2),
        integral_const_mul, integral_indicator (hA n)]
      simp only [integral_const, probReal_univ, measureReal_restrict_apply_univ,
        smul_eq_mul]
      linarith [hAp n]

/-- **A slope that is consistent in probability is enough**, once it is guarded. -/
theorem guarded_sharp {a : ℝ} (ha : 1 ≤ a) (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    (hp : ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, SlopeFit X (dataWidth a X (guard X (s n X)))
      (guard X (s n X)) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) := by
  obtain ⟨E, e1, e2, e3⟩ := guard_consistent h hs hp
  refine data_cap ha h (s := fun n X => guard X (s n X)) (fun n X => ?_) e1 e2 e3 hτ hm hB
  unfold guard
  split_ifs
  · exact hs n X
  · exact sinePoly_memLp _ _

end OracleCount.SlopeRule
