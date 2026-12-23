module

public import H1Counts.Weighted

/-! # Weighted tests with small variance

The tests of the dyadic chain are multiplied by a fixed weight, for example the indicator of a small
set of times. All variances are then at most μ. The Bernstein bounds hold for all tests at once with
the variance floor μ 2^-j in place of 2^-j. This keeps the gain from μ at coarse scales. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {Ω : Type*} {ε y C μ : ℝ}

/-- The boundary scales like a standard deviation. -/
theorem boundary_scale (hμ : 0 < μ) (ε v x : ℝ) :
    √μ * boundary (ε/√μ) v x = boundary ε (μ*v) x := by
  have h := sqrt_pos.mpr hμ
  unfold boundary
  rw [mul_add, ← sqrt_mul hμ.le, show μ * (2*v*x) = 2*(μ*v)*x by ring]
  congr 1
  field_simp

/-- The simultaneous event for tests with weight χ and variance at most μ. -/
structure RareEvent (χ z : ℝ → ℝ) (τ : Finset ℝ) (g : Rules) (C ε y μ : ℝ) : Prop where
  windows : WindowControl z ε y
  catalogue : ∀ j k (c : ListCode (codeRadius C) y j k),
    |realization ε τ (fun t => χ t * listed (g j) (previous g j) c z t)| ≤
      boundary ε (2 * timeVariance (fun t => χ t * listed (g j) (previous g j) c z t)
        + μ * (1/2:ℝ)^j) (y + (listExponent C + 2) * ((k:ℝ) + 1) * (y+j+1))

/-- The event has probability at least 1 - 12 exp(-y), uniformly in the weight and in μ. -/
theorem rare_event [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → Finset ℝ} {g : Rules} {χ : ℝ → ℝ} (h : MeshLaws P ε τ) (hχ : Weight χ)
    (hμ : 0 < μ)
    (hV : ∀ H : ℝ → ℝ, (∀ t, |H t| ≤ 1) → timeVariance (fun t => χ t * H t) ≤ μ)
    (hy : 1 ≤ y) (hC : 1 ≤ C) (hg : ∀ j, FewBreaks (g j)) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ w ∈ G, (∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1) ∧
        RareEvent χ (preState ε (τ w)) (τ w) g C ε y μ := by
  have hr : 0 ≤ codeRadius C := by unfold codeRadius; linarith
  have hs := sqrt_pos.mpr hμ
  have hp (j) : FewBreaks (previous g j) := by
    cases j with
    | zero => exact fewBreaks_of_continuous continuous_const
    | succ j => exact hg j
  obtain ⟨W, hm, hb, hw'⟩ := window_event
    (preState_windowTail h.positive h.measurable h.law h.independent h.times) hy
  -- the tests divided by their largest standard deviation
  let M (j k : ℕ) (c : ListCode (codeRadius C) y j k) (w : Ω) : ℝ := realization ε (τ w)
    (fun t => χ t * listed (g j) (previous g j) c (preState ε (τ w)) t)
  let V (j k : ℕ) (c : ListCode (codeRadius C) y j k) (w : Ω) : ℝ :=
    timeVariance (fun t => χ t * listed (g j) (previous g j) c (preState ε (τ w)) t)
  obtain ⟨F, hf, hp', hF⟩ := entropy_catalogue (P := P) (ε := ε/√μ)
    (I := ListCode (codeRadius C) y) (fun j k c w => M j k c w / √μ) (fun j k c w => V j k c w / μ)
    hy (by positivity : 0 ≤ 32 * codeRadius C + 17) (listCode_card hr hy) (by
      intro j k c v x hv hx
      refine (measureReal_mono fun w hw => ?_).trans
        (weighted_bernstein h hχ (hg j) (hp j) c (μ*v) x (by positivity) hx)
      obtain ⟨h1, h2⟩ := hw
      refine ⟨?_, ?_⟩
      · change _ < |M j k c w|
        rwa [← boundary_scale hμ, ← lt_div_iff₀' hs, ← abs_of_pos hs, ← abs_div, abs_of_pos hs]
      · rw [mul_comm]; exact (div_le_iff₀ hμ).mp h2)
  let bad := {w | ¬ ∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1}
  have hn : P bad = 0 := ae_iff.mp h.interior
  refine ⟨(W ∩ F) ∩ (toMeasurable P bad)ᶜ,
    (hm.inter hf).inter (measurableSet_toMeasurable _ _).compl, ?_, fun w hω => ⟨?_, hw' w hω.1.1,
      fun j k c => ?_⟩⟩
  · rw [compl_inter, compl_compl, compl_inter]
    refine (measureReal_union_le _ _).trans ?_
    have h0 : P.real (toMeasurable P bad) = 0 := by
      simp [measureReal_def, measure_toMeasurable, hn]
    rw [h0, add_zero]
    exact (measureReal_union_le _ _).trans ((add_le_add hb hp').trans_eq (by ring))
  · exact Classical.byContradiction fun hb => hω.2 (subset_toMeasurable P bad hb)
  · have h0 := (timeVariance_mem (H := fun t => χ t * listed (g j) (previous g j) c
      (preState ε (τ w)) t) (fun t _ => hχ.mul_le (listed_abs _ _ _ _ t) _)).1
    have h1 := hF w hω.1.2 j k c ⟨div_nonneg h0 hμ.le,
      (div_le_one hμ).mpr (hV _ (listed_abs _ _ _ _))⟩
    rw [abs_div, abs_of_pos hs, div_le_iff₀' hs, boundary_scale hμ] at h1
    refine h1.trans_eq ?_
    unfold listExponent V
    congr 1
    field_simp

end OracleCount.GridH1
