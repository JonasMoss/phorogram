module

public import LineRisk.Knots

/-! # Grids with estimated location and scale

The grid has centre a and scale s, both computed from the sample. If a, s and 1/s are bounded in
probability, the grid is fine with probability close to one, and the bound for all fine sets
applies. No measurability of a and s is needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-- The grid is fine when the centre and the scale are bounded. -/
theorem scaleKnots_fine {a s ε M h Λ : ℝ} (hΛ : 0 < Λ) (ha : |a| ≤ Λ) (hs : Λ⁻¹ ≤ s)
    (hs' : s ≤ Λ) (hε : 0 < ε) (hh : 0 < h) (hεh : ε ≤ h) (hM : 0 ≤ M) :
    LineFine (scaleKnots a s ε M h) (2*Λ*ε) (M/Λ - Λ - 1) (2*Λ*h) := by
  have hs0 : 0 < s := (inv_pos.mpr hΛ).trans_le hs
  have hsε : 0 < s*ε := by positivity
  have hsh : 0 < s*h := by positivity
  have h1 : s*ε ≤ Λ*ε := by gcongr
  have h2 : s*h ≤ Λ*h := by gcongr
  have h3 : s*ε ≤ s*h := by gcongr
  have h4 : M/Λ ≤ s*M := by
    rw [div_eq_inv_mul]; gcongr
  have ha' := abs_le.mp ha
  have hΛε : 0 < Λ*ε := by positivity
  have hΛh : 0 < Λ*h := by positivity
  -- the grid point just below z
  have hdown (z : ℝ) : a + s*ε*⌊(z-a)/(s*ε)⌋ ≤ z ∧ z < a + s*ε*⌊(z-a)/(s*ε)⌋ + s*ε := by
    have h5 := Int.floor_le ((z-a)/(s*ε))
    have h6 := Int.lt_floor_add_one ((z-a)/(s*ε))
    rw [le_div_iff₀ hsε] at h5
    rw [div_lt_iff₀ hsε] at h6
    constructor <;> linarith
  refine ⟨fun z hz1 hz2 => ?_, fun z => ?_⟩
  · obtain ⟨h5, h6⟩ := hdown z
    refine ⟨_, Or.inl (Or.inl ⟨abs_le.mpr ⟨?_, ?_⟩, _, rfl⟩), ?_, h5⟩ <;> linarith
  · rcases le_total (a + s*M) z with hz | hz
    · -- right of the window
      have h0 : 0 ≤ (z-a-s*M)/(s*h) := div_nonneg (by linarith) hsh.le
      have h5 := Nat.floor_le h0
      have h6 := Nat.lt_floor_add_one ((z-a-s*M)/(s*h))
      rw [le_div_iff₀ hsh] at h5
      rw [div_lt_iff₀ hsh] at h6
      refine ⟨_, Or.inl (Or.inr ⟨⌊(z-a-s*M)/(s*h)⌋₊, rfl⟩), ?_, ?_⟩ <;> linarith
    rcases le_total z (a - s*M) with hz' | hz'
    · -- left of the window
      have h0 : 0 ≤ (a-z-s*M)/(s*h) := div_nonneg (by linarith) hsh.le
      have h5 := Nat.le_ceil ((a-z-s*M)/(s*h))
      have h6 := Nat.ceil_lt_add_one h0
      rw [div_le_iff₀ hsh] at h5
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hsh] at h6
      refine ⟨_, Or.inr ⟨⌈(a-z-s*M)/(s*h)⌉₊, rfl⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨h5, h6⟩ := hdown z
      by_cases h7 : a - s*M ≤ a + s*ε*⌊(z-a)/(s*ε)⌋
      · refine ⟨_, Or.inl (Or.inl ⟨abs_le.mpr ⟨?_, ?_⟩, _, rfl⟩), ?_, h5⟩ <;> linarith
      · -- the left end of the window is closer
        refine ⟨a - s*M, Or.inr ⟨0, by simp⟩, ?_, hz'⟩
        linarith [not_le.mp h7]

/-- **Knots on a grid with estimated location and scale.** -/
theorem line_scale_knots (h : LineH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : LinePilotRisk f g)
    {a s : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hs : ∀ η : ENNReal, 0 < η → ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ n in atTop, sampleLaw n (tailLaw f)
      {X | ¬(|a n X| ≤ Λ ∧ Λ⁻¹ ≤ s n X ∧ s n X ≤ Λ)} ≤ η)
    {ε M τ : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hτ0 : ∀ n, 0 ≤ τ n) (hM : Tendsto M atTop atTop)
    (hε : Tendsto (fun n : ℕ => ε n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => sampleLaw n (tailLaw f) {X | ∃ B : Bins, LineKnotFit (g n X) X
      (scaleKnots (a n X) (s n X) (ε n) (M n) ((n:ℝ)^(-(1/3):ℝ))) (τ n) B ∧
        lineOracle f X + δ * (n:ℝ)^(-(2/3):ℝ) < lineLoss f X B}) atTop (𝓝 0) := by
  have hp0 := h.density.prob
  have hp (n : ℕ) : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by
    unfold sampleLaw; infer_instance
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨Λ, hΛ, hs⟩ := hs (η/2) (ENNReal.half_pos hη.ne')
  have hd : Tendsto (fun n : ℕ => 2*Λ*ε n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    have := hε.const_mul (2*Λ)
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hK : Tendsto (fun n => M n/Λ - Λ - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      (tendsto_atTop_add_const_right _ (-Λ) (hM.atTop_div_const hΛ))
  obtain ⟨R, hR0, hRi, hRl, hR⟩ := line_any_knots h hg (A := 2*Λ) (by positivity)
    (d := fun n => 2*Λ*ε n) (K := fun n => M n/Λ - Λ - 1)
    (fun n => by have := hε0 n; positivity) hτ0 hK hd hτ
  have hmk : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((n:ℝ)^(2/3:ℝ) * (∫ X, R n X ∂sampleLaw n (tailLaw f))/δ)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hRl.div_const δ)
    rwa [zero_div, ENNReal.ofReal_zero] at this
  filter_upwards [hs, hRi, hR, hmk.eventually_le_const (ENNReal.half_pos hη.ne'),
    hε.eventually_lt_const one_pos, hM.eventually_ge_atTop 0, eventually_ge_atTop 1]
    with n h1 h2 h3 h4 h5 h7 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have ht0 : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by linarith
  have hεn := hε0 n
  have hεh : ε n ≤ (n:ℝ)^(-(1/3):ℝ) := by
    rw [Real.rpow_neg hn'.le, ← one_div, le_div_iff₀ ht0]; exact h5.le
  set c := δ * (n:ℝ)^(-(2/3):ℝ) with hc
  have hc0 : 0 < c := by positivity
  -- Markov's inequality for the error
  have hmarkov : sampleLaw n (tailLaw f) {X | c ≤ R n X} ≤ η/2 := by
    refine le_trans ?_ h4
    have h8 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hR0 n)) h2 c
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h9 : (n:ℝ)^(2/3:ℝ) * c = δ := by
      rw [hc, mul_left_comm, ← Real.rpow_add hn']; norm_num
    rw [le_div_iff₀ hδ]
    calc _ = (n:ℝ)^(2/3:ℝ) * (c * (sampleLaw n (tailLaw f)).real {X | c ≤ R n X}) := by
          rw [← mul_assoc, h9, mul_comm]
      _ ≤ _ := by gcongr
  calc _ ≤ sampleLaw n (tailLaw f)
        ({X | ¬(|a n X| ≤ Λ ∧ Λ⁻¹ ≤ s n X ∧ s n X ≤ Λ)} ∪ {X | c ≤ R n X}) := by
        refine measure_mono_ae ?_
        filter_upwards [h3] with X hX hXB
        obtain ⟨B, hB, hlt⟩ := hXB
        by_cases h8 : |a n X| ≤ Λ ∧ Λ⁻¹ ≤ s n X ∧ s n X ≤ Λ
        · have h9 := hX _ B (scaleKnots_fine hΛ h8.1 h8.2.1 h8.2.2 hεn (by positivity) hεh h7)
            hB
          exact Or.inr (show c ≤ R n X by linarith)
        · exact Or.inl h8
    _ ≤ η/2 + η/2 := (measure_union_le _ _).trans (add_le_add h1 hmarkov)
    _ = η := ENNReal.add_halves η

end OracleCount.LineRisk
