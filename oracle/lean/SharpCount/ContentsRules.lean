module

public import SharpCount.Contents
public import SharpRisk.Pilot

/-! # The contents law for the oracle and for one rule computed from the sample

`contents_law` holds for every pilot with (P') and (D). Here are the two main cases: the true
density itself, so exact oracle histograms, and the spline chosen by cross-validation. -/

open MeasureTheory Set Filter
open scoped Topology
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-- Condition (R) implies (P'). -/
theorem closeP_of_risk (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hg : PilotRisk f g) : CloseP f g := by
  refine ⟨fun n X => (hg.l2 n).memLp X, fun ε hε δ hδ => ?_⟩
  have h1 := hg.lim.eventually_lt_const (show 0 < δ * ε^2 by positivity)
  filter_upwards [h1, hg.int] with n hn hi
  have hP := sampleLaw_prob h n
  set S := {X : Fin n → ℝ | ε^2 ≤ (n:ℝ)^(2/3:ℝ) * sqDist (g n X) f} with hS
  have h2 : ε^2 * (sampleLaw f n).real S ≤ ∫ X, (n:ℝ)^(2/3:ℝ) * sqDist (g n X) f ∂sampleLaw f n :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun X => mul_nonneg (by positivity) (sqDist_nonneg _ _)) (hi.const_mul _) _
  rw [integral_const_mul] at h2
  refine ⟨(toMeasurable (sampleLaw f n) S)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]
    have : ε^2 * (sampleLaw f n).real S < ε^2 * δ := by linarith [mul_comm δ (ε^2)]
    exact (lt_of_mul_lt_mul_left this (by positivity)).le
  · intro X hX
    have h3 : (n:ℝ)^(2/3:ℝ) * sqDist (g n X) f < ε^2 := by
      by_contra hc
      exact hX (subset_toMeasurable _ _ (not_lt.1 hc))
    have h4 : (n:ℝ)^(1/3:ℝ) * √(sqDist (g n X) f) = √((n:ℝ)^(2/3:ℝ) * sqDist (g n X) f) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n:ℝ)^(2/3:ℝ)),
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h4]
    exact (Real.sqrt_le_left hε.le).2 h3.le

/-- The true density is close to itself. -/
theorem closeP_self (h : H1Density f) : CloseP f fun _ _ => f := by
  refine ⟨fun _ _ => h1_memLp h, fun ε hε δ hδ => Eventually.of_forall fun n => ?_⟩
  have e : sqDist f f = 0 := by simp [sqDist]
  exact ⟨univ, MeasurableSet.univ, by simpa using hδ.le, fun X _ => by simpa [e] using hε.le⟩

/-- The true density satisfies (D). -/
theorem slopeClose_self (h : H1Density f) : SlopeClose f fun _ _ => f :=
  ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
   { ac := fun _ _ => h.ac
     r_nonneg := fun _ _ => le_rfl
     r_int := fun _ => by simp
     r_lim := by simp
     ν_nonneg := fun _ _ _ => le_rfl
     bound := Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => by simp
     W_nonneg := fun _ _ _ => le_rfl
     W_meas := fun _ => measurable_const
     window := Eventually.of_forall fun _ _ _ _ _ _ _ => le_rfl
     small := fun ε hε => by simp [hε.not_ge] }⟩

/-- **The contents of the oracle's bins.** For every density f in H¹[0,1] that is not uniform, the
bin sizes of all histograms within o(n^{-7/3}) of the least loss follow the Borel law. -/
theorem oracle_contents (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear f X B (τ n) → 0 < occupied X B ∧
      Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
      ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε :=
  contents_law h hne (closeP_self h) (slopeClose_self h) h0 hτ hε

/-- **The contents of the bins of a rule computed from the sample.** The same for the histogram
fitted to the linear spline chosen by cross-validation on the same sample. -/
theorem cv_contents (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (cvSpline n (s n) X) X B (τ n) → 0 < occupied X B ∧
      Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
      ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε :=
  have hr := cvSpline_risk h hs hmin
  contents_law h hne (closeP_of_risk h hr)
    (slopeClose_of_spline h top_range (fun n _ => cvSpline_coef (hs n) _) hr) h0 hτ hε

/-- **One rule for risk and contents.** One histogram computed from the sample alone has, for every
density in H¹[0,1], the sharp risk of the oracle, and for every such density that is not uniform its
bin contents follow the Borel law. -/
theorem data_driven_contents : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ n X, FreePartition (B n X)) ∧ ∀ f : ℝ → ℝ, H1Density f →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
      ((∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → ∀ ε : ℝ, 0 < ε → WHP f fun n X =>
        0 < occupied X (B n X) ∧
        Summable (fun k : ℕ =>
          |(sizeCount X (B n X) (k+1) : ℝ) / occupied X (B n X) - borelMass (k+1)|) ∧
        ∑' k : ℕ, |(sizeCount X (B n X) (k+1) : ℝ) / occupied X (B n X) - borelMass (k+1)| ≤ ε) := by
  obtain ⟨s, B, hs, -, -, hcv, hB, H⟩ := data_driven_histogram
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * (n:ℝ)^(-3:ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_add hn']
    norm_num
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Bins, FreePartition B₀ := ⟨_, (hB 1 le_rfl fun _ => 0).1⟩
  refine ⟨fun n X => if 1 ≤ n then B n X else B₀, fun n X => ?_, fun f h => ⟨?_, fun hne ε hε => ?_⟩⟩
  · dsimp only
    split_ifs with hn
    · exact (hB n hn X).1
    · exact hB₀
  · obtain ⟨-, -, hl, hi, -⟩ := H f h
    have h1 := hl.add (oracle_tendsto h)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hi, eventually_ge_atTop 1] with n hn hn1
    simp only [ite_eq_left hn1]
    rw [integral_sub hn.1 hn.2]; ring
  · intro δ hδ
    filter_upwards [cv_contents h hne hs hcv (fun n => by positivity) hτ hε δ hδ,
      eventually_ge_atTop 1] with n hn hn1
    obtain ⟨E, hE, hE', hE''⟩ := hn
    refine ⟨E, hE, hE', fun X hX => ?_⟩
    simp only [ite_eq_left hn1]
    exact hE'' X hX _ (hB n hn1 X)

end OracleCount.SharpCount
