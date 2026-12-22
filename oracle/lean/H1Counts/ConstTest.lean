module

public import H1Counts.Exceptional

/-! Sign tests against finitely many constants, restricted to a small set. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ε δ x : ℝ} {τ : Ω → Finset ℝ} {D : Set ℝ} {g : ℝ → ℝ}

theorem ind_variance (hD : MeasurableSet D) (hδ : volume.real (D ∩ Ico 0 1) ≤ δ)
    {H : ℝ → ℝ} (hH : ∀ t, |H t| ≤ 1) : timeVariance (fun t => ind D t * H t) ≤ δ := by
  refine (timeVariance_le hD (fun t _ => ?_) (fun t _ ht => by simp [ind, ht])).trans hδ
  by_cases h : t ∈ D <;> simp [ind, h, hH t]

/-- A one-letter code realizes the test g(Z - c) for a grid constant c. -/
theorem const_test (h : MeshLaws P ε τ) (hW : Weight (ind D)) (hD : MeasurableSet D)
    (hδ0 : 0 < δ) (hδ : volume.real (D ∩ Ico 0 1) ≤ δ) (hx : 0 < x)
    (hg : FewBreaks g) (hg1 : ∀ t, |g t| ≤ 1) (m : ℕ) (a : ℤ) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 2 * exp (-x) ∧ ∀ w ∈ G,
      |realization ε (τ w) (fun t => ind D t * g (preState ε (τ w) t - (a:ℝ) * width m / 8))| ≤
        boundary ε δ x := by
  have hw : width m ≤ 1 := (width_anti.antitone (Nat.zero_le m)).trans_eq (by simp [width])
  have hw0 := width_pos m
  have hdec : decodeFine m a = (a:ℝ) * width m / 8 := by
    rw [decodeFine, width, mul_div_assoc]
  obtain ⟨l, hd, hk, hf, _⟩ := exists_letter (R := |(a:ℝ)| + 1) (y := 1) (j := m) (d := 0) (k := 0)
    (z := a) (w := 0) (by omega) (by simp) (by
      rw [hdec, abs_div, abs_mul, abs_of_pos hw0, abs_of_pos (by norm_num : (0:ℝ) < 8)]
      have := mul_le_mul_of_nonneg_left hw (abs_nonneg (a:ℝ))
      have := abs_nonneg (a:ℝ)
      linarith) (by
      simp only [decodeCoarse, Int.cast_zero, zero_mul, abs_zero]
      have := abs_nonneg (a:ℝ); positivity)
  let c : ListCode (|(a:ℝ)| + 1) 1 m 1 := fun _ => l
  have hc (z : ℝ → ℝ) : EqOn (fun t => ind D t * listed g (fun _ => 0) c z t)
      (fun t => ind D t * g (z t - (a:ℝ) * width m / 8)) (Ico 0 1) := by
    intro t ht
    have h2 := abs_le.mp (hg1 (z t - (a:ℝ) * width m / 8))
    simp only [listed, letterTest, c, hd, hk, hf, Finset.univ_unique, Finset.sum_const,
      Finset.card_singleton, one_smul, hdec, sub_zero]
    rw [ite_eq_left (by simpa [left, right, width] using ht), min_eq_right h2.2, max_eq_right h2.1]
  have hb := weighted_bernstein (g' := fun _ => 0) h hW hg (fewBreaks_of_continuous continuous_const) c δ x hδ0 hx
  let M (w : Ω) := realization ε (τ w)
    (fun t => ind D t * g (preState ε (τ w) t - (a:ℝ) * width m / 8))
  let bad := {w | boundary ε δ x < |M w|}
  have hle : P bad ≤ P {w | boundary ε δ x <
      |realization ε (τ w) (fun t => ind D t * listed g (fun _ => 0) c (preState ε (τ w)) t)| ∧
        timeVariance (fun t => ind D t * listed g (fun _ => 0) c (preState ε (τ w)) t) ≤ δ} := by
    apply measure_mono_ae
    filter_upwards [h.interior] with w hw hbad
    refine ⟨?_, ind_variance hD hδ (fun t => listed_abs _ _ _ _ _)⟩
    rw [realization_congr hw (hc _)]
    exact hbad
  refine ⟨(toMeasurable P bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun w hω => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans hb
  · by_contra! hn
    exact hω (subset_toMeasurable P bad hn)

theorem ind_test (h : MeshLaws P ε τ) (hW : Weight (ind D)) (hD : MeasurableSet D)
    (hδ0 : 0 < δ) (hδ : volume.real (D ∩ Ico 0 1) ≤ δ) (hx : 0 < x) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 2 * exp (-x) ∧ ∀ w ∈ G,
      |realization ε (τ w) (ind D)| ≤ boundary ε δ x := by
  obtain ⟨G, h1, h2, h3⟩ := const_test h hW hD hδ0 hδ hx (g := fun _ => 1)
    (fewBreaks_of_continuous continuous_const) (by simp) 0 0
  exact ⟨G, h1, h2, fun w hw => by simpa using h3 w hw⟩

/-- All sign tests against constants |a| ≤ K at once. -/
theorem sign_tests (h : MeshLaws P ε τ) (hW : Weight (ind D)) (hD : MeasurableSet D)
    (hδ0 : 0 < δ) (hδ : volume.real (D ∩ Ico 0 1) ≤ δ) (hx : 0 < x) (m K : ℕ) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ (2*K+1) * (2 * exp (-x)) ∧ ∀ w ∈ G,
      ∀ a : ℤ, |a| ≤ K → |realization ε (τ w) (fun t => ind D t *
        if 0 < preState ε (τ w) t - (a:ℝ) * width m / 8 then 1 else 0)| ≤ boundary ε δ x := by
  choose G h1 h2 h3 using fun a : ℤ => const_test h hW hD hδ0 hδ hx (fewBreaks_sign 0)
    (by intro t; split <;> simp) m a
  let I := Finset.Icc (-(K:ℤ)) K
  refine ⟨⋂ a ∈ I, G a, MeasurableSet.biInter I.countable_toSet (fun a _ => h1 a), ?_, ?_⟩
  · rw [compl_iInter₂]
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun a _ => h2 a).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)
    simp only [I, Int.card_Icc]
    rw [show ((K:ℤ) + 1 - -(K:ℤ)).toNat = 2*K+1 by omega]
    push_cast; ring
  · intro w hw a ha
    exact h3 a w (mem_iInter₂.mp hw a (Finset.mem_Icc.mpr (abs_le.mp ha)))

/-- The boundary is small once the variance and the jump size are small. -/
theorem boundary_small (hx : 0 < x) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → boundary ε δ x ≤ κ := by
  refine ⟨κ^2/(8*x), by positivity, κ/(2*x), by positivity, fun ε he h => ?_⟩
  unfold boundary
  have h1 : √(2 * (κ^2/(8*x)) * x) = κ/2 := by
    rw [show 2 * (κ^2/(8*x)) * x = (κ/2)^2 by field_simp; ring]
    exact sqrt_sq (by positivity)
  rw [h1]
  rw [lt_div_iff₀ (by positivity)] at h
  linarith

end OracleCount
