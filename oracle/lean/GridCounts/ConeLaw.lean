module

public import GridCounts.ConeWalk
public import GridCounts.ConePoisson

/-!
# Poisson walks with varying means

The walk hypotheses for the sample side of oracle/notes/ratio-one-general.md,
§3, Lemma 1, in units of the standard deviation of a typical cell. The
variance per step lies in [1/B, B]. The mesh c is the size of one count.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem poisson_variance (r : ℝ≥0) (c : ℝ) :
    Integrable (fun n : ℕ => (c*((n:ℝ)-r))^2) (poissonMeasure r) ∧
      (∫ n, (c*((n:ℝ)-r))^2 ∂poissonMeasure r) = (r:ℝ)*c^2 := by
  have hn : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) ∧
      (∫ n, (n:ℝ) ∂poissonMeasure r) = r := by
    simpa using poisson_shift r (fun _ => 1) (integrable_const 1)
  let F := fun n : ℕ => (n:ℝ)-r
  have hF : Integrable F (poissonMeasure r) := hn.1.sub (integrable_const _)
  have hshift : (fun n => F (n+1)) = fun n => F n + 1 := by
    funext n
    simp [F]
    ring
  have hFi : Integrable (fun n => F (n+1)) (poissonMeasure r) := by
    rw [hshift]
    exact hF.add (integrable_const _)
  have hzero : (∫ n, F n ∂poissonMeasure r) = 0 := by
    unfold F
    rw [integral_sub hn.1 (integrable_const _), hn.2]
    simp
  obtain ⟨hm, he⟩ := poisson_shift r F hFi
  have hid : (fun n : ℕ => (c*((n:ℝ)-r))^2) =
      fun n : ℕ => c^2 * ((n:ℝ)*F n - (r:ℝ)*F n) := by
    funext n
    unfold F
    ring
  rw [hid]
  refine ⟨(hm.sub (hF.const_mul (r:ℝ))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hm (hF.const_mul (r:ℝ)),
    integral_const_mul, hzero, he, hshift, integral_add hF (integrable_const _), hzero]
  simp [mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Second moment in the units of the walk. -/
theorem poisson_square_of_law {r : ℝ≥0} {M : Ω → ℕ}
    (hM : HasLaw M (poissonMeasure r) μ) (c : ℝ) :
    Integrable (fun ω => (c*((M ω:ℝ)-r))^2) μ ∧
      (∫ ω, (c*((M ω:ℝ)-r))^2 ∂μ) = (r:ℝ)*c^2 := by
  obtain ⟨hi, he⟩ := poisson_variance r c
  rw [← hM.map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    hM.aemeasurable] at hi
  rw [← hM.map_eq, integral_map hM.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at he
  exact ⟨hi, he⟩


/-- A single constant covers every independent-increment Poisson walk of
the given variance ratio. The means need not agree between cells. -/
theorem poisson_walk_inputs (B : ℝ) (hB : 1 ≤ B) :
    ∃ K : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
      {N : ℕ} {c : ℝ}, 0 < c → c ≤ 1 →
      (∀ j, Measurable (step X j)) → iIndepFun (step X) μ →
      (∀ a b, a < b → b ≤ N → ∃ (M : Ω → ℕ) (r : ℝ≥0),
        HasLaw M (poissonMeasure r) μ ∧
        (∀ ω, X b ω - X a ω = c*((M ω:ℝ)-r)) ∧
        ((b-a : ℕ) : ℝ)/B ≤ (r:ℝ)*c^2 ∧ (r:ℝ)*c^2 ≤ B*((b-a : ℕ) : ℝ)) →
      WalkInputs μ X N K c := by
  obtain ⟨C, hC, hsmall⟩ := poisson_small_ball
  let K := 1+B+C*√B
  have hBp : 0 < B := by linarith
  have hCp : 0 < C := by linarith
  have hK : 1+B ≤ K := by unfold K; exact le_add_of_nonneg_right (by positivity)
  refine ⟨K, ?_⟩
  intro Ω _ μ X N c hc hc1 hm hi hw
  have single (j : ℕ) (hj : j < N) : ∃ (M : Ω → ℕ) (r : ℝ≥0),
      HasLaw M (poissonMeasure r) μ ∧ step X j = (fun ω => c*((M ω:ℝ)-r)) ∧
      (r:ℝ)*c^2 ≤ B := by
    obtain ⟨M, r, hM, he, _, hu⟩ := hw j (j+1) (by omega) hj
    exact ⟨M, r, hM, funext he, by simpa using hu⟩
  refine ⟨by linarith, ⟨hc.le,hc1⟩, hm, hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨M, r, hM, he, _⟩ := single j hj
    rw [he]
    exact (poisson_centered hM c).1
  · intro j hj
    obtain ⟨M, r, hM, he, _⟩ := single j hj
    rw [he]
    exact (poisson_centered hM c).2
  · intro j hj D hD y hy
    obtain ⟨M, r, hM, he, hu⟩ := single j hj
    rcases hD with rfl|rfl
    · rw [he]
      exact poisson_overshoot_of_law hM y c K hy (by rwa [abs_of_pos hc]) (by linarith)
    · have he' : -step X j = (fun ω => -c*((M ω:ℝ)-r)) := by
        rw [he]
        funext ω
        simp
      rw [he']
      exact poisson_overshoot_of_law hM y (-c) K hy (by rwa [abs_neg, abs_of_pos hc])
        (by rw [neg_sq]; linarith)
  · intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    obtain ⟨M, r, hM, he, _, hu⟩ := hw a b hlt hb
    obtain ⟨hint, hsq⟩ := poisson_square_of_law hM c
    simp only [he]
    exact ⟨hint, hsq.le.trans (hu.trans
      (mul_le_mul_of_nonneg_right (by nlinarith : B ≤ K^2) (by positivity)))⟩
  · intro a b hab hb u t ht
    obtain ⟨M, r, hM, he, hl, _⟩ := hw a b hab hb
    have hd : 0 < b-a := by omega
    have hr : 0 < (r:ℝ) := pos_of_mul_pos_left
      ((show (0:ℝ) < ((b-a : ℕ) : ℝ)/B by positivity).trans_le hl) (sq_nonneg c)
    have hs := hsmall hM hr c u t (abs_pos.mpr hc.ne') ht
    rw [abs_of_pos hc] at hs
    simp only [he]
    apply hs.trans
    have hd' : √((b-a : ℕ) : ℝ) ≤ √B * (c * √(r:ℝ)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity), mul_pow, mul_pow, sq_sqrt hr.le, sq_sqrt hBp.le]
      linarith [(div_le_iff₀ hBp).mp hl]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C * (t+c) * (√B * (c * √(r:ℝ))) := mul_le_mul_of_nonneg_left hd' (by positivity)
      _ = C * √B * (t+c) * (c * √(r:ℝ)) := by ring
      _ ≤ _ := by
        have h : C * √B ≤ K := le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
          (by positivity)

end OracleCount.GridCone
