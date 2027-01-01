import Survey.FixedBins

/-! The bound of `Survey.hindsight_gain` for f = ½ + x and two bins, and the axioms. The best cut is ½, the heights are ¾
and 5/4, and hindsight gains at most 2/n. Run with `lake env lean oracle/lean/Survey/FixedBinsCheck.lean`. -/

open MeasureTheory Set Survey OracleCount.FactorFour.FixedLink

theorem line_average {a b : ℝ} (h : a < b) : Survey.average line (a, b) = 1/2 + (a+b)/2 := by
  have h1 : b - a ≠ 0 := by linarith
  unfold Survey.average line
  rw [intervalIntegral.integral_add (by simp) (by simp), integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

/-- For ½ + x a bin of width w costs w³/12. -/
theorem line_loss_sum {B : Bins} (hB : IsPartition B) : loss line (histOf line B) = ∑ e ∈ B, (e.2-e.1)^3/12 := by
  rw [histOf_loss, stepLoss_sum (by unfold line; fun_prop) (isPartition_iff.mp hB)]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := line_average (hB.proper e he).2.1
  rw [show mean line e = Survey.average line (e.1, e.2) from rfl, h]
  have e1 : ∀ x : ℝ, (1/2 + (e.1+e.2)/2 - line x)^2 = (x - (e.1+e.2)/2)^2 := fun x => by unfold line; ring
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x^2), integral_pow]
  norm_num; ring

theorem halves : IsPartition {((0:ℝ), (1/2:ℝ)), ((1/2:ℝ), (1:ℝ))} := by
  refine ⟨by simp; norm_num, fun x hx => ?_⟩
  rcases lt_or_ge x (1/2) with h | h
  · refine ⟨(0, 1/2), ⟨by simp, hx.1, h⟩, ?_⟩
    rintro y ⟨hy, h1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact absurd h1.1 (not_le.mpr h)
  · refine ⟨(1/2, 1), ⟨by simp, h, hx.2⟩, ?_⟩
    rintro y ⟨hy, h1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact absurd h1.2 (not_lt.mpr h)
    · rfl

theorem halves_best : BestFor line 2 {((0:ℝ), (1/2:ℝ)), ((1/2:ℝ), (1:ℝ))} := by
  refine ⟨⟨halves, Finset.card_le_two⟩, fun D hD => ?_⟩
  have hne : ((0:ℝ), (1/2:ℝ)) ≠ (1/2, 1) := by simp
  rw [line_loss_sum halves, line_loss_sum hD.1, Finset.sum_pair hne, ← Finset.sum_div]
  have h1 : ∑ e ∈ D, (e.2 - e.1) = 1 := by
    have h := ((isPartition_iff.mp hD.1).integrate (fun i : Fin 0 => (0:ℝ)) (fun _ _ => 1)
      fun _ => continuous_const).2
    simpa using h.symm
  have h3 := pow_sum_div_card_le_sum_pow (s := D) (f := fun e => e.2 - e.1)
    (fun e he => by linarith [(hD.1.proper e he).2.1]) 2
  have hc : 0 < D.card := by
    obtain ⟨e, ⟨he, -⟩, -⟩ := hD.1.cover 0 (by simp)
    exact Finset.card_pos.mpr ⟨e, he⟩
  have hc' : (0:ℝ) < D.card := by exact_mod_cast hc
  have hc2 : (D.card:ℝ) ≤ 2 := by exact_mod_cast hD.2
  rw [h1, one_pow, div_le_iff₀ (by positivity)] at h3
  norm_num at h3 ⊢
  have h4 : 0 ≤ ∑ e ∈ D, (e.2 - e.1)^3 := Finset.sum_nonneg fun e he => by
    have := (hD.1.proper e he).2.1
    have : 0 ≤ e.2 - e.1 := by linarith
    positivity
  have h5 : (D.card:ℝ)^2 ≤ 4 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h5 h4]

example {n : ℕ} (hn : 0 < n) : ∫ X : Sample n, best (atMost 2) line X ∂samples line n ≤ 1/48 + 2/n := by
  have h := (hindsight_gain line_density hn halves_best).2
  have hne : ((0:ℝ), (1/2:ℝ)) ≠ (1/2, 1) := by simp
  rw [line_loss_sum halves, Finset.sum_pair hne, Finset.sum_pair hne, line_average (by norm_num),
    line_average (by norm_num)] at h
  norm_num at h ⊢
  linarith

#print axioms best_cuts
#print axioms hindsight_gain
