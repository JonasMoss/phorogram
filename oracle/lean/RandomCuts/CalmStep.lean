import RandomCuts.Bump
import RandomCuts.Cart
import Mathlib.Tactic

/-! # Greedy splitting pays the noise at the cut nearest the middle only

One bin (a,c) of length r. The path moves by at most O on it. Among the candidates let j be the one with the
largest β = p(1-p). Greedy splitting compares its choice with j. So one of two things holds: the whole bias
of the bin is at most O²/(rβ²), or the bin is cut at a place with p(1-p) ≥ β/2 and the noise rises by at most
O²/(rβ). This is step (b) of oracle/notes/why-cart-fails.md. -/
open MeasureTheory Set
noncomputable section
namespace OracleCount.RandomCuts
variable {M : ℕ} {w : ℝ → ℝ} {a c O p : ℝ} {U : Fin M → ℝ} {i j : Fin M}

theorem place_arch (h : a < c) (p : ℝ) : arch a c (place a c p) = (c-a)*(p*(1-p)) := by
  have := (sub_pos.2 h).ne'
  unfold arch place; field_simp; ring

theorem frac_pos (hp : p ∈ Ioo (0:ℝ) 1) : 0 < p*(1-p) ∧ p*(1-p) ≤ 1/4 :=
  ⟨mul_pos hp.1 (sub_pos.2 hp.2), by nlinarith [sq_nonneg (p-1/2)]⟩

/-- The noise of a cut. -/
theorem bump_osc (h : a < c) (hO : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, |w s - w t| ≤ O) (hp : p ∈ Ioo (0:ℝ) 1) :
    bump w a c (place a c p) ≤ O^2/(c-a)/(p*(1-p)) := by
  have r := sub_pos.2 h
  obtain ⟨u1, u2⟩ := place_mem h hp
  rw [bump_dev u1 u2, place_arch h, div_div]
  have e : dev w a c (place a c p) = (1-p)*(w (place a c p) - w a) + p*(w (place a c p) - w c) := by
    unfold dev place; field_simp; ring
  have h1 := abs_le.1 (hO _ ⟨u1.le, u2.le⟩ a ⟨le_rfl, h.le⟩)
  have h2 := abs_le.1 (hO _ ⟨u1.le, u2.le⟩ c ⟨h.le, le_rfl⟩)
  have q := sub_pos.2 hp.2
  have : |dev w a c (place a c p)| ≤ O := by
    rw [e, abs_le]; constructor <;> nlinarith [hp.1, mul_le_mul_of_nonneg_left h1.1 q.le, mul_le_mul_of_nonneg_left h1.2 q.le,
      mul_le_mul_of_nonneg_left h2.1 hp.1.le, mul_le_mul_of_nonneg_left h2.2 hp.1.le]
  have h3 := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  exact div_le_div_of_nonneg_right h3 (mul_pos r (frac_pos hp).1).le

/-- The bias of a bin in which the cut j does not pay. -/
theorem idle (h : a < c) (hO : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, |w s - w t| ≤ O) (hp : p ∈ Ioo (0:ℝ) 1)
    (hb : (c-a)^3*(p*(1-p))/4 ≤ 2*bump w a c (place a c p)) : (c-a)^3/12 ≤ O^2/(c-a)/(p*(1-p))^2 := by
  have b := (frac_pos hp).1
  have r := sub_pos.2 h
  have h1 := bump_osc h hO hp
  have h0 : 0 ≤ O^2/(c-a) := by positivity
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ b] at h1
  nlinarith

/-- **One round.** -/
theorem calm_step (h : a < c) (hO : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, |w s - w t| ≤ O) (hU : ∀ i, U i ∈ Ioo (0:ℝ) 1)
    (hj : ∀ i, U i*(1-U i) ≤ U j*(1-U j)) :
    ((∀ i, ¬Best w a c U i) → (c-a)^3/12 ≤ O^2/(c-a)/(U j*(1-U j))^2) ∧
    ∀ i, Best w a c U i → (c-a)^3/12 ≤ O^2/(c-a)/(U j*(1-U j))^2 ∨
      U j*(1-U j)/2 ≤ U i*(1-U i) ∧ bump w a c (place a c (U i)) ≤ O^2/(c-a)/(U j*(1-U j)) := by
  have r := pow_pos (sub_pos.2 h) 3
  have B (i) := frac_pos (hU i)
  have b0 (i) : 0 ≤ bump w a c (place a c (U i)) := bump_nonneg (place_mem h (hU i)).1 (place_mem h (hU i)).2
  constructor
  · intro hn
    refine idle h hO (hU j) ?_
    have : Nonempty (Fin M) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => after w a c (place a c (U i))
    have h1 : cost w a c ≤ after w a c (place a c (U i)) := not_lt.1 fun h => hn i ⟨h, hi⟩
    have h2 := h1.trans (hi j)
    rw [after_eq] at h2
    linarith [b0 j]
  · intro i hi
    have h1 := hi.2 j
    rw [after_eq, after_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left (hj i) r.le
    rcases le_or_gt (U j*(1-U j)/2) (U i*(1-U i)) with h3 | h3
    · exact .inr ⟨h3, by linarith [bump_osc h hO (hU j)]⟩
    · refine .inl (idle h hO (hU j) ?_)
      have h4 := mul_lt_mul_of_pos_left h3 r
      linarith [b0 i]
end OracleCount.RandomCuts
