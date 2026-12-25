module

public import FreeCuts.ChanceMean

/-!
# The probability half of the notched density

Lemma 4 of `oracle/notes/notched-density.md`.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

/-- Outside the exceptional event `B` the sample lies in at most as many of the events `parts` as
there are meetings, and in none of them if an end is not good. -/
theorem sum_parts_le {n : ℕ} {α β τ s₀ δ : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (hn : 0 < n) (h0 : 0 < s₀) (hδ : 5 * δ = s₀) (hτ : s₀ ≤ τ) (hq : 4 * s₀ ≤ β - α)
    (ha : 0 < α → s₀ ≤ α) (hb : β < 1 → s₀ ≤ 1 - β) {B : Set (Fin n → ℝ)}
    (hc : ∀ U ∉ B, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |cnt U s t - n * (t - s)| ≤ δ * n)
    (U : Fin n → ℝ) :
    ∑ p ∈ partIdx n, (parts α β p.1 p.2.1 p.2.2).indicator (fun _ => (1 : ENNReal)) U ≤
      (if Good τ U α ∧ Good τ U β then (meetings U α β : ENNReal) else 0) +
        B.indicator (fun _ => (n : ENNReal)) U := by
  have e : ∑ p ∈ partIdx n, (parts α β p.1 p.2.1 p.2.2).indicator (fun _ => (1 : ENNReal)) U =
      ((partIdx n).filter fun p => U ∈ parts α β p.1 p.2.1 p.2.2).card := by
    simp [indicator_apply]
  have hM := card_parts_le hαβ U
  rw [e]
  by_cases hB : U ∈ B
  · rw [indicator_of_mem hB]
    exact le_add_left (by exact_mod_cast hM.trans (meetings_le U α β))
  · rcases ((partIdx n).filter fun p => U ∈ parts α β p.1 p.2.1 p.2.2).eq_empty_or_nonempty
      with h | ⟨p, hp⟩
    · rw [h]; simp
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨a1, a2, a3⟩, -⟩ := mem_partIdx.mp h1
      rw [ite_eq_left (parts_good hα hαβ hβ hn h0 hδ hτ hq ha hb (hc U hB) a2.1 a2.2 a3.1 a3.2
        a1 h2)]
      exact le_add_right (by exact_mod_cast hM)

/-- **Meetings with good ends (Lemma 4).** Take `n` independent uniform observations. For every
interval `[α,β]` and every tolerance `τ`, the mean number of free places in `(α,β)`, counted only
if the empirical law is good at both ends, is at least `c √(n(β-α))` for large `n`. The constant
`c` does not depend on the interval or on `τ`. -/
theorem good_meetings : ∃ c : ℝ, 0 < c ∧ ∀ α β τ : ℝ, 0 ≤ α → α < β → β ≤ 1 → 0 < τ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ENNReal.ofReal (c * √(n * (β - α))) ≤
      ∫⁻ U, (if Good τ U α ∧ Good τ U β then (meetings U α β : ENNReal) else 0) ∂(unif n) := by
  obtain ⟨c, hc, hw⟩ := sum_weight
  refine ⟨c / 1250, by positivity, fun α β τ hα hαβ hβ hτ => ?_⟩
  have hq : 0 < β - α := sub_pos.mpr hαβ
  obtain ⟨s₀, h0, h1, h2, h3, h4⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ τ ∧ 4 * s₀ ≤ β - α ∧
      (0 < α → s₀ ≤ α) ∧ (β < 1 → s₀ ≤ 1 - β) := by
    refine ⟨min τ (min ((β - α) / 4) (min (if 0 < α then α else 1) (if β < 1 then 1 - β else 1))),
      ?_, min_le_left _ _, ?_, fun h => ?_, fun h => ?_⟩
    · refine lt_min hτ (lt_min (by positivity) (lt_min ?_ ?_)) <;> split_ifs <;> linarith
    · have := (min_le_right τ _).trans (min_le_left ((β - α) / 4)
        (min (if 0 < α then α else 1) (if β < 1 then 1 - β else 1)))
      linarith
    · refine ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans ?_
      rw [ite_eq_left h]
    · refine ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans ?_
      rw [ite_eq_left h]
  obtain ⟨C, hC, hB⟩ := cnt_close (δ := s₀ / 5) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 16 ((1250 * C / c) ^ 2) / (β - α))
  refine ⟨n₀, fun n hn => ?_⟩
  have hnm : max 16 ((1250 * C / c) ^ 2) < n * (β - α) := by
    rw [← div_lt_iff₀ hq]; exact hn₀.trans_le (by exact_mod_cast hn)
  have h16 : 16 ≤ n * (β - α) := (le_max_left _ _).trans hnm.le
  have hroot : 1250 * C / c ≤ √(n * (β - α)) :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hnm.le)
  have hn' : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num at h16
    · exact h
  obtain ⟨B, hBm, hBC, hclose⟩ := hB n hn'
  have hW (p) (hp : p ∈ partIdx n) : 0 ≤ partWeight α β p.1 p.2.1 p.2.2 := by
    obtain ⟨⟨a1, -, -⟩, -⟩ := mem_partIdx.mp hp
    have : (p.2.1.card : ℝ) / p.1.card ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card a1) (by positivity)
    have : 0 ≤ 1 - (p.2.1.card : ℝ) / p.1.card := by linarith
    have : 0 ≤ 1 - β := by linarith
    unfold partWeight; positivity
  have key : ENNReal.ofReal (1 / 625 * ∑ p ∈ partIdx n, partWeight α β p.1 p.2.1 p.2.2) ≤
      (∫⁻ U, (if Good τ U α ∧ Good τ U β then (meetings U α β : ENNReal) else 0) ∂(unif n)) +
        ENNReal.ofReal C := by
    calc _ = ∑ p ∈ partIdx n, ENNReal.ofReal (1 / 625 * partWeight α β p.1 p.2.1 p.2.2) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p hp =>
            mul_nonneg (by norm_num) (hW p hp)]
      _ ≤ ∑ p ∈ partIdx n, unif n (parts α β p.1 p.2.1 p.2.2) := Finset.sum_le_sum fun p hp =>
          unif_parts_ge hα hαβ hβ (mem_partIdx.mp hp).1.1 (mem_partIdx.mp hp).2
      _ = ∫⁻ U, ∑ p ∈ partIdx n, (parts α β p.1 p.2.1 p.2.2).indicator
            (fun _ => (1 : ENNReal)) U ∂(unif n) := by
          rw [lintegral_finsetSum _ fun p _ =>
            measurable_const.indicator (measurableSet_parts _ _ _ _ _)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [lintegral_indicator_const (measurableSet_parts _ _ _ _ _), one_mul]
      _ ≤ ∫⁻ U, ((if Good τ U α ∧ Good τ U β then (meetings U α β : ENNReal) else 0) +
            B.indicator (fun _ => (n : ENNReal)) U) ∂(unif n) :=
          lintegral_mono fun U =>
            sum_parts_le hα hαβ hβ hn' h0 (by ring) h1 h2 h3 h4 hclose U
      _ = (∫⁻ U, (if Good τ U α ∧ Good τ U β then (meetings U α β : ENNReal) else 0)
            ∂(unif n)) + n * unif n B := by
          rw [lintegral_add_right _ (measurable_const.indicator hBm),
            lintegral_indicator_const hBm]
      _ ≤ _ := by
          gcongr
          calc (n : ENNReal) * unif n B ≤ n * ENNReal.ofReal (C / n) := by gcongr
            _ = ENNReal.ofReal C := by
              have : (n : ℝ) ≠ 0 := by positivity
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
                mul_div_cancel₀ _ this]
  refine le_trans ?_ (tsub_le_iff_right.mpr key)
  rw [← ENNReal.ofReal_sub _ hC]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 := hw n α β hα hαβ hβ h16
  rw [div_le_iff₀ hc] at hroot
  linarith

end FreeCuts
