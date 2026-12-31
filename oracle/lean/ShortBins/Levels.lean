import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # A bound for all numbers of bins from few variances

Let G k grow with k, with means q k ≥ a₀ > 0. Group the k by the size of the mean, with a factor
3/2 from one level to the next. The largest k of each level controls the others. -/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OracleCount.ShortBins

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem levels {S : Finset ℕ} {G : ℕ → Ω → ℝ} {q : ℕ → ℝ} {a₀ σ b : ℝ} {I : ℕ} (ha : 0 < a₀)
    (hb : 0 ≤ b) (hm : ∀ k ∈ S, ∀ j ∈ S, k ≤ j → ∀ x, G k x ≤ G j x + σ)
    (hL : ∀ k ∈ S, MemLp (G k) 2 μ) (hq : ∀ k ∈ S, ∫ x, G k x ∂μ = q k)
    (hq0 : ∀ k ∈ S, a₀ ≤ q k) (hq1 : ∀ k ∈ S, q k ≤ a₀*(3/2)^I)
    (hV : ∀ k ∈ S, variance (G k) μ ≤ b*q k) :
    ∃ W : Ω → ℝ, (∀ x, 0 ≤ W x) ∧ Integrable W μ ∧ ∫ x, W x ∂μ ≤ (I+1)*b ∧
      ∀ k ∈ S, ∀ x, G k x ≤ 7/4*q k + 3/2*W x + σ := by
  classical
  let T (i : ℕ) : Finset ℕ := S.filter fun k => q k ≤ a₀*(3/2)^i
  let D (i : ℕ) (x : Ω) : ℝ := if h : (T i).Nonempty then
    (G ((T i).max' h) x - q ((T i).max' h))^2/q ((T i).max' h) else 0
  have hTS {i k} (h : k ∈ T i) : k ∈ S := (mem_filter.mp h).1
  have hD0 (i x) : 0 ≤ D i x := by
    simp only [D]; split_ifs with h
    · exact div_nonneg (sq_nonneg _) (ha.le.trans (hq0 _ (hTS (max'_mem _ h))))
    · exact le_rfl
  have hDi (i) : Integrable (D i) μ ∧ ∫ x, D i x ∂μ ≤ b := by
    by_cases h : (T i).Nonempty
    · have hs := hTS (max'_mem _ h)
      set j := (T i).max' h
      have e : D i = fun x => (G j x - q j)^2/q j := by funext x; simp only [D, h, dite_true]; rfl
      have h1 : Integrable (fun x => (G j x - q j)^2) μ := ((hL j hs).sub (memLp_const _)).integrable_sq
      rw [e]
      refine ⟨h1.div_const _, ?_⟩
      have h2 : ∫ x, (G j x - q j)^2 ∂μ = variance (G j) μ := by
        rw [variance_eq_integral (hL j hs).aestronglyMeasurable.aemeasurable, hq j hs]
      rw [integral_div, h2, div_le_iff₀ (ha.trans_le (hq0 j hs))]
      exact hV j hs
    · have e : D i = fun _ => 0 := by funext x; simp only [D, h, dite_false]
      rw [e]; exact ⟨integrable_const _, by simpa using hb⟩
  refine ⟨fun x => ∑ i ∈ range (I+1), D i x, fun x => sum_nonneg fun i _ => hD0 i x,
    integrable_finsetSum _ fun i _ => (hDi i).1, ?_, fun k hk x => ?_⟩
  · rw [integral_finsetSum _ fun i _ => (hDi i).1]
    refine (sum_le_card_nsmul _ _ b fun i _ => (hDi i).2).trans_eq ?_
    rw [card_range, nsmul_eq_mul]; push_cast; ring
  · have hex : ∃ i, q k ≤ a₀*(3/2)^i := ⟨I, hq1 k hk⟩
    let i := Nat.find hex
    have hi : q k ≤ a₀*(3/2)^i := Nat.find_spec hex
    have hiI : i ≤ I := Nat.find_min' hex (hq1 k hk)
    have hkT : k ∈ T i := mem_filter.mpr ⟨hk, hi⟩
    have hne : (T i).Nonempty := ⟨k, hkT⟩
    have hjT := max'_mem _ hne
    have e : D i x = (G ((T i).max' hne) x - q ((T i).max' hne))^2/q ((T i).max' hne) := by
      simp only [D, hne, dite_true]
    have hkj := le_max' _ k hkT
    set j := (T i).max' hne
    have h1 : q j ≤ 3/2*q k := by
      have h2 := (mem_filter.mp hjT).2
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0] at h2
        have := hq0 k hk
        simp only [pow_zero, mul_one] at h2; linarith
      · have h3 := Nat.find_min hex (show i-1 < i by omega)
        push Not at h3
        have h4 : a₀*(3/2:ℝ)^i = 3/2*(a₀*(3/2)^(i-1)) := by
          rw [show i = i-1+1 by omega, pow_succ, Nat.add_sub_cancel]; ring
        rw [h4] at h2; linarith
    have h2 := hm k hk j (hTS hjT) hkj x
    have hj0 : 0 < q j := ha.trans_le (hq0 j (hTS hjT))
    have h3 : G j x - q j ≤ 1/6*q j + 3/2*D i x := by
      rw [e]
      have : (G j x - q j)*q j ≤ 1/6*q j^2 + 3/2*(G j x - q j)^2 := by
        nlinarith [sq_nonneg (q j - 3*(G j x - q j))]
      have e2 : 1/6*q j + 3/2*((G j x - q j)^2/q j) = (1/6*q j^2 + 3/2*(G j x - q j)^2)/q j := by
        field_simp
      rw [e2, le_div_iff₀ hj0]; exact this
    have h4 : D i x ≤ ∑ i ∈ range (I+1), D i x :=
      single_le_sum (f := fun i => D i x) (fun i _ => hD0 i x) (mem_range.mpr (by omega))
    linarith

end OracleCount.ShortBins
