module

public import TameBins.SparseProbSample
import Mathlib.Tactic

/-!
# The sparse law, probability: the greedy bins of the sample

P6 of the note, and the step from the first `k₀` sizes to the sum over all sizes.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Prob
open OracleCount

/-- **P6.** The greedy bins of the sample follow the law of large numbers. -/
theorem typical_fail {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)] {Y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Spread (ν n) n (Y n)) (hY : Tendsto Y atTop atTop)
    (hYn : Tendsto (fun n => Y n / n) atTop (𝓝 0)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) (k₀ : ℕ) :
    Tendsto (fun n => sampleLaw n (ν n) {Z | ¬Greedy.Typical η k₀ ((1 - ε) * Y n)
      (pts (Y n) Z ∩ Ioc 0 ((1 - ε) * Y n))}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hle⟩ := sample_le
  have h1 : Tendsto (fun n => (1 - ε) * Y n) atTop atTop := hY.const_mul_atTop (by linarith)
  have h2 := ENNReal.Tendsto.const_mul ((Greedy.gapLaw_typical hη k₀).comp h1)
    (Or.inr hC)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h, hY.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hYn.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n h3 h4 h5 h6
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  rw [div_le_iff₀ hn] at h6
  have h7 : 0 < (1 - ε) * Y n := mul_pos (by linarith) h4
  have h8 : (1 - ε) * Y n < Y n := by nlinarith
  exact hle n (ν n) (Y n) ⟨(1 - ε) * Y n, h7.le⟩ h3 h7 h8 (by change (1 - ε) * Y n ≤ _; linarith)
    fun X => ¬Greedy.Typical η k₀ ((1 - ε) * Y n) X

/-! ### Sums over all sizes -/

theorem bins_pos {X : Set ℝ} {s u : ℝ} {l : List (ℝ × ℕ)} (h : Greedy.Bins X s l u) :
    ∀ p ∈ l, 1 ≤ p.2 := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.pos
    · exact ih p hp

/-- The bins of all sizes. -/
theorem hasSum_sizeCount {l : List (ℝ × ℕ)} (h : ∀ p ∈ l, 1 ≤ p.2) :
    HasSum (fun k => (Greedy.sizeCount l (k + 1) : ℝ)) l.length := by
  induction l with
  | nil => simp [Greedy.sizeCount]
  | cons p l ih =>
    have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := h1.add (hasSum_ite_eq (p.2 - 1) (1 : ℝ))
    have h3 := h p List.mem_cons_self
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    refine h2.congr_fun fun k => ?_
    have : p.2 = k + 1 ↔ k = p.2 - 1 := by omega
    simp only [Greedy.sizeCount, List.countP_cons, decide_eq_true_eq, this]
    split_ifs <;> simp

/-- If the number of bins and of bins with at most `k₀` points are close to their limits, so are the
numbers of all sizes, in sum. -/
theorem sum_sizes {g q : ℕ → ℝ} {L γ η ε T : ℝ} {k₀ : ℕ} (hg : ∀ k, 0 ≤ g k) (hgs : HasSum g L)
    (hq : ∀ k, 0 ≤ q k) (hqs : HasSum q 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hT : 0 < T)
    (h1 : |L / T - γ| ≤ η) (h2 : ∀ k < k₀, |g k / T - γ * q k| ≤ η)
    (h3 : 1 - ε ≤ ∑ k ∈ Finset.range k₀, q k) (h4 : (2 * k₀ + 1) * η ≤ ε) :
    Summable (fun k => |g k - γ * q k * T|) ∧ ∑' k, |g k - γ * q k * T| ≤ 3 * ε * T := by
  have hs1 : Summable fun k => γ * q k * T := (hqs.summable.mul_left γ).mul_right T
  have hs : Summable fun k => |g k - γ * q k * T| := (hgs.summable.sub hs1).abs
  refine ⟨hs, ?_⟩
  have b1 : L ≤ (γ + η) * T := by
    rw [← div_le_iff₀ hT]; linarith [(abs_le.1 h1).2]
  have b2 : ∀ k < k₀, |g k - γ * q k * T| ≤ η * T := fun k hk => by
    have e : g k - γ * q k * T = (g k / T - γ * q k) * T := by field_simp
    rw [e, abs_mul, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_right (h2 k hk) hT.le
  have tg := hgs.summable.sum_add_tsum_nat_add k₀
  have tq := hqs.summable.sum_add_tsum_nat_add k₀
  rw [hgs.tsum_eq] at tg
  rw [hqs.tsum_eq] at tq
  have sg := (summable_nat_add_iff k₀).2 hgs.summable
  have sq := (summable_nat_add_iff k₀).2 hqs.summable
  have head : ∑ k ∈ Finset.range k₀, |g k - γ * q k * T| ≤ k₀ * (η * T) := by
    refine (Finset.sum_le_sum fun k hk => b2 k (Finset.mem_range.1 hk)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have low : γ * T * ∑ k ∈ Finset.range k₀, q k - k₀ * (η * T) ≤ ∑ k ∈ Finset.range k₀, g k := by
    have e : γ * T * ∑ k ∈ Finset.range k₀, q k - k₀ * (η * T) =
        ∑ k ∈ Finset.range k₀, (γ * q k * T - η * T) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine Finset.sum_le_sum fun k hk => ?_
    linarith [(abs_le.1 (b2 k (Finset.mem_range.1 hk))).1]
  have tail : ∑' k, |g (k + k₀) - γ * q (k + k₀) * T| ≤
      ∑' k, g (k + k₀) + γ * T * ∑' k, q (k + k₀) := by
    rw [← tsum_mul_left, ← sg.tsum_add (sq.mul_left _)]
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff k₀).2 hs)
      (sg.add (sq.mul_left _))
    have := hg (k + k₀)
    have : 0 ≤ γ * T * q (k + k₀) := mul_nonneg (by positivity) (hq _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [← hs.sum_add_tsum_nat_add k₀]
  set Q := ∑ k ∈ Finset.range k₀, q k
  have e1 : ∑' k, q (k + k₀) = 1 - Q := by linarith
  rw [e1] at tail
  have c1 : γ * T * (1 - Q) ≤ ε * T := by
    have h5 : 0 ≤ 1 - Q := by rw [← e1]; exact tsum_nonneg fun k => hq _
    calc γ * T * (1 - Q) ≤ 1 * T * ε := by gcongr; linarith
      _ = _ := by ring
  have c2 : (2 * k₀ + 1) * η * T ≤ ε * T := mul_le_mul_of_nonneg_right h4 hT.le
  nlinarith

end TameBins.Sparse.Prob
