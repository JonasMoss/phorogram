module

public import TwoNormal.TieLaw
public import TwoNormal.HalfBinom
import Mathlib.Tactic

/-!
# The two costs are rarely equal

`Ties.noTie`: given the data in the zone, the number to the left is binomial with chance 1/2, and a
tie leaves only about `√(γm)` values for it. Each has a probability of the order `1/√m`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
namespace Ties
open OracleCount (iidLaw inside)
open FreeCuts (below)

/-- A bound for all probabilities of a fair coin. -/
theorem half_max {N : ℕ} (hN : 2 ≤ N) (a : ℕ) :
    (N.choose a : ℝ) * ((1 / 2) ^ a * (1 - 1 / 2) ^ (N - a)) ≤ 3 / √N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rcases lt_or_ge N a with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]; positivity
  have hp {b : ℕ} (hb : b ≤ N) : ((1 : ℝ) / 2) ^ b * (1 - 1 / 2) ^ (N - b) = (1 / 2) ^ N := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hb]
  have hj : 0 < N / 2 := by omega
  have hi : 0 < N - N / 2 := by omega
  have hb := binom_max hi hj (q := 1 / 2) (by norm_num) (by norm_num)
  rw [Nat.sub_add_cancel (by omega : N / 2 ≤ N), hp (by omega)] at hb
  rw [hp h]
  have h1 : (N.choose a : ℝ) ≤ N.choose (N / 2) := by exact_mod_cast Nat.choose_le_middle a N
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (hb.trans ?_)
  have e : (3 : ℝ) / √N = √(9 / N) := by
    rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  have c1 : (N : ℝ) ≤ 3 * (N / 2 : ℕ) := by exact_mod_cast (by omega : N ≤ 3 * (N / 2))
  have c2 : (N : ℝ) ≤ 3 * (N - N / 2 : ℕ) := by exact_mod_cast (by omega : N ≤ 3 * (N - N / 2))
  have c3 : ((N - N / 2 : ℕ) : ℝ) + (N / 2 : ℕ) = N := by
    exact_mod_cast Nat.sub_add_cancel (by omega : N / 2 ≤ N)
  have c4 : (0 : ℝ) < (N / 2 : ℕ) := by exact_mod_cast hj
  have c5 : (0 : ℝ) < (N - N / 2 : ℕ) := by exact_mod_cast hi
  rw [c3, div_le_div_iff₀ (by positivity) hN']
  nlinarith [mul_le_mul c1 c2 hN'.le (by positivity)]

/-- A set of numbers of a small spread is small. -/
theorem card_spread {s : Finset ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → (b : ℝ) - a ≤ L) : (s.card : ℝ) ≤ L + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  have h1 := h _ (s.min'_mem hs) _ (s.max'_mem hs) (s.min'_le_max' hs)
  have h2 : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) := fun a ha =>
    Finset.mem_Icc.2 ⟨s.min'_le a ha, s.le_max' a ha⟩
  have h3 := Finset.card_le_card h2
  rw [Nat.card_Icc] at h3
  have h4 : s.card + s.min' hs ≤ s.max' hs + 1 := by
    have := s.min'_le_max' hs; omega
  have h5 : (s.card : ℝ) + s.min' hs ≤ s.max' hs + 1 := by exact_mod_cast h4
  linarith

/-- The numbers whose squared distance from `c` is nearly known. -/
theorem card_window {s : Finset ℕ} {c x g : ℝ} (hg : 0 ≤ g)
    (h : ∀ a ∈ s, |4 * ((a : ℝ) - c) ^ 2 - x| ≤ g) : (s.card : ℝ) ≤ 2 * (√g + 1) := by
  classical
  have key (P : ℕ → Prop) [DecidablePred P] (hP : ∀ a b, P a → P b → a ≤ b →
      ((b : ℝ) - a) ^ 2 ≤ |((b : ℝ) - c) ^ 2 - (a - c) ^ 2|) : ((s.filter P).card : ℝ) ≤ √g + 1 := by
    refine card_spread (Real.sqrt_nonneg _) fun a ha b hb hab => ?_
    rw [Finset.mem_filter] at ha hb
    refine Real.le_sqrt_of_sq_le ((hP a b ha.2 hb.2 hab).trans ?_)
    have h1 := abs_le.1 (h a ha.1)
    have h2 := abs_le.1 (h b hb.1)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have k1 := key (fun a => c ≤ a) fun a b ha hb hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  have k2 := key (fun a => ¬ c ≤ a) fun a b ha hb hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have ha := not_le.1 ha
    have hb := not_le.1 hb
    refine le_trans ?_ (neg_le_abs _)
    nlinarith
  have e : ((s.filter fun a : ℕ => c ≤ a).card : ℝ) + (s.filter fun a : ℕ => ¬ c ≤ a).card =
      s.card := by exact_mod_cast Finset.card_filter_add_card_filter_not _
  linarith

open Classical in
/-- **A tie is rare** if at least half of the data are outside of the zone. -/
theorem coin_window {N m : ℕ} (hm : 4 ≤ m) (hN : (m : ℝ) / 2 ≤ N) {c x γ : ℝ} (hγ : 0 ≤ γ) :
    binMean (1 / 2) N (fun a => if |4 * (((a : ℝ) - c) / √m) ^ 2 - x| ≤ γ then (1 : ℝ) else 0) ≤
      12 * √γ + 12 / √m := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hs := Real.sqrt_pos.2 hm0
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by linarith
  rw [binMean_sum]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  set s := (Finset.range (N + 1)).filter fun a : ℕ => |4 * (((a : ℝ) - c) / √m) ^ 2 - x| ≤ γ
  have h1 : (s.card : ℝ) ≤ 2 * (√(γ * m) + 1) := by
    refine card_window (c := c) (x := x * m) (by positivity) fun a ha => ?_
    have h2 := (Finset.mem_filter.1 ha).2
    have e : 4 * ((a : ℝ) - c) ^ 2 - x * m = (4 * (((a : ℝ) - c) / √m) ^ 2 - x) * m := by
      rw [div_pow, Real.sq_sqrt hm0.le]; field_simp
    rw [e, abs_mul, abs_of_pos hm0]
    exact mul_le_mul_of_nonneg_right h2 hm0.le
  have h3 : (3 : ℝ) / √N ≤ 6 / √m := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hN0) hs]
    have : √(m : ℝ) ≤ 2 * √N := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  calc _ ≤ ∑ _a ∈ s, 6 / √(m : ℝ) := Finset.sum_le_sum fun a _ => (half_max hN2 a).trans h3
    _ = s.card * (6 / √m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (√(γ * m) + 1) * (6 / √m) := by gcongr
    _ = _ := by rw [Real.sqrt_mul hγ]; field_simp; ring

/-- The bound for one sample size. -/
theorem tie_le {n m : ℕ} {p γ : ℝ} (h : Zoned n p) (hm : 4 ≤ m) (hγ : 0 ≤ γ) :
    (iidLaw (flatLaw n p) m).real {Y | |4 * tilt n p Y ^ 2 - relief n p Y| ≤ γ} ≤
      12 * √γ + 12 / √m + 4 * reach n p := by
  classical
  have := zoneLaw_prob h
  have h1 := h.reach_pos
  have h2 := h.half
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set D := 12 * √γ + 12 / √(m : ℝ)
  have hD : 0 ≤ D := by positivity
  let c : ℝ := m * (1 / 2 - reach n p)
  let Ψ (a _ : ℕ) (x : ℝ) : ℝ := if |4 * (((a : ℝ) - c) / √m) ^ 2 - x| ≤ γ then 1 else 0
  have mΨ (a k : ℕ) : Measurable (Ψ a k) := Measurable.ite
    (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  have b0 (a k x) : 0 ≤ Ψ a k x := by simp only [Ψ]; split_ifs <;> simp
  have b1 (a k x) : Ψ a k x ≤ 1 := by simp only [Ψ]; split_ifs <;> simp
  have law := zone_law h mΨ (B := 1) (fun a k x => by rw [abs_of_nonneg (b0 a k x)]; exact b1 a k x) m
  have hc : Measurable fun Y : Fin m → ℝ => (below Y (1 / 2 - reach n p) : ℝ) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (measurable_below_at _)
  have mS : MeasurableSet {Y : Fin m → ℝ | |4 * tilt n p Y ^ 2 - relief n p Y| ≤ γ} := by
    have ht : Measurable (tilt n p : (Fin m → ℝ) → ℝ) := (hc.sub_const _).div_const _
    have hr := measurable_relief (m := m) n p
    exact measurableSet_le (by fun_prop) measurable_const
  have e : (iidLaw (flatLaw n p) m).real {Y | |4 * tilt n p Y ^ 2 - relief n p Y| ≤ γ} =
      ∫ Y, Ψ (below Y (1 / 2 - reach n p)) (inside Y (zone n p)).card (relief n p Y)
        ∂iidLaw (flatLaw n p) m := by
    rw [← integral_indicator_one mS]
    exact integral_congr_ae (.of_forall fun Y => by simp [indicator, Ψ, tilt, c])
  rw [e, law]
  have hF : ∀ k ≤ m, ∫ z, binMean (1 / 2) (m - k) (fun a => Ψ a k (relief n 1 z))
      ∂iidLaw (zoneLaw n) k ≤ D + (2 / m : ℝ) • (k : ℝ) := fun k hk => by
    have hb (z : Fin k → ℝ) : binMean (1 / 2) (m - k) (fun a => Ψ a k (relief n 1 z)) ≤
        D + (2 / m : ℝ) • (k : ℝ) := by
      rw [smul_eq_mul, div_mul_eq_mul_div]
      rcases le_or_gt ((k : ℝ)) (m / 2) with h3 | h3
      · have h4 := coin_window (N := m - k) (c := c) (x := relief n 1 z) hm
          (by rw [Nat.cast_sub hk]; linarith) hγ
        have h5 : 0 ≤ 2 * (k : ℝ) / m := by positivity
        exact h4.trans (by linarith)
      · have h4 := binMean_mono (q := 1 / 2) (by norm_num) (by norm_num) (m - k)
          (g := fun _ => (1 : ℝ)) fun a _ => b1 a k (relief n 1 z)
        rw [binMean_const] at h4
        have h5 : 1 ≤ 2 * (k : ℝ) / m := by rw [le_div_iff₀ hm0]; linarith
        linarith
    have h0 (z : Fin k → ℝ) : 0 ≤ binMean (1 / 2) (m - k) (fun a => Ψ a k (relief n 1 z)) := by
      have h4 := binMean_mono (q := 1 / 2) (by norm_num) (by norm_num) (m - k)
        (f := fun _ => (0 : ℝ)) fun a _ => b0 a k (relief n 1 z)
      rwa [binMean_const] at h4
    have h6 := norm_integral_le_of_norm_le_const (μ := iidLaw (zoneLaw n) k)
      (.of_forall fun z => (Real.norm_of_nonneg (h0 z)).trans_le (hb z))
    rw [probReal_univ, mul_one] at h6
    exact (le_abs_self _).trans h6
  refine (binMean_mono (by linarith) (by linarith) m hF).trans_eq ?_
  rw [binMean_add, binMean_const, binMean_smul, bin_mean, smul_eq_mul]
  field_simp; ring

/-- The number of data in a flat interval is large. -/
theorem size_large {p : ℝ} (hp : 0 < p) (A : ℝ) (M : ℝ) : ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, |(m : ℝ) - n * p| ≤ A * √n → M ≤ m := by
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := h1.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-A) (h1.atTop_mul_const hp))
  filter_upwards [h2.eventually_ge_atTop M] with n h3 m hm
  have h4 := (abs_le.1 hm).1
  have h5 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have e : √(n : ℝ) * (√n * p + -A) = n * p - A * √n := by linear_combination p * h5
  rw [e] at h3; linarith

/-- **The two costs are rarely equal.** -/
theorem noTie : NoTie := by
  intro p A η hp hp1 hη
  refine ⟨(η / 36) ^ 2, by positivity, ?_⟩
  filter_upwards [zoned_eventually hp hp1, size_large hp A (max 4 ((36 / η) ^ 2)),
    (reach_tendsto p).eventually (ge_mem_nhds (show 0 < η / 12 by positivity))] with n h1 h2 h3 m hm
  have h4 := h2 m hm
  have h5 : 4 ≤ m := by exact_mod_cast (le_max_left _ _).trans h4
  have h6 : 36 / η ≤ √m := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans h4)
  have h7 : 12 / √(m : ℝ) ≤ η / 3 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < m)))]
    calc (12 : ℝ) = η / 3 * (36 / η) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  refine (tie_le h1 h5 (by positivity)).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  linarith

end Ties
end TwoNormal
