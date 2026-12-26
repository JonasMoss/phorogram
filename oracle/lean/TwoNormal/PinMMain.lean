module

public import TwoNormal.PinMNear
import Mathlib.Tactic

/-!
# The moments of the number of crossings of the pinned interpolant

`pinMoments`: along a sequence of sizes, the first two moments of `pinNo`, divided by `√m` and `m`,
converge for all chances `p` and all `m` near `N p` to the same two numbers, and the limiting
variance is larger than `2 - π/2`. The limits along the whole sequence are not needed: the two means
over the gain near the bump are bounded numbers, so they converge along a subsequence.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw)

variable {F : ℝ → ℕ → ℕ → ℕ → ℝ → ℝ} {h G : ℝ → ℝ}

/-- The mean of the limit over the gain near the bump. -/
def bumpMean (G : ℝ → ℝ) (n : ℕ) : ℝ := ∫ Y, G (√(relief n 1 Y) / 2) ∂iidLaw (flatLaw n 1) n

theorem bumpMean_mem (S : Stat F h G) {n : ℕ} (H : Zoned n 1) : bumpMean G n ∈ Icc (-4 : ℝ) 4 := by
  have := flatLaw_prob H
  have b (Y : Fin n → ℝ) : ‖G (√(relief n 1 Y) / 2)‖ ≤ 4 := S.le _
  exact abs_le.1 (by
    simpa [bumpMean] using norm_integral_le_of_norm_le_const (μ := iidLaw (flatLaw n 1) n)
      (.of_forall b))

/-- The numbers of data near `n p` are large. -/
theorem size_large {p : ℝ} (hp : 0 < p) (A : ℝ) (M : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    |(m : ℝ) - n * p| ≤ A * √n → M ≤ m ∧ 0 < m ∧ n * p / 2 ≤ m := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := sqrt_top tendsto_id
  filter_upwards [hr.eventually_ge_atTop (2 * A / p), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * M / p)] with n h1 h2 h3 m hm
  have hn : (0 : ℝ) < n := by exact_mod_cast h2
  have hs := Real.sqrt_pos.2 hn
  have hs2 := Real.mul_self_sqrt hn.le
  rw [div_le_iff₀ hp] at h1 h3
  have h4 : A * √n ≤ n * p / 2 := by nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]
  have h5 : n * p / 2 ≤ m := by linarith [(abs_le.1 hm).1]
  have h6 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) h5
  exact ⟨by exact_mod_cast (show (M : ℝ) ≤ m by linarith), by exact_mod_cast h6, h5⟩

/-- **The mean of a statistic** is near a number that depends neither on `p` nor on `m`. -/
theorem Stat.main (S : Stat F h G) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (A : ℝ) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - n * p| ≤ A * √n →
      |∫ Y : Fin m → ℝ, F (side n p m) m (noL n p Y) (m - noL n p Y - noZ n p Y) (relief n p Y)
        ∂iidLaw (flatLaw n p) m - bumpMean G n| ≤ η := by
  obtain ⟨D, hD, M, E⟩ := S.first (ε := η / 3) (by positivity)
  have hr := reach_tendsto p
  have l1 : Tendsto (fun n => D * reach n p) atTop (𝓝 0) := by simpa using hr.const_mul D
  have l2 : Tendsto (fun n => 8 * √(2 * reach n p / (1 - 2 * reach n p)) *
      ((|A| + 1) * √(2 / p))) atTop (𝓝 0) := by
    have h1 := (hr.const_mul 2).div ((hr.const_mul 2).const_sub 1) (by simp)
    simpa using (h1.sqrt.const_mul 8).mul_const ((|A| + 1) * √(2 / p))
  filter_upwards [zoned_eventually hp hp1, size_large hp A M, eventually_ge_atTop 1,
    l1.eventually (gt_mem_nhds (show 0 < η / 3 by positivity)),
    l2.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))] with n H hs hn e1 e2 m hm
  obtain ⟨hM, hm0, hmn⟩ := hs m hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm0
  have q : (|(m : ℝ) - n * p| + √n) / √m ≤ (|A| + 1) * √(2 / p) := by
    have h1 : √(n : ℝ) ≤ √(2 / p) * √m := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]; linarith
    rw [div_le_iff₀ (Real.sqrt_pos.2 hm1), mul_assoc]
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg (n : ℝ))
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ |A| + 1 by positivity)
    linarith
  have a1 := E n m p H hM hm0
  have a2 := (S.second H hm0).trans (mul_le_mul_of_nonneg_left q (by positivity))
  have a3 := abs_sub_le (∫ Y : Fin m → ℝ, F (side n p m) m (noL n p Y)
    (m - noL n p Y - noZ n p Y) (relief n p Y) ∂iidLaw (flatLaw n p) m)
    (binMean (2 * reach n p) m (zoneMean G n)) (bumpMean G n)
  rw [← bumpMean] at a2
  linarith

/-- Both moments of `pinNo` for given `p`. -/
theorem pin_near {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - n * p| ≤ A * √n →
      |∫ Y, (pinNo n p Y : ℝ) ∂iidLaw (flatLaw n p) m - bumpMean pinFirst n * √m| ≤ η * √m ∧
      |∫ Y, (pinNo n p Y : ℝ) ^ 2 ∂iidLaw (flatLaw n p) m - bumpMean pinSecond n * m| ≤ η * m := by
  filter_upwards [zoned_eventually hp hp1, size_large hp A 0, stat_first.main hp hp1 A hη,
    stat_second.main hp hp1 A hη] with n H hs h1 h2 m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (hs m hm).2.1
  have hq := Real.sqrt_pos.2 hm0
  have e1 := pin_first H (fun _ _ => 1) m
  have e2 := pin_second H (fun _ _ => 1) m
  simp only [one_mul] at e1 e2
  have a1 := h1 m hm
  have a2 := h2 m hm
  rw [integral_div, ← e1] at a1
  rw [integral_div, ← e2] at a2
  constructor
  · rw [show ∀ u v : ℝ, u - v * √m = (u / √m - v) * √m from fun u v => by field_simp, abs_mul,
      abs_of_pos hq]
    exact mul_le_mul_of_nonneg_right a1 hq.le
  · rw [show ∀ u v : ℝ, u - v * m = (u / m - v) * m from fun u v => by field_simp, abs_mul,
      abs_of_pos hm0]
    exact mul_le_mul_of_nonneg_right a2 hm0.le

/-- A sequence along which both means converge. -/
theorem gain_subseq : ∃ (N : ℕ → ℕ) (e₁ e₂ : ℝ), StrictMono N ∧
    Tendsto (fun j => bumpMean pinFirst (N j)) atTop (𝓝 e₁) ∧
    Tendsto (fun j => bumpMean pinSecond (N j)) atTop (𝓝 e₂) := by
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 (zoned_eventually one_pos le_rfl)
  have hc : IsCompact (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z, -, σ, hσ, hz⟩ := hc.tendsto_subseq
    (x := fun j => (bumpMean pinFirst (j + n₀), bumpMean pinSecond (j + n₀))) fun j =>
      ⟨bumpMean_mem stat_first (h0 _ (by omega)), bumpMean_mem stat_second (h0 _ (by omega))⟩
  exact ⟨fun j => σ j + n₀, z.1, z.2, fun i j h => by have := hσ h; simp only; omega,
    (continuous_fst.tendsto z).comp hz, (continuous_snd.tendsto z).comp hz⟩

theorem swap_limit {x a b c η : ℝ} (hc : 0 ≤ c) (h1 : |x - a * c| ≤ η / 2 * c)
    (h2 : dist a b < η / 2) : |x - b * c| ≤ η * c := by
  have h3 := mul_le_mul_of_nonneg_right h2.le hc
  rw [Real.dist_eq, ← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc, sub_mul] at h3
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h3).trans_eq (by ring))

/-- **The moments of the number of crossings of the pinned interpolant.** -/
theorem pinMoments : PinMoments := by
  obtain ⟨N, e₁, e₂, hN, l1, l2⟩ := gain_subseq
  obtain ⟨C, -, h4⟩ := pinNo_fourth
  obtain ⟨δ, hδ, hs⟩ := pin_strict
  have ht := hN.tendsto_atTop
  refine ⟨N, e₂ - e₁ ^ 2, e₁, C, hN, ?_, fun n m p _ => measurable_pinNo n m p,
    fun p A η hp hp1 hη => ?_, fun p hp hp1 => ?_⟩
  · have := ge_of_tendsto (l2.sub (l1.pow 2)) (ht.eventually hs)
    linarith
  · have η2 : 0 < η / 2 := by positivity
    filter_upwards [ht.eventually (pin_near hp hp1 A η2), l1.eventually (Metric.ball_mem_nhds _ η2),
      l2.eventually (Metric.ball_mem_nhds _ η2)] with j h1 g1 g2 m hm
    obtain ⟨b1, b2⟩ := h1 m hm
    rw [sub_add_cancel]
    exact ⟨swap_limit (Real.sqrt_nonneg _) b1 g1, swap_limit (Nat.cast_nonneg _) b2 g2⟩
  · filter_upwards [ht.eventually (zoned_eventually hp hp1)] with j hj m
    exact h4 _ p hj m

end TwoNormal
