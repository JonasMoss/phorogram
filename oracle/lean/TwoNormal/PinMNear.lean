module

public import TwoNormal.PinMInner
import Mathlib.Tactic

/-!
# The mean of a statistic of the pinned interpolant

`Stat.main`: for `m` near `n p` the mean of a statistic is near the mean of its limit `G` over the
gain near the bump. The latter mean depends neither on `m` nor on `p`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw inside)

variable {F : ℝ → ℕ → ℕ → ℕ → ℝ → ℝ} {h G : ℝ → ℝ} {n m : ℕ} {p : ℝ}

/-- **The limit is uniform.** -/
theorem Stat.near (S : Stat F h G) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m, M ≤ m →
    ∀ k ≤ m, ∀ d x : ℝ, (k : ℝ) / m ≤ δ → |shift d m k| ≤ δ → x ∈ Icc (0 : ℝ) 1 →
      |given F d m k x - G (√x / 2)| ≤ ε := by
  by_contra! H
  have pos (i : ℕ) : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  choose m hm k hk d x hk0 hd hx hF using fun i : ℕ => H (1 / ((i : ℝ) + 1)) (pos i) (i + 1)
  obtain ⟨y, -, σ, hσ, hy⟩ := isCompact_Icc.tendsto_subseq hx
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hmt : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hm i)) tendsto_id
  have l1 : Tendsto (fun i => (k i : ℝ) / m i) atTop (𝓝 0) :=
    squeeze_zero (fun i => by positivity) hk0 z
  have l2 : Tendsto (fun i => shift (d i) (m i) (k i)) atTop (𝓝 0) :=
    squeeze_zero_norm hd z
  have s := hσ.tendsto_atTop
  have h1 := S.limit (hmt.comp s) (fun i => (Nat.succ_pos _).trans_le (hm (σ i)))
    (fun i => hk (σ i)) (l1.comp s) (l2.comp s) hy
  have h2 : Tendsto (fun i => G (√(x (σ i)) / 2)) atTop (𝓝 (G (√y / 2))) :=
    (S.cont.tendsto _).comp (hy.sqrt.div_const 2)
  have h3 := (h1.sub h2).abs
  rw [sub_self, abs_zero] at h3
  obtain ⟨i, hi⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact (hF (σ i)).not_ge hi.le

/-- An error bound for all numbers in the zone. -/
theorem Stat.err (S : Stat F h G) {ε : ℝ} (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧ ∃ M : ℕ, ∀ m, M ≤ m →
    ∀ k ≤ m, ∀ d x : ℝ, x ∈ Icc (0 : ℝ) 1 →
      |given F d m k x - G (√x / 2)| ≤ ε + D * ((k : ℝ) / m + shift d m k ^ 2) := by
  obtain ⟨δ, hδ, M, H⟩ := S.near hε
  obtain ⟨C, hC, Q⟩ := S.quad
  refine ⟨C + (C + 4) / δ + (C + 4) / δ ^ 2, by positivity, M + 1, fun m hm k hk d x hx => ?_⟩
  have hk0 : 0 ≤ (k : ℝ) / m := by positivity
  have hs := sq_nonneg (shift d m k)
  set u := (k : ℝ) / m
  set v := shift d m k ^ 2 with hv
  have c1 : 0 ≤ (C + 4) / δ := by positivity
  have c2 : 0 ≤ (C + 4) / δ ^ 2 := by positivity
  by_cases hg : u ≤ δ ∧ |shift d m k| ≤ δ
  · have := H m (by omega) k hk d x hg.1 hg.2 hx
    have : 0 ≤ (C + (C + 4) / δ + (C + 4) / δ ^ 2) * (u + v) := by positivity
    linarith
  have h1 : |given F d m k x - G (√x / 2)| ≤ C * (1 + v) + 4 :=
    (abs_sub _ _).trans (add_le_add (Q d m k x (by omega) hk).1 (S.le _))
  have h2 : C + 4 ≤ (C + 4) / δ * u + (C + 4) / δ ^ 2 * v := by
    rcases not_and_or.1 hg with h | h
    · have : (C + 4) / δ * δ ≤ (C + 4) / δ * u := mul_le_mul_of_nonneg_left (not_le.1 h).le c1
      rw [div_mul_cancel₀ _ hδ.ne'] at this
      have := mul_nonneg c2 hs
      linarith
    · have h3 : δ ^ 2 ≤ v := by
        rw [hv, ← sq_abs (shift d m k)]; exact pow_le_pow_left₀ hδ.le (not_le.1 h).le 2
      have : (C + 4) / δ ^ 2 * δ ^ 2 ≤ (C + 4) / δ ^ 2 * v := mul_le_mul_of_nonneg_left h3 c2
      rw [div_mul_cancel₀ _ (pow_pos hδ 2).ne'] at this
      have := mul_nonneg c1 hk0
      linarith
  have g1 := mul_nonneg hC hk0
  have g2 := mul_nonneg c1 hs
  have g3 := mul_nonneg c2 hk0
  nlinarith

theorem measurable_given (S : Stat F h G) (d : ℝ) (m k : ℕ) : Measurable (given F d m k) := by
  unfold given
  simp only [binMean_sum]
  exact Finset.measurable_fun_sum _ fun a _ => (S.meas d m a (m - a - k)).const_mul _

theorem measurable_gain (S : Stat F h G) (n : ℕ) (p : ℝ) (k : ℕ) :
    Measurable fun Y : Fin k → ℝ => G (√(relief n p Y) / 2) :=
  S.cont.measurable.comp ((measurable_relief n p).sqrt.div_const 2)

/-- The mean of the limit for `k` observations in the zone. -/
def zoneMean (G : ℝ → ℝ) (n k : ℕ) : ℝ := ∫ z, G (√(relief n 1 z) / 2) ∂iidLaw (zoneLaw n) k

/-- The mean of a statistic, by the number in the zone. -/
theorem Stat.law (S : Stat F h G) (H : Zoned n p) (d : ℝ) (hm : 0 < m) :
    ∫ Y : Fin m → ℝ, F d m (noL n p Y) (m - noL n p Y - noZ n p Y) (relief n p Y)
      ∂iidLaw (flatLaw n p) m = binMean (2 * reach n p) m fun k =>
        ∫ z, given F d m k (relief n 1 z) ∂iidLaw (zoneLaw n) k := by
  have q0 : 0 ≤ 2 * reach n p := by linarith [H.reach_pos]
  have q1 : 2 * reach n p ≤ 1 := by linarith [H.half]
  obtain ⟨C, hC, B⟩ := S.bound
  let Ψ (a k : ℕ) (x : ℝ) : ℝ := if a ≤ m then F d m a (m - a - k) x else 0
  have hB (a k : ℕ) (x : ℝ) : |Ψ a k x| ≤ ∑ q ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
      C * (1 + ((q.1 - d) / √m) ^ 2 + ((q.2 - d) / √m) ^ 2) := by
    have p0 (q : ℕ × ℕ) : 0 ≤ C * (1 + ((q.1 - d) / √m) ^ 2 + ((q.2 - d) / √m) ^ 2) := by
      positivity
    simp only [Ψ]
    split_ifs with ha
    · exact (B d m a (m - a - k) x hm ha (by omega)).trans (Finset.single_le_sum
        (f := fun q : ℕ × ℕ => C * (1 + ((q.1 - d) / √m) ^ 2 + ((q.2 - d) / √m) ^ 2))
        (a := (a, m - a - k)) (fun q _ => p0 q) (by simp; omega))
    · rw [abs_zero]; exact Finset.sum_nonneg fun q _ => p0 q
  have hΨ (a k : ℕ) : Measurable (Ψ a k) := by
    simp only [Ψ]; split_ifs
    · exact S.meas d m a _
    · exact measurable_const
  have e := zone_law H hΨ hB m
  refine Eq.trans (integral_congr_ae ?_) (e.trans (binMean_congr q0 q1 m fun k hk => ?_))
  · filter_upwards [ae_plain H m] with Y hY
    have hl : noL n p Y ≤ m := card_le Y _
    simp only [Ψ, hY.below_left]
    exact (ite_eq_left hl).symm
  · refine integral_congr_ae (.of_forall fun z => ?_)
    refine binMean_congr (by norm_num) (by norm_num) _ fun a ha => ?_
    simp only [Ψ, ite_eq_left (show a ≤ m by omega)]

/-- The mean of the limit, for all data. -/
theorem Stat.whole (S : Stat F h G) (H : Zoned n p) (m : ℕ) :
    ∫ Y, G (√(relief n p Y) / 2) ∂iidLaw (flatLaw n p) m =
      binMean (2 * reach n p) m (zoneMean G n) := by
  have e := zone_law H (Ψ := fun _ _ x => G (√x / 2))
    (fun _ _ => S.cont.measurable.comp (measurable_id.sqrt.div_const 2)) (fun _ _ x => S.le _) m
  simp only [binMean_const] at e
  exact e

theorem zoneMean_le (S : Stat F h G) (H : Zoned n p) (k : ℕ) : |zoneMean G n k| ≤ 4 := by
  have := zoneLaw_prob H
  have b (z : Fin k → ℝ) : ‖G (√(relief n 1 z) / 2)‖ ≤ 4 := S.le _
  simpa [zoneMean] using
    norm_integral_le_of_norm_le_const (μ := iidLaw (zoneLaw n) k) (.of_forall b)

/-- The spread of the number in the zone. -/
theorem shift_mean (H : Zoned n p) (hm : 0 < m) : binMean (2 * reach n p) m
    (fun k => (k : ℝ) / m + shift (side n p m) m k ^ 2) ≤ 3 * reach n p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := H.reach_pos
  have e : (fun k : ℕ => (k : ℝ) / m + shift (side n p m) m k ^ 2) = fun k : ℕ =>
      (1 / (m : ℝ)) • (k : ℝ) + (1 / (4 * m : ℝ)) • ((k : ℝ) - m * (2 * reach n p)) ^ 2 := by
    funext k
    simp only [shift, side, smul_eq_mul]
    rw [div_pow, Real.sq_sqrt hm0.le]
    field_simp; ring
  rw [e, binMean_add, binMean_smul, binMean_smul, bin_mean, bin_var]
  simp only [smul_eq_mul]
  have : 1 / (m : ℝ) * (m * (2 * reach n p)) + 1 / (4 * m : ℝ) *
      (m * (2 * reach n p * (1 - 2 * reach n p))) =
        5 / 2 * reach n p - reach n p ^ 2 := by field_simp; ring
  linarith [sq_nonneg (reach n p)]

/-- The first comparison: for given data numbers. -/
theorem Stat.first (S : Stat F h G) {ε : ℝ} (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧ ∃ M : ℕ, ∀ n m : ℕ,
    ∀ p, Zoned n p → M ≤ m → 0 < m →
    |∫ Y : Fin m → ℝ, F (side n p m) m (noL n p Y) (m - noL n p Y - noZ n p Y) (relief n p Y)
      ∂iidLaw (flatLaw n p) m - binMean (2 * reach n p) m (zoneMean G n)| ≤
        ε + D * reach n p := by
  obtain ⟨D, hD, M, E⟩ := S.err hε
  refine ⟨3 * D, by positivity, M, fun n m p H hM hm => ?_⟩
  have q0 : 0 ≤ 2 * reach n p := by linarith [H.reach_pos]
  have q1 : 2 * reach n p ≤ 1 := by linarith [H.half]
  have := zoneLaw_prob H
  set d := side n p m
  rw [S.law H d hm, ← binMean_sub]
  refine (norm_binMean_le q0 q1 m fun k => (∫ z, given F d m k (relief n 1 z)
    ∂iidLaw (zoneLaw n) k) - zoneMean G n k).trans ((binMean_mono q0 q1 m
    (g := fun k => ε + D • ((k : ℝ) / m + shift d m k ^ 2)) fun k hk => ?_).trans ?_)
  · have b (z : Fin k → ℝ) : ‖given F d m k (relief n 1 z) - G (√(relief n 1 z) / 2)‖ ≤
        ε + D * ((k : ℝ) / m + shift d m k ^ 2) :=
      E m hM k hk d (relief n 1 z) (relief_mem n 1 z)
    have i2 : Integrable (fun z : Fin k → ℝ => G (√(relief n 1 z) / 2)) (iidLaw (zoneLaw n) k) :=
      .of_bound (measurable_gain S n 1 k).aestronglyMeasurable 4 (.of_forall fun z => S.le _)
    have m1 := (measurable_given S d m k).comp (measurable_relief (m := k) n 1)
    have i3 : Integrable (fun z : Fin k → ℝ => given F d m k (relief n 1 z) -
        G (√(relief n 1 z) / 2)) (iidLaw (zoneLaw n) k) :=
      .of_bound (m1.sub (measurable_gain S n 1 k)).aestronglyMeasurable _ (.of_forall b)
    have i1 : Integrable (fun z : Fin k → ℝ => given F d m k (relief n 1 z))
        (iidLaw (zoneLaw n) k) := (i3.add i2).congr (.of_forall fun z => by simp)
    rw [zoneMean, ← integral_sub i1 i2]
    simpa using norm_integral_le_of_norm_le_const (μ := iidLaw (zoneLaw n) k) (.of_forall b)
  · rw [binMean_add, binMean_const, binMean_smul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (shift_mean H hm) hD
    linarith

/-- The second comparison: `m` data with chance `p` against `n` data. -/
theorem Stat.second (S : Stat F h G) (H : Zoned n p) (hm : 0 < m) :
    |binMean (2 * reach n p) m (zoneMean G n) -
      ∫ Y, G (√(relief n 1 Y) / 2) ∂iidLaw (flatLaw n 1) n| ≤
        8 * √(2 * reach n p / (1 - 2 * reach n p)) * ((|(m : ℝ) - n * p| + √n) / √m) := by
  have hr := H.reach_pos
  have hh := H.half
  have e : 2 * reach n 1 = p * (2 * reach n p) := by rw [reach_eq H.pos.ne']; ring
  rw [S.whole H.one, e]
  have e2 : zoneMean G n = fun k => (4 : ℝ) • (zoneMean G n k / 4) := by
    funext k; rw [smul_eq_mul]; ring
  have b := bin_compare (q := 2 * reach n p) (by linarith) (by linarith) H.pos.le H.le_one hm
    (n := n) (Φ := fun k => zoneMean G n k / 4) fun k => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
      linarith [zoneMean_le S H k]
  rw [e2, binMean_smul, binMean_smul, ← smul_sub, smul_eq_mul, abs_mul,
    abs_of_pos (four_pos : (0 : ℝ) < 4)]
  rw [Real.norm_eq_abs] at b
  linarith

end TwoNormal
