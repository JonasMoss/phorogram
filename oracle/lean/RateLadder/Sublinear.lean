module

public import RateLadder.Mixture
public import RateLadder.Sobolev
public import TailCounts.Examples

/-! # No universal sublinear rate

For every positive r n = o(n) one density has m⁻/r n → ∞, in probability and in mean. The informal
proof uses L_k = n_{k+1}² and y_n = n^{3/2}. Here L_k = n_{k+1} and y_n = n suffice, since y g(y) ≤ 1. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- Vanishing probability of m < b gives probability tending to one for b ≤ m, without measurability. -/
theorem prob_ge {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {m b : ∀ n, Ω n → ℝ}
    (h : Tendsto (fun n => P n {ω | m n ω < b n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => P n {ω | b n ω ≤ m n ω}) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => 1 - P n {ω | m n ω < b n ω}) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    fun n => prob_le_one
  refine tsub_le_iff_right.mpr ?_
  rw [← measure_univ (μ := P n)]
  refine (measure_mono fun ω _ => ?_).trans (measure_union_le _ _)
  exact le_or_gt (b n ω) (m n ω)

/-- If m exceeds every multiple of r in probability, then its mean divided by r tends to infinity.
The mean is a lower integral. -/
theorem mean_ratio {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {m : ∀ n, Ω n → ℕ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (h : ∀ M : ℝ, Tendsto (fun n => P n {ω | (m n ω : ℝ) < M * r n}) atTop (𝓝 0)) :
    Tendsto (fun n => (∫⁻ ω, (m n ω : ℝ≥0∞) ∂P n) / ENNReal.ofReal (r n)) atTop (𝓝 ∞) := by
  refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun x => ?_
  filter_upwards [mean_ge_of_prob P (h (2 * (x + 1)))] with n hn
  have h0 : ENNReal.ofReal (r n) ≠ 0 := by simpa using hr n
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine lt_of_lt_of_le ?_ hn
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul x.coe_nonneg]
  refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr ?_
  · have := hr n; have := x.coe_nonneg; positivity
  · have := hr n; nlinarith

/-- Checkpoints n_k ≥ 4^k, increasing, with r n ≤ 4^{-k} n beyond n_k. -/
theorem checkpoints {r : ℕ → ℝ} (h : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ k, 4 ^ k ≤ N k) ∧
      ∀ k, ∀ n ≥ N k, r n ≤ (1 / 4) ^ k * n := by
  have h1 (k : ℕ) : ∃ m : ℕ, ∀ n ≥ m, r n ≤ (1 / 4) ^ k * n := by
    have := h.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 4) ^ k by positivity))
    obtain ⟨m, hm⟩ := eventually_atTop.mp (this.and (eventually_gt_atTop 0))
    refine ⟨m, fun n hn => ?_⟩
    obtain ⟨a, b⟩ := hm n hn
    exact (div_le_iff₀ (by exact_mod_cast b)).mp a
  choose m hm using h1
  let N : ℕ → ℕ := fun k => Nat.rec (m 0 + 1) (fun k a => a + 1 + m (k + 1) + 4 ^ (k + 1)) k
  have hs (k : ℕ) : N (k + 1) = N k + 1 + m (k + 1) + 4 ^ (k + 1) := rfl
  refine ⟨N, strictMono_nat_of_lt_succ fun k => by rw [hs]; generalize 4 ^ (k + 1) = q; omega, fun k => ?_, fun k n hn => ?_⟩
  · cases k with
    | zero => change 1 ≤ m 0 + 1; omega
    | succ k => rw [hs]; generalize 4 ^ (k + 1) = q; omega
  · refine hm k n (le_trans ?_ hn)
    cases k with
    | zero => change m 0 ≤ m 0 + 1; omega
    | succ k => rw [hs]; generalize 4 ^ (k + 1) = q; omega

/-- The scale k ≥ j with n_k ≤ n < n_{k+1}. -/
theorem exists_scale {N : ℕ → ℕ} (hN : StrictMono N) {j n : ℕ} (hn : N j ≤ n) :
    ∃ k ≥ j, N k ≤ n ∧ n < N (k + 1) := by
  have hex : ∃ k, n < N (k + 1) := ⟨n, (Nat.lt_succ_self n).trans_le (hN.id_le (n + 1))⟩
  classical
  have h1 := Nat.find_spec hex
  have h2 : j ≤ Nat.find hex := by
    by_contra h
    exact absurd ((hN.monotone (by omega : Nat.find hex + 1 ≤ j)).trans hn) (not_le.mpr h1)
  refine ⟨_, h2, ?_, h1⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; exact (hN.monotone (Nat.zero_le j)).trans hn
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact not_lt.mp this

/-- The core of the argument: one density beats every multiple of r. -/
theorem exists_density_beating {r : ℕ → ℝ} (hr0 : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0)) :
    ∃ L : ℕ → ℝ, (∀ k, 1 ≤ L k) ∧ ∀ M : ℝ, Tendsto (fun n =>
      sampleLaw n (tailLaw (tailDensity (mix L 1)))
        {X | (leastCount (tailDensity (mix L 1)) X : ℝ) < M * r n}) atTop (𝓝 0) := by
  obtain ⟨N, hN, h4, hr⟩ := checkpoints hlim
  let L : ℕ → ℝ := fun k => N (k + 1)
  have hL (k) : 1 ≤ L k := by
    have := (Nat.one_le_pow (k + 1) 4 (by norm_num)).trans (h4 (k + 1))
    change (1 : ℝ) ≤ (N (k + 1) : ℝ)
    exact_mod_cast this
  refine ⟨L, hL, ?_⟩
  set δ : ℝ := Real.exp (-2) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hΨ (j n : ℕ) (hn : N j ≤ n) :
      δ * 2 ^ j ≤ n * mix L 0 (2 * n) ∧ δ * 2 ^ j * r n ≤ n * mix L 0 (2 * n) := by
    obtain ⟨k, hk, h1, h2⟩ := exists_scale hN hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hL0 : 0 < L k := one_pos.trans_le (hL k)
    have e1 : δ * (1 / 2) ^ k ≤ mix L 0 (2 * n) := by
      refine le_trans ?_ (mixTerm_le_mix hL 0 k (by positivity))
      have : -2 ≤ -(2 * (n : ℝ)) / L k := by
        rw [le_div_iff₀ hL0]
        have : (n : ℝ) ≤ L k := by change (n : ℝ) ≤ (N (k + 1) : ℝ); exact_mod_cast h2.le
        linarith
      have := Real.exp_le_exp.mpr this
      unfold mixTerm
      rw [pow_zero, mul_one, hδ, pow_succ]
      nlinarith [show (0 : ℝ) < (1 / 2) ^ k by positivity]
    have e2 : (4 : ℝ) ^ k ≤ n := by exact_mod_cast (h4 k).trans h1
    have e3 := hr k n h1
    have e4 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have e5 : (4 : ℝ) ^ k * (1 / 2) ^ k = 2 ^ k := by rw [← mul_pow]; norm_num
    have e6 : (2 : ℝ) ^ k * (1 / 4) ^ k = (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    have e7 : δ * (1 / 2) ^ k * n ≤ n * mix L 0 (2 * n) := by
      rw [mul_comm (n : ℝ)]; exact mul_le_mul_of_nonneg_right e1 hn0
    refine ⟨le_trans ?_ e7, le_trans ?_ e7⟩
    · calc δ * 2 ^ j ≤ δ * 2 ^ k := by gcongr
        _ = δ * (1 / 2) ^ k * 4 ^ k := by rw [← e5]; ring
        _ ≤ _ := by gcongr
    · have h0 := hr0 n
      calc δ * 2 ^ j * r n ≤ δ * 2 ^ k * ((1 / 4) ^ k * n) := by gcongr
        _ = _ := by rw [← e6]; ring
  have hpow : Tendsto (fun j : ℕ => δ * (2 : ℝ) ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hδ0
  have hdiv : Tendsto (fun n : ℕ => (n : ℝ) * mix L 0 (2 * n)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨j, hj⟩ := (hpow.eventually_ge_atTop b).exists
    filter_upwards [eventually_ge_atTop (N j)] with n hn using hj.trans (hΨ j n hn).1
  obtain ⟨c, hc, hmain⟩ := (mixGen hL).counts tendsto_natCast_atTop_atTop zero_le_one
    (Eventually.of_forall fun n => mul_mix_le hL (Nat.cast_nonneg n)) hdiv
  intro M
  obtain ⟨j, hj⟩ := (hpow.eventually_ge_atTop (|M| / c)).exists
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (N j)] with n hn
  refine measure_mono fun X hX => ?_
  have hX' : (leastCount (tailDensity (mix L 1)) X : ℝ) < M * r n := hX
  refine lt_of_lt_of_le hX' ?_
  have hr0 := hr0 n
  have h1 := (hΨ j n hn).2
  rw [div_le_iff₀ hc] at hj
  calc M * r n ≤ |M| * r n := by gcongr; exact le_abs_self M
    _ ≤ δ * 2 ^ j * c * r n := by gcongr
    _ = c * (δ * 2 ^ j * r n) := by ring
    _ ≤ _ := by gcongr

theorem mix_nice {L : ℕ → ℝ} (hL : ∀ k, 1 ≤ L k) : NiceDensity (tailDensity (mix L 1)) := by
  have hp {y : ℝ} (hy : Real.exp 1 ≤ y) : 0 < y := (Real.exp_pos 1).trans_le hy
  refine (mixGen hL).nice (g' := fun y => -mix L 2 y) (C := 1) (fun m y hy => (mix_smooth hL m 1).contDiffAt (Ioi_mem_nhds (hp hy)))
    (fun y hy => mix_deriv hL 1 (hp hy))
    (fun y hy => (mix_deriv hL 2 (hp hy)).continuousAt.neg.continuousWithinAt) fun y hy => ?_
  rw [abs_neg, abs_of_pos (mix_pos hL 2 (hp hy).le), one_mul]
  exact mix_succ_le hL 1 (hp hy).le

/-- **No universal sublinear rate.** For every positive r with r n / n → 0 there is one density f,
smooth, positive, symmetric, strictly decreasing on [0,∞) and in H¹(ℝ), such that m⁻ exceeds every
multiple of r n with probability tending to one, and E m⁻ / r n → ∞. The mean is a lower integral,
equal to the expectation whenever the count is measurable. -/
theorem no_sublinear_rate {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, NiceDensity f ∧
      (∀ M : ℝ, Tendsto (fun n => sampleLaw n (tailLaw f) {X | M * r n ≤ (leastCount f X : ℝ)})
        atTop (𝓝 1)) ∧
      Tendsto (fun n => (∫⁻ X, (leastCount f X : ℝ≥0∞) ∂sampleLaw n (tailLaw f)) /
        ENNReal.ofReal (r n)) atTop (𝓝 ∞) := by
  obtain ⟨L, hL, h⟩ := exists_density_beating hr hlim
  have := (mixGen hL).density.prob
  refine ⟨tailDensity (mix L 1), mix_nice hL, fun M => ?_, ?_⟩
  · exact prob_ge (Ω := fun n => Fin n → ℝ) (fun n => sampleLaw n (tailLaw (tailDensity (mix L 1))))
      (m := fun n X => (leastCount (tailDensity (mix L 1)) X : ℝ)) (b := fun n _ => M * r n) (h M)
  · exact mean_ratio (Ω := fun n => Fin n → ℝ)
      (fun n => sampleLaw n (tailLaw (tailDensity (mix L 1)))) hr h

/-- The same statement for the first n terms of any iid sequence from f. -/
theorem no_sublinear_rate_iid {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, NiceDensity f ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ},
        (∀ i, Measurable (Y i)) → ProbabilityTheory.iIndepFun Y P →
        (∀ i, P.map (Y i) = tailLaw f) →
        (∀ M : ℝ, Tendsto (fun n => P {w | M * r n ≤ (leastCount f (fun i : Fin n => Y i w) : ℝ)})
          atTop (𝓝 1)) ∧
        Tendsto (fun n => (∫⁻ w, (leastCount f (fun i : Fin n => Y i w) : ℝ≥0∞) ∂P) /
          ENNReal.ofReal (r n)) atTop (𝓝 ∞) := by
  obtain ⟨L, hL, h⟩ := exists_density_beating hr hlim
  refine ⟨tailDensity (mix L 1), mix_nice hL, fun {Ω} _ {P} _ {Y} hY hi hl => ?_⟩
  have hd := (mixGen hL).density
  have h' := fun M => (iid_counts hd (h M) hY hi hl).1
  exact ⟨fun M => prob_ge (Ω := fun _ => Ω) (fun _ => P)
      (m := fun n w => (leastCount (tailDensity (mix L 1)) (fun i : Fin n => Y i w) : ℝ))
      (b := fun n _ => M * r n) (h' M),
    mean_ratio (Ω := fun _ => Ω) (fun _ => P)
      (m := fun n w => leastCount (tailDensity (mix L 1)) (fun i : Fin n => Y i w)) hr h'⟩

end OracleCount
