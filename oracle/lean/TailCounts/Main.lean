module

public import TailCounts.Finite

/-! # Sparse tails force many bins

Statements about sets of samples use outer measure, so no measurability of the counts is
needed: a set of outer measure tending to zero contains every exceptional sample. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n N : ℕ} {f : ℝ → ℝ} {ξ : ℕ → ℝ} {x₁ : ℝ}

/-- Expected number of observations beyond ξ. -/
def tailCount (f : ℝ → ℝ) (n : ℕ) (ξ : ℝ) : ℝ := n * ∫ s in Ici ξ, f s

theorem core_pos (hf : SquareDensity f) (hs : TailShape f x₁) {x : ℝ} (hx : 1 ≤ x)
    (h : 0 < ∫ s in Ici x, f s) : 0 < mass f 0 1 := by
  by_contra! h0
  have h1 : f 1 * (1 - 1 / 2) ≤ mass f (1 / 2) 1 := le_mass_of_le hf.integrable (by norm_num)
    fun t ht => hs.anti (show (0:ℝ) < t by linarith [ht.1]) (show (0:ℝ) < 1 by norm_num) ht.2.le
  have h2 := hf.mass_mono (show (0:ℝ) ≤ 1 / 2 by norm_num) (le_refl (1:ℝ))
  have h3 : f 1 ≤ 0 := by linarith
  refine h.not_ge (setIntegral_nonpos measurableSet_Ici fun t ht => ?_)
  have ht' : (1:ℝ) ≤ t := hx.trans ht
  exact (hs.anti (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < t by linarith) ht').trans h3

theorem exists_real_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ ≤ ε := by
  obtain ⟨r, -, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := by simpa using h1
  refine ⟨r / 3, by positivity, ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  convert h2.le using 2; ring

/-- **Sparse tails, all nearly optimal fits.** For each K there is c > 0, depending on K only, as
follows. Let f be a square-integrable density, decreasing on (0,∞), with f(2x) ≤ 0.6 f(x) for large
x. Let ξ n → ∞ with n(F(3x)-F(x)) < K for all x ≥ ξ n, and let a n = n(1-F(ξ n)) → ∞. Then there
are tolerances τ n > 0, not depending on the sample, such that with probability tending to one every
fit within τ n of the infimum has at least c a n occupied bins. -/
theorem tail_counts_near {K : ℝ} (hK : 0 < K) : ∃ c > 0, ∀ {f : ℝ → ℝ} {x₁ : ℝ} {ξ : ℕ → ℝ},
    SquareDensity f → TailShape f x₁ → Tendsto ξ atTop atTop →
    (∀ᶠ n : ℕ in atTop, ∀ x ≥ ξ n, n * mass f x (3 * x) < K) →
    Tendsto (fun n => tailCount f n (ξ n)) atTop atTop →
    ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ Tendsto (fun n => sampleLaw n (tailLaw f)
      {X | ∃ B, LineNear f X (τ n) B ∧ (occupied X B : ℝ) < c * tailCount f n (ξ n)})
      atTop (𝓝 0) := by
  set κ := max K 8080000 with hκdef
  have hκ : 8080000 ≤ κ := le_max_right _ _
  have hκK : K ≤ κ := le_max_left _ _
  have hκ0 : 0 < κ := by linarith
  refine ⟨1 / (40 * κ), by positivity, ?_⟩
  intro f x₁ ξ hf hs hξ h3 ha
  have hprob := hf.prob
  let N : ℕ → ℕ := fun n => ⌊tailCount f n (ξ n) / (10 * κ)⌋₊
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (ha.atTop_div_const (by positivity))
  obtain ⟨n₀, hn₀, hn₁⟩ := ((ha.eventually_gt_atTop 0).and (hξ.eventually_ge_atTop 1)).exists
  have hm0 : 0 < mass f 0 1 := core_pos hf hs hn₁ (pos_of_mul_pos_right hn₀ (Nat.cast_nonneg _))
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < N n ∧ x₁ ≤ ξ n ∧ 1 + 20 / mass f 0 1 ^ 4 ≤ ξ n ∧
      20 * κ ≤ tailCount f n (ξ n) ∧ ∀ x ≥ ξ n, n * mass f x (3 * x) < K := by
    filter_upwards [eventually_gt_atTop 0, hN.eventually_gt_atTop 0, hξ.eventually_ge_atTop x₁,
      hξ.eventually_ge_atTop (1 + 20 / mass f 0 1 ^ 4), ha.eventually_ge_atTop (20 * κ), h3]
      with n h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  have hfin : ∀ n : ℕ, ∃ τ > 0, (0 < n ∧ 0 < N n ∧ x₁ ≤ ξ n ∧ 1 + 20 / mass f 0 1 ^ 4 ≤ ξ n ∧
      20 * κ ≤ tailCount f n (ξ n) ∧ ∀ x ≥ ξ n, n * mass f x (3 * x) < K) →
      ∀ J : ℕ, sampleLaw n (tailLaw f)
        {X | ∃ B, LineNear f X τ B ∧ (occupied X B : ℝ) < N n / 2} ≤
      ENNReal.ofReal (4040000 / scale κ J) +
        ENNReal.ofReal (256 * (scale κ J / (3 * (101 / 100 * κ)) + 1) * J * scale κ J / N n) +
        ENNReal.ofReal (1020100 / (n * mass f 0 1)) := by
    intro n
    by_cases h : 0 < n ∧ 0 < N n ∧ x₁ ≤ ξ n ∧ 1 + 20 / mass f 0 1 ^ 4 ≤ ξ n ∧
      20 * κ ≤ tailCount f n (ξ n) ∧ ∀ x ≥ ξ n, n * mass f x (3 * x) < K
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      have hfl : (N n : ℝ) ≤ tailCount f n (ξ n) / (10 * κ) := Nat.floor_le (by
        have : 0 < tailCount f n (ξ n) := by linarith
        positivity)
      rw [le_div_iff₀ (by positivity)] at hfl
      obtain ⟨τ, hτ, hP⟩ := occupied_prob hf hs h1 h2 hκ hm0 h3 h4
        (show 6 * (101 / 100 * κ) * N n < tailCount f n (ξ n) by
          have : 0 < κ * (N n : ℝ) := mul_pos hκ0 (by exact_mod_cast h2)
          linarith)
        fun x hx => (h6 x hx).trans_le (by linarith)
      exact ⟨τ, hτ, fun _ => hP⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose τ hτ hP using hfin
  refine ⟨τ, hτ, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_real_le hε
  have hJ : ∃ J, 4040000 / scale κ J ≤ δ := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (r := (101 / 100 : ℝ)) (by norm_num)).const_mul_atTop hκ0
    obtain ⟨J, hJ⟩ := (ht.eventually_ge_atTop (4040000 / δ)).exists
    refine ⟨J, ?_⟩
    rw [div_le_iff₀ hδ] at hJ
    rw [div_le_iff₀ (scale_pos hκ0 J)]
    unfold scale; linarith
  obtain ⟨J, hJ⟩ := hJ
  have hNR : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have l2 := (hNR.const_div_atTop
    (256 * (scale κ J / (3 * (101 / 100 * κ)) + 1) * J * scale κ J)).eventually (ge_mem_nhds hδ)
  have l3 := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hm0 |>.const_div_atTop
    (1020100 : ℝ)).eventually (ge_mem_nhds hδ)
  filter_upwards [hev, l2, l3] with n hn e2 e3
  refine (measure_mono ?_).trans ((hP n hn J).trans (le_trans (add_le_add (add_le_add
    (ENNReal.ofReal_le_ofReal hJ) (ENNReal.ofReal_le_ofReal e2)) (ENNReal.ofReal_le_ofReal e3)) hδε))
  rintro X ⟨B, hB, hlt⟩
  refine ⟨B, hB, hlt.trans_le ?_⟩
  have hlt' := Nat.lt_floor_add_one (tailCount f n (ξ n) / (10 * κ))
  rw [div_lt_iff₀ (by positivity)] at hlt'
  change tailCount f n (ξ n) < ((N n : ℝ) + 1) * (10 * κ) at hlt'
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith [hn.2.2.2.2.1]

/-- **Sparse tails, the smallest limiting count.** With probability tending to one m⁻ ≥ c a n. -/
theorem tail_counts {K : ℝ} (hK : 0 < K) : ∃ c > 0, ∀ {f : ℝ → ℝ} {x₁ : ℝ} {ξ : ℕ → ℝ},
    SquareDensity f → TailShape f x₁ → Tendsto ξ atTop atTop →
    (∀ᶠ n : ℕ in atTop, ∀ x ≥ ξ n, n * mass f x (3 * x) < K) →
    Tendsto (fun n => tailCount f n (ξ n)) atTop atTop →
    Tendsto (fun n => sampleLaw n (tailLaw f)
      {X | (leastCount f X : ℝ) < c * tailCount f n (ξ n)}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := tail_counts_near hK
  refine ⟨c, hc, fun hf hs hξ h3 ha => ?_⟩
  obtain ⟨τ, hτ, ht⟩ := h hf hs hξ h3 ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => measure_mono fun X hX => ?_
  obtain ⟨B, hB, he⟩ := leastCount_mem _ X (τ n) (hτ n)
  exact ⟨B, hB, by rw [he]; exact hX⟩

/-- A lower bound with probability tending to one bounds the mean from below, here as a
lower integral, so again without measurability. -/
theorem mean_ge_of_prob {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {m : ∀ n, Ω n → ℕ} {b : ℕ → ℝ}
    (h : Tendsto (fun n => P n {ω | (m n ω : ℝ) < b n}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ENNReal.ofReal (b n / 2) ≤ ∫⁻ ω, (m n ω : ℝ≥0∞) ∂P n := by
  filter_upwards [h.eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by simp))] with n hn
  set E := toMeasurable (P n) {ω | (m n ω : ℝ) < b n}
  have hE : P n E ≤ 2⁻¹ := by rwa [measure_toMeasurable]
  have hEc : 2⁻¹ ≤ P n Eᶜ := by
    rw [prob_compl_eq_one_sub (measurableSet_toMeasurable _ _)]
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := by rw [ENNReal.one_sub_inv_two]
      _ ≤ _ := tsub_le_tsub_left hE 1
  calc ENNReal.ofReal (b n / 2) = ENNReal.ofReal (b n) * 2⁻¹ := by
        rw [ENNReal.ofReal_div_of_pos two_pos, div_eq_mul_inv]; simp
    _ ≤ ENNReal.ofReal (b n) * P n Eᶜ := by gcongr
    _ = ∫⁻ ω, Eᶜ.indicator (fun _ => ENNReal.ofReal (b n)) ω ∂P n := by
        rw [lintegral_indicator (measurableSet_toMeasurable _ _).compl, setLIntegral_const]
    _ ≤ _ := lintegral_mono fun ω => by
        by_cases hω : ω ∈ E
        · simp [hω]
        · rw [indicator_of_mem (show ω ∈ Eᶜ from hω)]
          have : ¬ (m n ω : ℝ) < b n := fun h' => hω (subset_toMeasurable _ _ h')
          exact (ENNReal.ofReal_le_ofReal (not_lt.mp this)).trans (by simp)

/-- An event of vanishing outer probability under the sample law stays so for any iid sequence. -/
theorem seq_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i, P.map (Y i) = ν) {E : ∀ n, Set (Fin n → ℝ)}
    (h : Tendsto (fun n => sampleLaw n ν (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => P {ω | (fun i : Fin n => Y i ω) ∈ E n}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  have hm : Measurable fun ω => fun i : Fin n => Y i ω := measurable_pi_iff.mpr fun i => hY i
  have hi : iIndepFun (fun i : Fin n => Y i) P := hind.precomp Fin.val_injective
  have he : P.map (fun ω => fun i : Fin n => Y i ω) = sampleLaw n ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hY i).aemeasurable).mp hi]
    congr 1; funext i; exact hlaw i
  rw [← he]
  exact Measure.le_map_apply hm.aemeasurable _

end OracleCount
