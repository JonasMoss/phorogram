module

public import TautString.Dense

/-! # Moments of R and R_h

Lemma 1 of the note: E R(x)^k ≤ C (nε)^{-k} and E R_h(x)^k ≤ C (nh)^{-k/2} for every natural k ≥ 2,
uniformly in x, n ≥ 2, ε and h ≥ 1/n. The only condition on ε is that nε is at least a constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x l w c h ε t : ℝ}

/-! ### Sums over dyadic lengths -/

/-- The smaller of t and 1/t. -/
def tent (t : ℝ) : ℝ := min t (1/t)

theorem tent_nonneg (ht : 0 < t) : 0 ≤ tent t := le_min ht.le (by positivity)

theorem tent_sum (N : ℕ) : ∀ t : ℝ, 0 < t →
    ∑ i ∈ Finset.range N, tent (t * (1/2)^i) ≤ if t ≤ 1 then 2*t else 4 - 2/t := by
  induction N with
  | zero =>
    intro t ht
    simp only [Finset.range_zero, Finset.sum_empty]
    split_ifs with h
    · linarith
    · have : 2/t ≤ 2 := (div_le_iff₀ ht).2 (by linarith)
      linarith
  | succ N ih =>
    intro t ht
    have h1 := ih (t/2) (half_pos ht)
    rw [Finset.sum_range_succ']
    have h2 : ∀ i, tent (t * (1/2)^(i+1)) = tent (t/2 * (1/2)^i) := fun i => by
      rw [pow_succ]; congr 1; ring
    simp only [h2, pow_zero, mul_one]
    have h3 : tent t ≤ t := min_le_left _ _
    have h4 : tent t ≤ 1/t := min_le_right _ _
    have h0 : 0 < 1/t := by positivity
    have h6 : 2/t = 2*(1/t) := by ring
    by_cases a : t ≤ 1
    · rw [ite_eq_left (by linarith)] at h1
      rw [ite_eq_left a]; linarith
    rw [ite_eq_right a]
    by_cases b : t/2 ≤ 1
    · rw [ite_eq_left b] at h1
      have h5 : 1/t + t ≤ 4 - 2/t := by
        rw [← sub_nonneg]
        have : 4 - 2/t - (1/t + t) = (t-1)*(3-t)/t := by field_simp; ring
        rw [this]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) ht.le
      linarith
    · rw [ite_eq_right b] at h1
      have h5 : 2/(t/2) = 4*(1/t) := by field_simp; ring
      linarith

theorem tent_tsum {D : ℝ} (hD : 0 ≤ D) (ht : 0 < t) :
    ∑' i : ℕ, ENNReal.ofReal (D * tent (t * (1/2)^i)) ≤ ENNReal.ofReal (4*D) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hD (tent_nonneg (by positivity)),
    ← Finset.mul_sum, mul_comm 4 D]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((tent_sum N t ht).trans ?_) hD)
  split_ifs with h
  · linarith
  · have : 0 < 2/t := by positivity
    linarith

/-! ### A supremum of countably many variables -/

/-- If the k-th moments of countably many variables have a finite sum, then one variable dominates
all of them and has that k-th moment. -/
theorem sup_moment {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} {a : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (a i)) {k : ℕ} (hk : k ≠ 0) {S : ℝ} (hS : 0 ≤ S)
    (h : ∑' i, ∫⁻ ω, ENNReal.ofReal (a i ω ^ k) ∂μ ≤ ENNReal.ofReal S) :
    ∃ K : Ω → ℝ, Measurable K ∧ (∀ ω, 0 ≤ K ω) ∧ Integrable (fun ω => K ω ^ k) μ ∧
      (∫ ω, K ω ^ k ∂μ) ≤ S ∧ ∀ᵐ ω ∂μ, ∀ i, a i ω ≤ K ω := by
  let E (ω : Ω) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (a i ω ^ k)
  have hE : Measurable E := Measurable.tsum fun i => ((hm i).pow_const k).ennreal_ofReal
  have hle : ∫⁻ ω, E ω ∂μ ≤ ENNReal.ofReal S := by
    rw [lintegral_tsum fun i => ((hm i).pow_const k).ennreal_ofReal.aemeasurable]; exact h
  have hfin : ∫⁻ ω, E ω ∂μ ≠ ∞ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hpow (ω : Ω) : ((E ω).toReal ^ ((k:ℝ)⁻¹))^k = (E ω).toReal :=
    Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hk
  refine ⟨fun ω => (E ω).toReal ^ ((k:ℝ)⁻¹), hE.ennreal_toReal.pow_const _,
    fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _, ?_, ?_, ?_⟩
  · simp only [hpow]; exact integrable_toReal_of_lintegral_ne_top hE.aemeasurable hfin
  · simp only [hpow]
    rw [integral_toReal hE.aemeasurable (ae_lt_top hE hfin)]
    exact ENNReal.toReal_le_of_le_ofReal hS hle
  · filter_upwards [ae_lt_top hE hfin] with ω hω i
    rcases le_total (a i ω) 0 with h0 | h0
    · exact h0.trans (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    · refine le_of_pow_le_pow_left₀ hk (Real.rpow_nonneg ENNReal.toReal_nonneg _) ?_
      rw [hpow]
      exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1
        (le_tsum (fun i => ENNReal.ofReal (a i ω ^ k)) i)

/-! ### One window -/

theorem dev_measurable_left (hf : H1Density f) (l x : ℝ) :
    Measurable fun X : Fin n → ℝ => dev f X l x := by
  have h : Measurable fun X : Fin n → ℝ => (X, x) := measurable_prodMk_right
  have h2 := (dev_measurable (n := n) hf l).comp h
  simpa only [Function.comp_def] using h2

/-- **(N).** E D_w(c)^k ≤ C (w/n)^{k/2} for w ≥ 1/n and every natural k. -/
theorem dev_moment (hf : H1Density f) : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ n : ℕ, 2 ≤ n → ∀ w : ℝ,
    1 ≤ n*w → ∀ c ∈ Icc (0:ℝ) 1, ∀ k : ℕ, Integrable (fun X => dev f X w c ^ k) (sampleLaw f n) ∧
      (∫ X, dev f X w c ^ k ∂sampleLaw f n) ≤ M k * √(w/n)^k := by
  obtain ⟨M, hM, hw⟩ := window_all
  obtain ⟨B, hB, hwin⟩ := exists_window hf
  refine ⟨fun k => √(B+1)^k * M k, fun k => mul_nonneg (by positivity) (hM k),
    fun n hn w hnw c hc k => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw0 : 0 < w := pos_of_mul_pos_right (by linarith) hn0.le
  obtain ⟨p, q, hp, hpq, hq, hP, hmem⟩ := hwin c hc w hw0
  obtain ⟨Q, hQ, hQ0, hmom, hall⟩ := hw f hf n hn p q hp hpq hq
  have h1 : √(n * (prim f q - prim f p) + 1) / n ≤ √(B+1) * √(w/n) := by
    rw [div_le_iff₀ hn0, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    have h2 : n * (prim f q - prim f p) ≤ n*(B*w) := mul_le_mul_of_nonneg_left hP hn0.le
    calc _ ≤ B*(n*w) + n*w := by linarith
      _ = _ := by field_simp
  have h2 : ∀ᵐ X ∂sampleLaw f n, dev f X w c ^ k ≤ (√(B+1) * √(w/n))^k * Q X ^ k := by
    filter_upwards [hall] with X hX
    rw [← mul_pow]
    refine pow_le_pow_left₀ dev_nonneg (dev_le hc hw0.le fun y hy z hz => ?_) k
    refine (hX y (hmem y hy) z (hmem z hz)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h1 (hQ0 X)
  have hi : Integrable (fun X => dev f X w c ^ k) (sampleLaw f n) :=
    ((hmom k).1.const_mul _).mono' ((dev_measurable_left hf w c).pow_const k).aestronglyMeasurable
      (by filter_upwards [h2] with X hX
          rwa [Real.norm_of_nonneg (pow_nonneg dev_nonneg k)])
  refine ⟨hi, (integral_mono_ae hi ((hmom k).1.const_mul _) h2).trans ?_⟩
  rw [integral_const_mul, mul_pow]
  calc _ ≤ √(B+1)^k * √(w/n)^k * M k := mul_le_mul_of_nonneg_left (hmom k).2 (by positivity)
    _ = _ := by ring

/-- The version of `dev_moment` with a factor, as an upper integral. -/
theorem dev_lintegral (hf : H1Density f) : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ l w : ℝ, 1 ≤ n*l → l ≤ w → w ≤ 2*l → ∀ c ∈ Icc (0:ℝ) 1, ∀ k : ℕ, ∀ A : ℝ, 0 ≤ A →
      ∫⁻ X, ENNReal.ofReal (A * dev f X w c ^ k) ∂sampleLaw f n ≤
        ENNReal.ofReal (A * (M k * √(l/n)^k)) := by
  obtain ⟨M, hM, h⟩ := dev_moment hf
  refine ⟨fun k => 2^k * M k, fun k => mul_nonneg (by positivity) (hM k),
    fun n hn l w hnl hlw hwl c hc k A hA => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h1, h2⟩ := h n hn w (hnl.trans (mul_le_mul_of_nonneg_left hlw hn0.le)) c hc k
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.const_mul A)
    (ae_of_all _ fun X => mul_nonneg hA (pow_nonneg dev_nonneg k)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h2.trans ?_) hA)
  have h3 : √(w/n) ≤ 2 * √(l/n) := by
    have h0 : 0 < l := pos_of_mul_pos_right (by linarith) hn0.le
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  calc M k * √(w/n)^k ≤ M k * (2 * √(l/n))^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 k) (hM k)
    _ = _ := by rw [mul_pow]; ring

/-- The term of R for one length l. The window may be up to twice as long. -/
def term (f : ℝ → ℝ) (X : Fin n → ℝ) (ε l w c : ℝ) : ℝ :=
  if ε/2 ≤ dev f X w c then 8/l * dev f X w c else 0

theorem term_measurable (hf : H1Density f) (ε l w c : ℝ) :
    Measurable fun X : Fin n → ℝ => term f X ε l w c :=
  Measurable.ite (measurableSet_le measurable_const (dev_measurable_left hf w c))
    ((dev_measurable_left hf w c).const_mul _) measurable_const

/-- The k-th moment of one term of R. For l ≥ 1/n it decreases geometrically away from l = nε². -/
theorem term_moment (hf : H1Density f) {k : ℕ} (hk : 2 ≤ k) : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, N₀ ≤ n*ε → ∀ l w : ℝ, 0 < l → l ≤ w → w ≤ 2*l → ∀ c ∈ Icc (0:ℝ) 1,
      (1 ≤ n*l → ∫⁻ X, ENNReal.ofReal (term f X ε l w c ^ k) ∂sampleLaw f n ≤
        ENNReal.ofReal (C * (1/(n*ε))^k * tent (l/(n*ε^2)))) ∧
      (n*l ≤ 1 → ∫⁻ X, ENNReal.ofReal (term f X ε l w c ^ k) ∂sampleLaw f n ≤
        ENNReal.ofReal (C * (1/(n*ε))^k * (n*l)^2)) := by
  obtain ⟨M, hM, h1⟩ := dev_lintegral hf
  obtain ⟨C₁, N₀, hC₁, hN₀, h2⟩ := dev_short_moment hf k
  have a1 : 0 ≤ 8^k * M k := mul_nonneg (by positivity) (hM k)
  have a2 : 0 ≤ 64^k * M (4*k) := mul_nonneg (by positivity) (hM _)
  have a3 : 0 ≤ 8^k * C₁ * 2^(2*k+2) := by positivity
  refine ⟨8^k * M k + 64^k * M (4*k) + 8^k * C₁ * 2^(2*k+2), N₀, by linarith, hN₀,
    fun n hn ε hε l w hl hlw hwl c hc => ⟨fun hnl => ?_, fun hnl => ?_⟩⟩
  all_goals
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnε : 0 < n*ε := by linarith
    have hε0 : 0 < ε := pos_of_mul_pos_right hnε hn0.le
    have hP : 0 ≤ (1/(n*ε))^k := by positivity
  · have hs : 0 < l/(n*ε^2) := by positivity
    rcases le_total 1 (l/(n*ε^2)) with hs1 | hs1
    · -- long windows: the k-th moment
      have h3 := h1 n hn l w hnl hlw hwl c hc k ((8/l)^k) (by positivity)
      refine (lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_).trans
        (h3.trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [← mul_pow, term]
        split_ifs
        · exact le_rfl
        · rw [zero_pow (by omega)]
          exact pow_nonneg (mul_nonneg (by positivity) dev_nonneg) k
      · have ht : tent (l/(n*ε^2)) = 1/(l/(n*ε^2)) := min_eq_right
          (((div_le_one hs).2 hs1).trans hs1)
        let τ := n*ε*√(l/n)/l
        have hτ : τ^2 = 1/(l/(n*ε^2)) := by
          simp only [τ]
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
        have hτ0 : 0 ≤ τ := by positivity
        have hτ1 : τ ≤ 1 := by
          rw [← sq_le_one_iff₀ hτ0, hτ, div_le_one hs]; exact hs1
        have e1 : (8/l)^k * (M k * √(l/n)^k) = 8^k * M k * (1/(n*ε))^k * τ^k := by
          have : 8/l * √(l/n) = 8 * (1/(n*ε)) * τ := by simp only [τ]; field_simp
          calc _ = M k * (8/l * √(l/n))^k := by rw [mul_pow]; ring
            _ = _ := by rw [this, mul_pow, mul_pow]; ring
        rw [e1, ht, ← hτ]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hP)
          (pow_le_pow_of_le_one hτ0 hτ1 hk) (by positivity) (by positivity)
    · -- short windows: the 4k-th moment
      have h3 := h1 n hn l w hnl hlw hwl c hc (4*k) ((8/l)^k * (2/ε)^(3*k)) (by positivity)
      refine (lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_).trans
        (h3.trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [term]
        split_ifs with h5
        · have h6 : 1 ≤ 2/ε * dev f X w c := by
            rw [div_mul_eq_mul_div, one_le_div hε0]; linarith
          calc _ ≤ (8/l * dev f X w c)^k * (2/ε * dev f X w c)^(3*k) :=
                le_mul_of_one_le_right (pow_nonneg (mul_nonneg (by positivity) dev_nonneg) k)
                  (one_le_pow₀ h6)
            _ = _ := by rw [show 4*k = k + 3*k by omega, pow_add, mul_pow, mul_pow]; ring
        · rw [zero_pow (by omega)]
          exact mul_nonneg (by positivity) (pow_nonneg dev_nonneg _)
      · have ht : tent (l/(n*ε^2)) = l/(n*ε^2) := min_eq_left
          (hs1.trans ((one_le_div hs).2 hs1))
        have e0 : √(l/n)^4 = (l/n)^2 := by
          rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
        have e1 : (8/l)^k * (2/ε)^(3*k) * (M (4*k) * √(l/n)^(4*k)) =
            64^k * M (4*k) * (1/(n*ε))^k * (l/(n*ε^2))^k := by
          have : 8/l * (2/ε)^3 * √(l/n)^4 = 64 * (1/(n*ε)) * (l/(n*ε^2)) := by
            rw [e0]; field_simp; norm_num
          calc _ = M (4*k) * (8/l * (2/ε)^3 * √(l/n)^4)^k := by
                rw [mul_pow, mul_pow, pow_mul (2/ε), pow_mul (√(l/n))]; ring
            _ = _ := by rw [this, mul_pow, mul_pow]; ring
        rw [e1, ht]
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hP) ?_ (by positivity)
          (by positivity)
        exact pow_le_of_le_one hs.le hs1 (by omega)
  · have h3 := h2 n (by omega) ε hε w (hl.trans_le hlw)
      ((mul_le_mul_of_nonneg_left hwl hn0.le).trans (by linarith)) c hc
    have h4 (X : Fin n → ℝ) : ENNReal.ofReal (term f X ε l w c ^ k) = ENNReal.ofReal ((8/l)^k) *
        ENNReal.ofReal (if ε/2 ≤ dev f X w c then dev f X w c ^ k else 0) := by
      rw [← ENNReal.ofReal_mul (by positivity), term]
      split_ifs
      · rw [mul_pow]
      · rw [zero_pow (by omega), mul_zero]
    simp only [h4]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h3 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : 0 < n*l := by positivity
    have h5 : (n*w)^(2*k+2) ≤ 2^(2*k+2) * ((n*l)^k * (n*l)^2) := by
      have hw0 := hl.trans_le hlw
      calc _ ≤ (2*(n*l))^(2*k+2) := pow_le_pow_left₀ (by positivity)
            (by linarith [mul_le_mul_of_nonneg_left hwl hn0.le]) _
        _ = 2^(2*k+2) * ((n*l)^k * (n*l)^2 * (n*l)^k) := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy.le hnl)) (by positivity)
    have e1 : (8/l)^k * (1/(n:ℝ))^k * (n*l)^k = 8^k := by
      rw [← mul_pow, ← mul_pow]; congr 1; field_simp
    calc _ ≤ (8/l)^k * (C₁ * ((1/n)^k * (1/(n*ε))^k * (2^(2*k+2) * ((n*l)^k * (n*l)^2)))) := by
          gcongr
      _ = ((8/l)^k * (1/(n:ℝ))^k * (n*l)^k) * C₁ * 2^(2*k+2) * (1/(n*ε))^k * (n*l)^2 := by ring
      _ ≤ _ := by
          rw [e1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP)
            (by positivity)

/-- The k-th moment of one term of R_h. It decreases geometrically above l = h. -/
theorem far_moment (hf : H1Density f) {k : ℕ} (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ h l w : ℝ, 1 ≤ n*h → h ≤ l → l ≤ w → w ≤ 2*l → ∀ c ∈ Icc (0:ℝ) 1,
      ∫⁻ X, ENNReal.ofReal ((2/l * dev f X w c) ^ k) ∂sampleLaw f n ≤
        ENNReal.ofReal (C * √(1/(n*h))^k * tent (l/h)) := by
  obtain ⟨M, hM, h1⟩ := dev_lintegral hf
  refine ⟨2^k * M k, mul_nonneg (by positivity) (hM k), fun n hn h l w hnh hhl hlw hwl c hc => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := pos_of_mul_pos_right (by linarith) hn0.le
  have hl : 0 < l := hh.trans_le hhl
  have h3 := h1 n hn l w (hnh.trans (mul_le_mul_of_nonneg_left hhl hn0.le)) hlw hwl c hc k
    ((2/l)^k) (by positivity)
  simp only [mul_pow]
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs1 : 1 ≤ l/h := (one_le_div hh).2 hhl
  have hs : 0 < l/h := by positivity
  have ht : tent (l/h) = √(h/l)^2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact (min_eq_right (((div_le_one hs).2 hs1).trans hs1)).trans (one_div_div l h)
  have e1 : 2/l * √(l/n) = 2 * √(1/(n*h)) * √(h/l) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity), show 1/(n*h)*(h/l) = (l/n)/l^2 by field_simp,
      Real.sqrt_div (x := l/n) (by positivity) (l^2), Real.sqrt_sq hl.le]
    ring
  have h4 : √(h/l) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hl).2 hhl)
  calc _ = M k * (2/l * √(l/n))^k := by rw [mul_pow]; ring
    _ = 2^k * M k * √(1/(n*h))^k * √(h/l)^k := by rw [e1, mul_pow, mul_pow]; ring
    _ ≤ _ := by
      rw [ht]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (Real.sqrt_nonneg _) h4 hk)
        (mul_nonneg (mul_nonneg (by positivity) (hM k)) (by positivity))

/-- A variable below a dominating variable inherits its k-th moment. -/
theorem moment_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y K : Ω → ℝ} {k : ℕ} {S : ℝ}
    (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hK : Integrable (fun ω => K ω ^ k) μ)
    (hS : (∫ ω, K ω ^ k ∂μ) ≤ S) (h : ∀ᵐ ω ∂μ, Y ω ≤ K ω) :
    Integrable (fun ω => Y ω ^ k) μ ∧ (∫ ω, Y ω ^ k ∂μ) ≤ S := by
  have h1 : ∀ᵐ ω ∂μ, Y ω ^ k ≤ K ω ^ k := by
    filter_upwards [h] with ω hω using pow_le_pow_left₀ (hY0 ω) hω k
  have hi : Integrable (fun ω => Y ω ^ k) μ := hK.mono' (hY.pow_const k).aestronglyMeasurable (by
    filter_upwards [h1] with ω hω
    rwa [Real.norm_of_nonneg (pow_nonneg (hY0 ω) k)])
  exact ⟨hi, (integral_mono_ae hi hK h1).trans hS⟩

theorem half_pow_pos (i : ℕ) : (0:ℝ) < (1/2)^i := by positivity

/-- **Lemma 1 for R.** E R(x)^k ≤ C (nε)^{-k}, uniformly in x. -/
theorem noise_moment (hf : H1Density f) {k : ℕ} (hk : 2 ≤ k) : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, N₀ ≤ n*ε → ∀ x ∈ Icc (0:ℝ) 1,
      Integrable (fun X => noise f X ε x ^ k) (sampleLaw f n) ∧
        (∫ X, noise f X ε x ^ k ∂sampleLaw f n) ≤ C * (1/(n*ε))^k := by
  obtain ⟨C, N₀, hC, hN₀, h⟩ := term_moment hf hk
  refine ⟨8*C, N₀, by linarith, hN₀, fun n hn ε hε x hx => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnε : 0 < n*ε := by linarith
  have hε0 : 0 < ε := pos_of_mul_pos_right hnε hn0.le
  let D := C * (1/(n*ε))^k
  have hD : 0 ≤ D := by positivity
  have hsum : ∑' i : ℕ, ∫⁻ X, ENNReal.ofReal (term f X ε ((1/2)^i) ((1/2)^i) x ^ k) ∂sampleLaw f n ≤
      ENNReal.ofReal (8*D) := by
    have h1 (i : ℕ) : ∫⁻ X, ENNReal.ofReal (term f X ε ((1/2)^i) ((1/2)^i) x ^ k) ∂sampleLaw f n ≤
        ENNReal.ofReal (D * tent (1/(n*ε^2) * (1/2)^i)) + ENNReal.ofReal (D * tent (n * (1/2)^i)) := by
      obtain ⟨h2, h3⟩ := h n hn ε hε ((1/2)^i) ((1/2)^i) (half_pow_pos i) le_rfl
        (by linarith [half_pow_pos i]) x hx
      rcases le_total 1 ((n:ℝ)*(1/2)^i) with h4 | h4
      · refine (h2 h4).trans (le_add_of_le_left (le_of_eq ?_))
        congr 3; ring
      · refine (h3 h4).trans (le_add_of_le_right (ENNReal.ofReal_le_ofReal ?_))
        refine mul_le_mul_of_nonneg_left ?_ hD
        have h5 : 0 < (n:ℝ)*(1/2)^i := by positivity
        exact le_min (pow_le_of_le_one h5.le h4 two_ne_zero)
          ((pow_le_one₀ h5.le h4).trans ((one_le_div h5).2 h4))
    refine (tsum_le_tsum h1).trans ?_
    rw [tsum_add, show 8*D = 4*D + 4*D by ring, ENNReal.ofReal_add (by linarith) (by linarith)]
    exact add_le_add (tent_tsum hD (by positivity)) (tent_tsum hD hn0)
  obtain ⟨K, -, -, hK, hS, hall⟩ := sup_moment (fun i => term_measurable hf ε _ _ x) (by omega)
    (by linarith) hsum
  refine moment_of_le ?_ (fun _ => noise_nonneg) hK (hS.trans_eq (by simp only [D]; ring))
    (by filter_upwards [hall] with X hX using ciSup_le hX)
  have h6 : Measurable fun X : Fin n → ℝ => (X, x) := measurable_prodMk_right
  have h7 := (noise_measurable (n := n) hf ε).comp h6
  simpa only [Function.comp_def] using h7

/-- **Lemma 1 for R_h.** E R_h(x)^k ≤ C (nh)^{-k/2} for h ≥ 1/n, uniformly in x. -/
theorem farNoise_moment (hf : H1Density f) {k : ℕ} (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ h : ℝ, 1 ≤ n*h → ∀ x ∈ Icc (0:ℝ) 1,
      Integrable (fun X => farNoise f X h x ^ k) (sampleLaw f n) ∧
        (∫ X, farNoise f X h x ^ k ∂sampleLaw f n) ≤ C * √(1/(n*h))^k := by
  obtain ⟨C, hC, hfar⟩ := far_moment hf hk
  refine ⟨4*C, by linarith, fun n hn h hnh x hx => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := pos_of_mul_pos_right (by linarith) hn0.le
  let D := C * √(1/(n*h))^k
  have hD : 0 ≤ D := by positivity
  let a (i : ℕ) (X : Fin n → ℝ) := if h ≤ (1/2)^i then 2/(1/2)^i * dev f X ((1/2)^i) x else 0
  have hsum : ∑' i : ℕ, ∫⁻ X, ENNReal.ofReal (a i X ^ k) ∂sampleLaw f n ≤
      ENNReal.ofReal (4*D) := by
    refine (tsum_le_tsum fun i => ?_).trans (tent_tsum hD (one_div_pos.2 hh))
    simp only [a]
    split_ifs with h1
    · refine (hfar n hn h _ _ hnh h1 le_rfl (by linarith [half_pow_pos i]) x hx).trans_eq ?_
      congr 3; ring
    · simp [zero_pow (show k ≠ 0 by omega)]
  have ham (i : ℕ) : Measurable (a i) := by
    simp only [a]
    split_ifs
    · exact (dev_measurable_left hf _ x).const_mul _
    · exact measurable_const
  obtain ⟨K, -, -, hK, hS, hall⟩ := sup_moment ham (by omega) (by linarith) hsum
  refine moment_of_le ?_ (fun _ => farNoise_nonneg) hK (hS.trans_eq (by simp only [D]; ring))
    (by filter_upwards [hall] with X hX using ciSup_le hX)
  have h6 : Measurable fun X : Fin n → ℝ => (X, x) := measurable_prodMk_right
  have h7 := (farNoise_measurable (n := n) hf h).comp h6
  simpa only [Function.comp_def] using h7

end OracleCount.TautString
