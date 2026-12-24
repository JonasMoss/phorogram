module

public import TautString.Noise

/-! # Suprema of the noise over x

`noise_sup`, `farNoise_sup`: one variable dominates R(x), or R_h(x), for all x in [0,1]. Its k-th
moment is at most n times the bound at one point. This is the last part of Lemma 1 of the note; the
windows of length l are replaced by windows of length 2l around the multiples of l. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x l w c h : ℝ}

/-! ### Dyadic centers -/

/-- Every point of [0,1] is near a dyadic center. -/
theorem exists_center (hx : x ∈ Icc (0:ℝ) 1) (i : ℕ) : ∃ j : Fin (2^i+1),
    (j:ℝ)*(1/2)^i ∈ Icc (0:ℝ) 1 ∧ (j:ℝ)*(1/2)^i ≤ x ∧ x ≤ (j:ℝ)*(1/2)^i + (1/2)^i := by
  have h2 : (0:ℝ) < 2^i := by positivity
  have he : ((1/2:ℝ))^i = 1/2^i := by rw [one_div, inv_pow, one_div]
  have h1 : ⌊x*2^i⌋₊ ≤ 2^i := by
    have : ⌊x*2^i⌋₊ ≤ ⌊((2^i : ℕ):ℝ)⌋₊ := Nat.floor_le_floor (by
      push_cast; exact mul_le_of_le_one_left h2.le hx.2)
    rwa [Nat.floor_natCast] at this
  have h3 := Nat.floor_le (mul_nonneg hx.1 h2.le)
  have h4 := (Nat.lt_floor_add_one (x*2^i)).le
  have h5 : (⌊x*2^i⌋₊:ℝ)*(1/2)^i ≤ x := by rw [he, mul_one_div, div_le_iff₀ h2]; exact h3
  refine ⟨⟨_, Nat.lt_succ_of_le h1⟩, ⟨by positivity, h5.trans hx.2⟩, h5, ?_⟩
  rw [he, mul_one_div, ← add_div, le_div_iff₀ h2]; exact h4

/-- The number of centers at level i is at most 2/l. -/
theorem center_sum {D b : ℝ} {i : ℕ} {F : Fin (2^i+1) → ℝ≥0∞} (hb : 0 ≤ b)
    (hF : ∀ j, F j ≤ ENNReal.ofReal b) (hD : 2^i * b ≤ D) :
    ∑' j, F j ≤ ENNReal.ofReal (2*D) := by
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hF j).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_right h1 hb]

theorem center_dev (hf : H1Density f) {i : ℕ} {c : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (h1 : c ≤ x) (h2 : x ≤ c + (1/2)^i) :
    dev f X ((1/2)^i) x ≤ dev f X (2*(1/2)^i) c := by
  have := half_pow_pos i
  exact dev_mono hf hx hc this.le (by linarith) (by linarith) (by linarith)

/-- **Lemma 1, supremum of R.** -/
theorem noise_sup (hf : H1Density f) {k : ℕ} (hk : 2 ≤ k) : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, N₀ ≤ n*ε → ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      Integrable (fun X => K X ^ k) (sampleLaw f n) ∧
      (∫ X, K X ^ k ∂sampleLaw f n) ≤ C * n * (1/(n*ε))^k ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ x ∈ Icc (0:ℝ) 1, noise f X ε x ≤ K X := by
  obtain ⟨C, N₀, hC, hN₀, h⟩ := term_moment hf hk
  refine ⟨16*C, N₀, by linarith, hN₀, fun n hn ε hε => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnε : 0 < n*ε := by linarith
  have hε0 : 0 < ε := pos_of_mul_pos_right hnε hn0.le
  let D := C * (1/(n*ε))^k
  have hD : 0 ≤ D := by positivity
  let a (s : Σ i : ℕ, Fin (2^i+1)) (X : Fin n → ℝ) :=
    if (s.2:ℝ)*(1/2)^s.1 ∈ Icc (0:ℝ) 1 then
      term f X ε ((1/2)^s.1) (2*(1/2)^s.1) ((s.2:ℝ)*(1/2)^s.1) else 0
  have ham (s) : Measurable (a s) := by
    simp only [a]
    split_ifs
    · exact term_measurable hf _ _ _ _
    · exact measurable_const
  have hsum : ∑' s, ∫⁻ X, ENNReal.ofReal (a s X ^ k) ∂sampleLaw f n ≤
      ENNReal.ofReal (16*(n*D)) := by
    refine (tsum_sigma fun i (j : Fin (2^i+1)) =>
      ∫⁻ X, ENNReal.ofReal (a ⟨i, j⟩ X ^ k) ∂sampleLaw f n).trans_le ?_
    have h1 (i : ℕ) : ∑' j : Fin (2^i+1), ∫⁻ X, ENNReal.ofReal (a ⟨i, j⟩ X ^ k) ∂sampleLaw f n ≤
        ENNReal.ofReal (2*(n*D) * tent (1/(n*ε^2) * (1/2)^i)) +
          ENNReal.ofReal (2*(n*D) * tent (n * (1/2)^i)) := by
      have hl := half_pow_pos i
      have he : (2:ℝ)^i * (1/2)^i = 1 := by rw [← mul_pow]; norm_num
      have h2 : (0:ℝ) < 2^i := by positivity
      have hcase (j : Fin (2^i+1)) {S : ℝ} (hS : (j:ℝ)*(1/2)^i ∈ Icc (0:ℝ) 1 →
          ∫⁻ X, ENNReal.ofReal (term f X ε ((1/2)^i) (2*(1/2)^i) ((j:ℝ)*(1/2)^i) ^ k)
            ∂sampleLaw f n ≤ ENNReal.ofReal S) :
          ∫⁻ X, ENNReal.ofReal (a ⟨i, j⟩ X ^ k) ∂sampleLaw f n ≤ ENNReal.ofReal S := by
        simp only [a]
        split_ifs with hj
        · exact hS hj
        · simp [zero_pow (show k ≠ 0 by omega)]
      have hbd (j : Fin (2^i+1)) (hj : (j:ℝ)*(1/2)^i ∈ Icc (0:ℝ) 1) :=
        h n hn ε hε ((1/2)^i) (2*(1/2)^i) hl (by linarith) le_rfl _ hj
      rcases le_total 1 ((n:ℝ)*(1/2)^i) with h4 | h4
      · have ht : 0 ≤ tent ((1/2)^i/(n*ε^2)) := tent_nonneg (by positivity)
        have h5 : (2:ℝ)^i ≤ n := by
          have := mul_le_mul_of_nonneg_left h4 h2.le
          calc (2:ℝ)^i ≤ 2^i*(n*(1/2)^i) := by linarith
            _ = n*(2^i*(1/2)^i) := by ring
            _ = n := by rw [he, mul_one]
        refine (center_sum (b := D * tent ((1/2)^i/(n*ε^2)))
          (D := n*(D * tent ((1/2)^i/(n*ε^2)))) (mul_nonneg hD ht)
          (fun j => hcase j fun hj => (hbd j hj).1 h4)
          (mul_le_mul_of_nonneg_right h5 (mul_nonneg hD ht))).trans
          (le_add_of_le_left (le_of_eq ?_))
        rw [show 1/(n*ε^2) * (1/2)^i = (1/2)^i/(n*ε^2) by ring]
        congr 1; ring
      · have h5 : 0 < (n:ℝ)*(1/2)^i := by positivity
        refine (center_sum (b := D * (n*(1/2)^i)^2) (D := n*(D*(n*(1/2)^i)))
          (by positivity) (fun j => hcase j fun hj => (hbd j hj).2 h4) (le_of_eq ?_)).trans
          (le_add_of_le_right (ENNReal.ofReal_le_ofReal ?_))
        · calc _ = n*(D*(n*(1/2)^i))*(2^i*(1/2)^i) := by ring
            _ = _ := by rw [he, mul_one]
        · have h6 : (n:ℝ)*(1/2)^i ≤ tent (n*(1/2)^i) := le_min le_rfl (h4.trans ((one_le_div h5).2 h4))
          calc _ = 2*(n*D)*(n*(1/2)^i) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    refine (tsum_le_tsum h1).trans ?_
    rw [tsum_add, show 16*(n*D) = 4*(2*(n*D)) + 4*(2*(n*D)) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (tent_tsum (by positivity) (by positivity)) (tent_tsum (by positivity) hn0)
  obtain ⟨K, hK, hK0, hKi, hS, hall⟩ := sup_moment ham (by omega) (by positivity) hsum
  refine ⟨K, hK, hK0, hKi, hS.trans_eq (by simp only [D]; ring), ?_⟩
  filter_upwards [hall] with X hX x hx
  refine ciSup_le fun i => ?_
  obtain ⟨j, hj, h1, h2⟩ := exists_center hx i
  have h3 := center_dev (X := X) hf hx hj h1 h2
  have h4 := hX ⟨i, j⟩
  simp only [a, ite_eq_left hj, term] at h4
  split_ifs with h5
  · rw [ite_eq_left (h5.trans h3)] at h4
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
  · exact hK0 X

/-- **Lemma 1, supremum of R_h.** -/
theorem farNoise_sup (hf : H1Density f) {k : ℕ} (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ h : ℝ, 1 ≤ n*h → ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      Integrable (fun X => K X ^ k) (sampleLaw f n) ∧
      (∫ X, K X ^ k ∂sampleLaw f n) ≤ C * n * √(1/(n*h))^k ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ x ∈ Icc (0:ℝ) 1, farNoise f X h x ≤ K X := by
  obtain ⟨C, hC, hfar⟩ := far_moment hf hk
  refine ⟨8*C, by linarith, fun n hn h hnh => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := pos_of_mul_pos_right (by linarith) hn0.le
  let D := C * √(1/(n*h))^k
  have hD : 0 ≤ D := by positivity
  let a (s : Σ i : ℕ, Fin (2^i+1)) (X : Fin n → ℝ) :=
    if h ≤ (1/2)^s.1 ∧ (s.2:ℝ)*(1/2)^s.1 ∈ Icc (0:ℝ) 1 then
      2/(1/2)^s.1 * dev f X (2*(1/2)^s.1) ((s.2:ℝ)*(1/2)^s.1) else 0
  have ham (s) : Measurable (a s) := by
    simp only [a]
    split_ifs
    · exact (dev_measurable_left hf _ _).const_mul _
    · exact measurable_const
  have hsum : ∑' s, ∫⁻ X, ENNReal.ofReal (a s X ^ k) ∂sampleLaw f n ≤
      ENNReal.ofReal (8*(n*D)) := by
    refine (tsum_sigma fun i (j : Fin (2^i+1)) =>
      ∫⁻ X, ENNReal.ofReal (a ⟨i, j⟩ X ^ k) ∂sampleLaw f n).trans_le ?_
    refine (tsum_le_tsum fun i => ?_).trans ((tent_tsum (D := 2*(n*D)) (by positivity)
      (one_div_pos.2 hh)).trans_eq (by congr 1; ring))
    have hl := half_pow_pos i
    have ht : 0 ≤ tent ((1/2)^i/h) := tent_nonneg (by positivity)
    by_cases h1 : h ≤ (1/2)^i
    · have he : (2:ℝ)^i * (1/2)^i = 1 := by rw [← mul_pow]; norm_num
      have h5 : (2:ℝ)^i ≤ n := by
        have h2 : (0:ℝ) < 2^i := by positivity
        have := mul_le_mul_of_nonneg_left (hnh.trans (mul_le_mul_of_nonneg_left h1 hn0.le)) h2.le
        calc (2:ℝ)^i ≤ 2^i*(n*(1/2)^i) := by linarith
          _ = n*(2^i*(1/2)^i) := by ring
          _ = n := by rw [he, mul_one]
      refine (center_sum (b := D * tent ((1/2)^i/h)) (D := n*(D * tent ((1/2)^i/h)))
        (mul_nonneg hD ht) (fun j => ?_)
        (mul_le_mul_of_nonneg_right h5 (mul_nonneg hD ht))).trans_eq ?_
      · simp only [a, h1, true_and]
        split_ifs with hj
        · exact hfar n hn h _ _ hnh h1 (by linarith) le_rfl _ hj
        · simp [zero_pow (show k ≠ 0 by omega)]
      · rw [show 1/h * (1/2)^i = (1/2)^i/h by ring]
        congr 1; ring
    · have h2 (j : Fin (2^i+1)) (X : Fin n → ℝ) : a ⟨i, j⟩ X = 0 := ite_eq_right fun h => h1 h.1
      simp [h2, zero_pow (show k ≠ 0 by omega)]
  obtain ⟨K, hK, hK0, hKi, hS, hall⟩ := sup_moment ham (by omega) (by positivity) hsum
  refine ⟨K, hK, hK0, hKi, hS.trans_eq (by simp only [D]; ring), ?_⟩
  filter_upwards [hall] with X hX x hx
  refine ciSup_le fun i => ?_
  split_ifs with h5
  · obtain ⟨j, hj, h1, h2⟩ := exists_center hx i
    have h4 := hX ⟨i, j⟩
    simp only [a, ite_eq_left (And.intro h5 hj)] at h4
    exact (mul_le_mul_of_nonneg_left (center_dev hf hx hj h1 h2) (by positivity)).trans h4
  · exact hK0 X

end OracleCount.TautString
