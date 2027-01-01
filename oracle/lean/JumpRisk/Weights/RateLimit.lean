module

public import JumpRisk.Weights.Rate

/-! # The Hellinger risk of the average over all trees is o(n^{-2/3}) -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

variable {f : ℝ → ℝ} {θ c M α : ℝ}

/-- The scaled Hellinger risk. -/
def hellRisk (α θ : ℝ) (f : ℝ → ℝ) (J : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n:ℝ) ^ (2/3:ℝ) * ∫ X, hell (treeMix α θ (J n) X) (mixed θ f) ∂sampleLaw f n

theorem hellRisk_nonneg (α θ : ℝ) (f : ℝ → ℝ) (J : ℕ → ℕ) (n : ℕ) : 0 ≤ hellRisk α θ f J n :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => hell_nonneg _ _)

/-- The bound for all large n. -/
theorem tree_eventually (s : Setup f θ c M) (hv : BoundedVariationOn (mixed θ f) (Icc 0 1))
    (h0 : 0 < α) (h1 : α < 1) {J : ℕ → ℕ} (hJ : ∀ n, n ≤ 2 ^ J n) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (k : ℕ) (ε : ℝ), 2 * (1/4) ^ k ≤ 1 - θ → 0 < ε → ε ≤ 1 →
      ∀ᶠ n : ℕ in atTop, Integrable (fun X => hell (treeMix α θ (J n) X) (mixed θ f)) (sampleLaw f n) ∧
        hellRisk α θ f J n ≤ K₁ * (ε * 16 ^ k + 64 ^ k / (n / (1-θ)) ^ (1/3:ℝ)) + K₂ * (1/2) ^ k := by
  have hc := s.c0
  have hθ : 0 < 1 - θ := sub_pos.2 s.θ1
  have hθ0 := s.θ0
  set U := variationOnFromTo (mixed θ f) (Icc 0 1) 0
  have hs : Shape (mixed θ f) U c (M+1) :=
    ⟨s.mixed_meas, ctrl_of_bv hv, hc, s.low, fun x _ => s.mixed_le x⟩
  have hV : 0 ≤ U 1 - U 0 := by
    have := hs.var_nonneg le_rfl one_pos (by norm_num); rwa [zero_add] at this
  set V := U 1 - U 0
  have hM : 0 < M + 1 := hc.trans_le hs.le
  set κ := min α (1-α)
  have hκ : 0 < κ := lt_min h0 (sub_pos.2 h1)
  set A₀ := α / (c / 2 * Real.exp (-4))
  have hA : 0 ≤ A₀ := by positivity
  have hE : 0 ≤ errC (M+1) := by unfold errC; positivity
  have hK : 0 ≤ pieceK c (M+1) := Real.log_nonneg (by
    rw [one_le_div (by positivity), div_le_iff₀ (by positivity)]; linarith [hs.le])
  have hK' : 0 ≤ 12 + 54 / c * V := by positivity
  refine ⟨A₀ * (8 + 16 * V ^ 2) / κ, (3 * A₀ * errC (M+1) + 6 * pieceK c (M+1) + 54 +
    (12 + 54 / c * V)) / κ, by positivity, by positivity, fun k ε hk hε hε1 => ?_⟩
  -- the scale I is large
  have hI : ∀ᶠ I : ℕ in atTop, 18 / c * V * I ≤ 2 ^ I := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).const_mul (18/c*V)
    rw [mul_zero] at this
    filter_upwards [this.eventually_le_const one_pos] with I h
    rw [pow_one, ← mul_div_assoc, div_le_one (by positivity)] at h
    exact h
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.1 (hI.and
    (approx hv (g := mixed θ f) (ae_of_all _ fun _ _ => rfl) hε))
  have hr : Tendsto (fun n : ℕ => ((n:ℝ) / (1-θ)) ^ (1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hθ)
  filter_upwards [hr.eventually_ge_atTop (4 ^ k * 2 ^ (I₀ + 1)), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
  set N : ℝ := n / (1-θ) with hNd
  have hN : 0 < N := by positivity
  set r := N ^ (1/3:ℝ) with hrd
  have hr0 : 0 < r := by positivity
  have hrN : N = r ^ 3 := by
    rw [hrd, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
  have e4 : (1/4:ℝ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
  have hx : 2 ^ (I₀ + 1) ≤ (1/4) ^ k * r := by
    calc (2:ℝ) ^ (I₀+1) = (1/4) ^ k * (4 ^ k * 2 ^ (I₀+1)) := by rw [← mul_assoc, e4, one_mul]
      _ ≤ _ := by gcongr
  obtain ⟨I, i1, i2⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans hx) (one_lt_two (α := ℝ))
  have hII : I₀ ≤ I := by
    have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (hx.trans_lt i2)
    omega
  obtain ⟨g1, T, t1, t2⟩ := hI₀ I hII
  have hp : (0:ℝ) < 2 ^ I := by positivity
  -- the refined tree
  obtain ⟨T', l1, l2, l3⟩ := refine_exists hs (w₀ := (1/2) ^ (3*I)) (by positivity)
    (le_refl V) (3*I) T 0 1 _ le_rfl (by norm_num) (by rw [← mul_pow]; norm_num) t2
  have h8 : (1:ℝ) / 4 ≤ 1 := by norm_num
  have hd1 : (1/4:ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) h8
  have hd3 : ((1/4:ℝ) ^ k) ^ 3 ≤ (1/4) ^ k := pow_le_of_le_one (by positivity) hd1 (by norm_num)
  have hdeep : (2:ℝ) ^ (3*I) ≤ (1/4) ^ k * N := by
    calc (2:ℝ) ^ (3*I) = (2 ^ I) ^ 3 := by rw [mul_comm, pow_mul]
      _ ≤ ((1/4) ^ k * r) ^ 3 := by gcongr
      _ = ((1/4) ^ k) ^ 3 * N := by rw [mul_pow, hrN]
      _ ≤ _ := by gcongr
  have hd : (2:ℝ) ^ (3*I) ≤ N := hdeep.trans (mul_le_of_le_one_left hN.le hd1)
  have hJn : 3*I + 1 ≤ J n := by
    have h2 : (2:ℝ) ^ (3*I+1) ≤ 2 ^ J n := by
      calc (2:ℝ) ^ (3*I+1) = 2 * 2 ^ (3*I) := by rw [pow_succ']
        _ ≤ 2 * ((1/4) ^ k * N) := by gcongr
        _ = 2 * (1/4) ^ k * N := by ring
        _ ≤ (1-θ) * N := by gcongr
        _ = n := by rw [hNd]; field_simp
        _ ≤ _ := by exact_mod_cast hJ n
    exact (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h2
  obtain ⟨j1, j2⟩ := tree_bound (I := I) s hs h0 h1 l2 hd hJn
  refine ⟨j1, ?_⟩
  rw [← hNd] at j2
  rw [zero_add] at l1 l3
  have hL : (T'.leaves : ℝ) ≤ 3 * 2 ^ I := by
    have : 6 / c * V * (3*I : ℕ) = 18 / c * V * I := by push_cast; ring
    have : ε * 2 ^ I ≤ 2 ^ I := mul_le_of_le_one_left hp.le hε1
    linarith
  have hb := scaled_bound (k := k) (V := V) (A₀ := A₀) (E₀ := errC (M+1)) (K := pieceK c (M+1))
    (K' := 12 + 54 / c * V) (ε := ε) (e := err (mixed θ f) T' 0 1) hr0 hp hrN i1
    (i2.trans_eq (pow_succ' _ _)) hL (l3.trans_eq (by
      rw [mul_comm 3 I, pow_mul]
      simp only [one_div, inv_pow]
      ring)) hA hE hK hK' hε.le
  have hnr : (n:ℝ) ^ (2/3:ℝ) ≤ r ^ 2 := by
    rw [hrd, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    refine (Real.rpow_le_rpow hn0'.le (?_ : (n:ℝ) ≤ N) (by norm_num)).trans_eq (by norm_num)
    rw [hNd, le_div_iff₀ hθ]; nlinarith
  set E := ∫ X, hell (treeMix α θ (J n) X) (mixed θ f) ∂sampleLaw f n
  have hE0 : 0 ≤ E := integral_nonneg fun _ => hell_nonneg _ _
  have h5 := (mul_le_mul_of_nonneg_left j2 (by positivity : 0 ≤ r ^ 2)).trans hb
  rw [show r ^ 2 * (κ * E) = κ * (r ^ 2 * E) by ring] at h5
  have h6 : hellRisk α θ f J n ≤ r ^ 2 * E := mul_le_mul_of_nonneg_right hnr hE0
  refine h6.trans (le_of_mul_le_mul_left (h5.trans ?_) hκ)
  have h7 : κ * (A₀ * (8 + 16 * V ^ 2) / κ * (ε * 16 ^ k + 64 ^ k / r) +
      (3 * A₀ * errC (M+1) + 6 * pieceK c (M+1) + 54 + (12 + 54 / c * V)) / κ * (1/2) ^ k) =
      A₀ * (8 + 16 * V ^ 2) * (ε * 16 ^ k + 64 ^ k / r) +
      (3 * A₀ * errC (M+1) + 6 * pieceK c (M+1) + 54 + (12 + 54 / c * V)) * (1/2) ^ k := by
    field_simp
  rw [h7]
  refine add_le_add_left ?_ _
  rw [mul_assoc A₀]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have q1 : 0 ≤ 16 * V ^ 2 * (ε * 16 ^ k) := by positivity
  have q2 : 0 ≤ 8 * ((64:ℝ) ^ k / r) := by positivity
  have q3 : 16 * V ^ 2 * 64 ^ k / r = 16 * V ^ 2 * (64 ^ k / r) := by ring
  rw [q3]; linarith

/-- **The Hellinger risk of the average over all trees is o(n^{-2/3}).** -/
theorem tree_rate (s : Setup f θ c M) (hv : BoundedVariationOn (mixed θ f) (Icc 0 1))
    (h0 : 0 < α) (h1 : α < 1) {J : ℕ → ℕ} (hJ : ∀ n, n ≤ 2 ^ J n) :
    (∀ᶠ n : ℕ in atTop,
      Integrable (fun X => hell (treeMix α θ (J n) X) (mixed θ f)) (sampleLaw f n)) ∧
    Tendsto (hellRisk α θ f J) atTop (𝓝 0) := by
  obtain ⟨K₁, K₂, k1, k2, h⟩ := tree_eventually s hv h0 h1 hJ
  have hθ : 0 < 1 - θ := sub_pos.2 s.θ1
  have hpow (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (C ζ : ℝ) (hζ : 0 < ζ) :
      ∀ᶠ k : ℕ in atTop, C * q ^ k ≤ ζ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul C
    rw [mul_zero] at this
    exact this.eventually_le_const hζ
  constructor
  · obtain ⟨k, hk⟩ := (hpow (1/4) (by norm_num) (by norm_num) 2 (1-θ) hθ).exists
    exact (h k 1 hk one_pos le_rfl).mono fun n hn => hn.1
  · refine Metric.tendsto_nhds.2 fun ζ hζ => ?_
    obtain ⟨k, hk, hk2⟩ := ((hpow (1/4) (by norm_num) (by norm_num) 2 (1-θ) hθ).and
      (hpow (1/2) (by norm_num) (by norm_num) K₂ (ζ/4) (by positivity))).exists
    have hq : 0 < K₁ * 16 ^ k + 1 := by positivity
    have hr : Tendsto (fun n : ℕ => K₁ * 64 ^ k / ((n:ℝ) / (1-θ)) ^ (1/3:ℝ)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop ((tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const hθ)) _
    filter_upwards [h k (min 1 (ζ / 4 / (K₁ * 16 ^ k + 1))) hk (by positivity) (min_le_left _ _),
      hr.eventually_le_const (by positivity : (0:ℝ) < ζ/4)] with n ⟨_, h2⟩ h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hellRisk_nonneg _ _ _ _ _)]
    have h4 : K₁ * (min 1 (ζ / 4 / (K₁ * 16 ^ k + 1)) * 16 ^ k) ≤ ζ / 4 := by
      calc _ ≤ K₁ * (ζ / 4 / (K₁ * 16 ^ k + 1) * 16 ^ k) := by gcongr; exact min_le_right _ _
        _ = ζ / 4 * (K₁ * 16 ^ k / (K₁ * 16 ^ k + 1)) := by ring
        _ ≤ ζ / 4 := mul_le_of_le_one_right (by positivity) ((div_le_one hq).2 (by linarith))
    rw [mul_add, ← mul_div_assoc] at h2
    linarith

end OracleCount.JumpRisk.Weights
