module

public import TautString.ErrorBound

/-! # Moments of the error at a point

`error_moment`: a bound for E|s(x) - f(x)|^k from `ErrAt`, for every x. `point_moment`: its limit at
a fixed x that is not an end of a piece of f. The fourth moments are bounded (Lemma 5), and the
second moments are o(n^{-2/3}) where f'(x) = 0. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {ε lo hi : ℕ → ℝ} {x : ℝ} {k : ℕ}

theorem pow_add_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a+b)^k ≤ 2^k*(a^k+b^k) := by
  have h1 : a + b ≤ 2*max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a+b)^k ≤ (2*max a b)^k := by gcongr
    _ = 2^k*(max a b)^k := mul_pow _ _ _
    _ ≤ 2^k*(a^k+b^k) := by
      gcongr
      rcases max_choice a b with h | h <;> rw [h]
      · linarith [pow_nonneg hb k]
      · linarith [pow_nonneg ha k]

theorem pow_add_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (k : ℕ) :
    (a+b+c)^k ≤ 3^k*(a^k+b^k+c^k) := by
  let m := max (max a b) c
  have h1 : a + b + c ≤ 3*m := by
    linarith [le_max_left a b, le_max_right a b, le_max_left (max a b) c, le_max_right (max a b) c]
  have hm : 0 ≤ m := hc.trans (le_max_right _ _)
  calc (a+b+c)^k ≤ (3*m)^k := by gcongr
    _ = 3^k*m^k := mul_pow _ _ _
    _ ≤ 3^k*(a^k+b^k+c^k) := by
      gcongr
      have := pow_nonneg ha k
      have := pow_nonneg hb k
      have := pow_nonneg hc k
      simp only [m]
      rcases max_choice (max a b) c with h | h <;> rw [h]
      · rcases max_choice a b with h | h <;> rw [h] <;> linarith
      · linarith

/-- **The k-th moment of the error at x**, for the scales h of the noise and r of the zones, for radii between a and b. -/
theorem error_moment (hf : H1Density f) (hk : 2 ≤ k) : ∃ C N₀ : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ a b : ℝ, 0 < a → N₀ ≤ n*a → 0 ≤ b → ∀ h : ℝ, 0 < h → 1 ≤ n*h → ∀ r : ℝ, 0 < r →
      1 ≤ n*r → ∀ x ∈ Icc (0:ℝ) 1, ∀ Z : Finset ℝ, ↑Z ⊆ Icc (0:ℝ) 1 → ∀ K Y : (Fin n → ℝ) → ℝ,
      Measurable Y → (∀ X, 0 ≤ Y X) → (∀ X, 0 ≤ K X) →
      Integrable (fun X => K X ^ k) (sampleLaw f n) →
      (∀ᵐ X ∂sampleLaw f n, (∀ q ∈ Z, |x-q| < r → Y X ≤ K X) ∧ ErrAt f Z a b X x (Y X)) →
      Integrable (fun X => Y X ^ k) (sampleLaw f n) ∧ (∫ X, Y X ^ k ∂sampleLaw f n) ≤
        3^k*(modulus f h x ^ k + C*√(1/(n*h))^k + C*(1/(n*a))^k) +
        ∑ q ∈ Z, if |x-q| < r then ∫ X, K X ^ k ∂sampleLaw f n else
          2^k*((2*b)^k + C*√(1/n)^k) / |x-q|^k := by
  have := hf.prob
  obtain ⟨C₁, N₀, hC₁, -, h1⟩ := noise_moment hf hk
  obtain ⟨C₂, hC₂, h2⟩ := farNoise_moment hf hk
  obtain ⟨M, hM, h3⟩ := gapErr_moment hf
  let C := C₁ + C₂ + M k
  have hC : 0 ≤ C := add_nonneg (add_nonneg hC₁ hC₂) (hM k)
  refine ⟨C, N₀, hC, fun n hn a b hε hN hb0 h hh hnh r hr hnr x hx Z hZ K Y hY hY0 hK0 hK hall => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨a1, a2⟩ := h1 n hn a hN x hx
  obtain ⟨b1, b2⟩ := h2 n hn h hnh x hx
  let G (q : ℝ) (X : Fin n → ℝ) : ℝ := gapErr f X (min x q) (max x q)
  have hG (q : ℝ) (hq : q ∈ Z) (hqr : ¬ |x-q| < r) : Integrable (fun X => G q X ^ k) (sampleLaw f n) ∧
      (∫ X, G q X ^ k ∂sampleLaw f n) ≤ C*√(1/n)^k := by
    have hq1 := hZ hq
    have e : max x q - min x q = |x-q| := max_sub_min_eq_abs' x q
    obtain ⟨c1, c2⟩ := h3 n hn (min x q) (max x q) (le_min hx.1 hq1.1) (max_le hx.2 hq1.2)
      (by rw [e]; exact hnr.trans (mul_le_mul_of_nonneg_left (not_lt.mp hqr) hn0.le)) k
    refine ⟨c1, c2.trans ?_⟩
    have h4 : |x-q| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hq1.2], by linarith [hx.2, hq1.1]⟩
    rw [e]
    gcongr
    simp only [C]; linarith
  let W (q : ℝ) (X : Fin n → ℝ) : ℝ := if |x-q| < r then K X ^ k else
    2^k*((2*b)^k + G q X ^ k) / |x-q|^k
  have hW (q : ℝ) (hq : q ∈ Z) : Integrable (W q) (sampleLaw f n) ∧ (∫ X, W q X ∂sampleLaw f n) ≤
      if |x-q| < r then ∫ X, K X ^ k ∂sampleLaw f n else
        2^k*((2*b)^k + C*√(1/n)^k) / |x-q|^k := by
    by_cases hqr : |x-q| < r
    · simp only [W, hqr, ite_true]; exact ⟨hK, le_rfl⟩
    · simp only [W, hqr, ite_false]
      obtain ⟨c1, c2⟩ := hG q hq hqr
      refine ⟨(((integrable_const _).add c1).const_mul _).div_const _, ?_⟩
      rw [integral_div, integral_const_mul, integral_add (integrable_const _) c1, integral_const,
        probReal_univ, one_smul]
      gcongr
  have hW0 (q : ℝ) (X : Fin n → ℝ) : 0 ≤ W q X := by
    have : 0 ≤ G q X := gapErr_nonneg
    simp only [W]; split_ifs
    · exact pow_nonneg (hK0 X) k
    · positivity
  let V (X : Fin n → ℝ) : ℝ :=
    3^k*(modulus f h x ^ k + farNoise f X h x ^ k + noise f X a x ^ k) + ∑ q ∈ Z, W q X
  have hV1 : Integrable (fun X => 3^k*(modulus f h x ^ k + farNoise f X h x ^ k + noise f X a x ^ k))
      (sampleLaw f n) := (((integrable_const _).add b1).add a1).const_mul _
  have hV2 : Integrable (fun X => ∑ q ∈ Z, W q X) (sampleLaw f n) :=
    integrable_finsetSum Z fun q hq => (hW q hq).1
  have hYV : ∀ᵐ X ∂sampleLaw f n, Y X ^ k ≤ V X := by
    filter_upwards [hall] with X ⟨d1, d2⟩
    have hm : 0 ≤ modulus f h x := Real.sqrt_nonneg _
    have hf0 : 0 ≤ farNoise f X h x := farNoise_nonneg
    have hn0 : 0 ≤ noise f X a x := noise_nonneg
    rcases d2 h hh with d3 | ⟨q, hq, d3⟩
    · have := (pow_le_pow_left₀ (hY0 X) d3 k).trans (pow_add_three hm hf0 hn0 k)
      exact this.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hW0 q X))
    · have h5 : Y X ^ k ≤ W q X := by
        by_cases hqr : |x-q| < r
        · simp only [W, hqr, ite_true]; exact pow_le_pow_left₀ (hY0 X) (d1 q hq hqr) k
        · simp only [W, hqr, ite_false]
          rw [le_div_iff₀ (pow_pos (hr.trans_le (not_lt.mp hqr)) k), ← mul_pow]
          exact (pow_le_pow_left₀ (mul_nonneg (hY0 X) (abs_nonneg _)) d3 k).trans
            (pow_add_two (by positivity) gapErr_nonneg k)
      refine h5.trans ((Finset.single_le_sum (fun q _ => hW0 q X) hq).trans
        (le_add_of_nonneg_left (by positivity)))
  have hYi : Integrable (fun X => Y X ^ k) (sampleLaw f n) :=
    (hV1.add hV2).mono' (hY.pow_const k).aestronglyMeasurable (by
      filter_upwards [hYV] with X hX
      rwa [Real.norm_of_nonneg (pow_nonneg (hY0 X) k)])
  refine ⟨hYi, (integral_mono_ae hYi (hV1.add hV2) hYV).trans ?_⟩
  refine (integral_add hV1 hV2).le.trans ?_
  have b3 : Integrable (fun X => modulus f h x ^ k + farNoise f X h x ^ k) (sampleLaw f n) :=
    (integrable_const _).add b1
  rw [integral_const_mul, integral_add b3 a1,
    integral_add (integrable_const _) b1, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun q hq => (hW q hq).1]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (b2.trans ?_))
    (a2.trans ?_)) (by positivity)) (Finset.sum_le_sum fun q hq => (hW q hq).2)
  · gcongr; simp only [C]; linarith [hM k]
  · have : 0 ≤ (n:ℝ)*a := by positivity
    gcongr; simp only [C]; linarith [hM k]

/-! ### Rates -/

theorem rate_noise (hε : Radius ε) : Tendsto (fun n : ℕ => cube n * (1/(n*ε n))) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp hε.large).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hT := cube_pos hn
  have e : (n:ℝ)^(2/3:ℝ) = cube n ^ 2 := by
    rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  simp only [Function.comp, e]
  rw [← cube_pow n, mul_one_div, pow_succ (cube n) 2, mul_right_comm, mul_comm _ (cube n),
    div_mul_cancel_left₀ hT.ne']

theorem rate_root : Tendsto (fun n : ℕ => cube n * √(1/n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (√(cube n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp cube_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hT := cube_pos hn
  have h1 : √(cube n) ^ 2 = cube n := Real.sq_sqrt hT.le
  have h2 : 0 < √(cube n) := Real.sqrt_pos.mpr hT
  have e : √(1/(n:ℝ)) = (√(cube n) ^ 3)⁻¹ := by
    rw [one_div, Real.sqrt_inv]
    congr 1
    refine (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg n) (by positivity)).mpr ?_
    rw [← pow_mul, mul_comm 3 2, pow_mul, h1, cube_pow]
  rw [e]; nth_rewrite 2 [← h1]; field_simp

theorem rate_radius (hε : Radius ε) : Tendsto (fun n : ℕ => cube n * ε n) atTop (𝓝 0) := by
  obtain ⟨c, hc, -, h⟩ := hε.basic
  refine squeeze_zero' (h.mono fun n hn => mul_nonneg (cube_nonneg n) hn.1.le) ?_
    (by have := rate_root.const_mul c; rwa [mul_zero] at this)
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  have h1 : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  have h2 : ε n ≤ c * √(1/n) := by
    rw [one_div, Real.sqrt_inv, ← div_eq_mul_inv, le_div_iff₀ h1]; exact hn.2.2
  calc cube n * ε n ≤ cube n * (c * √(1/n)) := by gcongr; exact cube_nonneg n
    _ = _ := mul_left_comm _ _ _

theorem rate_far {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : 0 < K) :
    cube n * √(1/(n*(K/cube n))) = 1/√K := by
  have hT := cube_pos hn
  have e : 1/(n*(K/cube n)) = (1/cube n)^2 * (1/K) := by
    nth_rewrite 1 [← cube_pow n]; field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div zero_le_one,
    Real.sqrt_one]
  field_simp

theorem rate_modulus (hf : H1Density f) {c K : ℝ} (hd : HasDerivAt (energy f) c x) (hK : 0 < K) :
    Tendsto (fun n : ℕ => cube n * modulus f (K/cube n) x) atTop (𝓝 √(K^2*(2*c))) := by
  have h1 := winEnergy_point hd (unit_tendsto K)
    ((eventually_gt_atTop 0).mono fun n hn => div_pos hK (cube_pos hn))
  refine ((h1.const_mul (K^2)).sqrt).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hT := cube_pos hn
  have hw := winEnergy_nonneg (x := x) hf (div_pos hK hT).le
  have e (a : ℝ) : cube n * √a = √(cube n ^ 2 * a) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]
  rw [modulus, e]
  congr 1; field_simp

/-- **The moments at a fixed point.** -/
theorem point_moment (hf : H1Density f) (hl : Radius lo) (hr' : Radius hi) (hk : 2 ≤ k) {Z : Finset ℝ}
    (hZ : ↑Z ⊆ Icc (0:ℝ) 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, x ∉ Z → ∀ d : ℝ,
      HasDerivAt (energy f) (d^2) x → ∀ K > 0, ∀ Y : (n : ℕ) → (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Measurable (Y n) ∧ (∀ X, 0 ≤ Y n X) ∧
        ∀ᵐ X ∂sampleLaw f n, ErrAt f Z (lo n) (hi n) X x (Y n X)) → ∀ η > 0, ∀ᶠ n in atTop,
      Integrable (fun X => Y n X ^ k) (sampleLaw f n) ∧ cube n ^ k * (∫ X, Y n X ^ k ∂sampleLaw f n) ≤
        3^k*(√(K^2*(2*d^2))^k + C*(1/√K)^k) + η := by
  obtain ⟨C, N₀, hC, h⟩ := error_moment hf hk
  refine ⟨C, hC, fun x hx hxZ d hd K hK Y hY η hη => ?_⟩
  obtain ⟨_, _, _, hεn⟩ := hl.basic
  obtain ⟨_, _, _, hin⟩ := hr'.basic
  -- the distance to Z
  obtain ⟨r, hr, hrZ⟩ : ∃ r > 0, ∀ q ∈ Z, r ≤ |x-q| := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, hq, hmin⟩ := Z.exists_min_image (fun q => |x-q|) hne
      exact ⟨|x-q|, abs_pos.mpr (sub_ne_zero.mpr fun h => hxZ (h ▸ hq)), hmin⟩
  have hk0 : k ≠ 0 := by omega
  let β (n : ℕ) : ℝ := 3^k*((cube n * modulus f (K/cube n) x)^k + C*(1/√K)^k +
    C*(cube n * (1/(n*lo n)))^k) + ∑ q ∈ Z, 2^k*((2*(cube n * hi n))^k + C*(cube n * √(1/n))^k)/|x-q|^k
  have hβ : Tendsto β atTop (𝓝 (3^k*(√(K^2*(2*d^2))^k + C*(1/√K)^k))) := by
    have h1 := (((((rate_modulus hf hd hK).pow k).add_const (C*(1/√K)^k)).add
      (((rate_noise hl).pow k).const_mul C)).const_mul (3^k)).add
      (tendsto_finsetSum Z fun q _ => ((((((rate_radius hr').const_mul 2).pow k).add
        ((rate_root.pow k).const_mul C)).const_mul (2^k)).div_const (|x-q|^k)))
    convert h1 using 2
    simp [hk0]
  have hrn : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)*r :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hr).eventually_ge_atTop 1
  have hhn : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)*(K/cube n) := by
    have h1 : Tendsto (fun n => cube n ^ 2 * K) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp cube_atTop).atTop_mul_const hK
    filter_upwards [h1.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h2 hn
    have hT := cube_pos hn
    refine h2.trans (le_of_eq ?_)
    rw [← cube_pow n]; field_simp
  filter_upwards [hY, hεn, hin, hrn, hhn, hl.eventually_large N₀, eventually_ge_atTop 2,
    hβ.eventually_le_const (lt_add_of_pos_right _ hη)] with n ⟨y1, y2, y3⟩ ⟨e1, _, _⟩ ⟨e2, _, _⟩ hr1 hh1 hN hn hβn
  have hT := cube_pos (show 0 < n by omega)
  obtain ⟨g1, g2⟩ := h n hn (lo n) (hi n) e1 hN.1 e2.le (K/cube n) (by positivity) hh1 r hr hr1 x hx Z hZ
    (fun _ => 0) (Y n) y1 y2 (fun _ => le_rfl) (by simp [hk0]) (y3.mono fun X hX =>
      ⟨fun q hq hqr => absurd hqr (not_lt.mpr (hrZ q hq)), hX⟩)
  refine ⟨g1, le_trans ?_ hβn⟩
  refine (mul_le_mul_of_nonneg_left g2 (by positivity)).trans (le_of_eq ?_)
  simp only [β]
  rw [mul_add, Finset.mul_sum, ← rate_far (show 0 < n by omega) hK]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [ite_eq_right (not_lt.mpr (hrZ q hq))]; ring

end OracleCount.TautString
