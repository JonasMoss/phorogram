module

public import TautString.Near
public import TautString.NoiseSmall
public import TautString.Osc

/-! # The string near a point where F is concave: probability

Section 5 of the note, steps 1 to 4. With high probability the errors of the empirical distribution
function are as small near x as `Near.lean` needs. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x l w c h δ κ η : ℝ}
  {ε : ℕ → ℝ}

/-! ### Three kinds of bad events -/

/-- The error is large somewhere near [u, v] at length l. -/
def Loud (f : ℝ → ℝ) (n : ℕ) (l u v s : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ y ∈ Icc u v, s ≤ dev f X l y}

/-- A union bound over windows and the moment bound (N). -/
theorem loud_prob (hf : H1Density f) {k : ℕ} (hk : 1 ≤ k) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ l : ℝ, 1 ≤ n*l → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ∀ s : ℝ, 0 < s →
      sampleLaw f n (Loud f n l u v s) ≤ ENNReal.ofReal (M * ((v-u)/l+1) * √(l/n)^k / s^k) := by
  obtain ⟨M, hM, h⟩ := dev_cover hf
  refine ⟨M k, hM k, fun n hn l hl u v hu huv hv s hs => ?_⟩
  have := hf.prob
  obtain ⟨K, hK, hK0, hKi, hS, hall⟩ := h n hn l hl u v hu huv hv k hk
  have h1 : sampleLaw f n (Loud f n l u v s) ≤ sampleLaw f n {X | s^k ≤ K X ^ k} := by
    refine measure_mono_ae ?_
    filter_upwards [hall] with X hX hmem
    obtain ⟨y, hy, h2⟩ := hmem
    exact pow_le_pow_left₀ hs.le (h2.trans (hX y hy)) k
  refine h1.trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => pow_nonneg (hK0 X) k) hKi
    (s^k)).trans hS

/-- The numerical core of case (i) of step 2, for two dyadic lengths. -/
theorem tent_bound {P τ : ℝ} (hP : 0 < P) (hτ : 0 < τ) (h : τ^2 ≤ P) :
    P*τ^2/(1+P)^8 ≤ tent P * tent τ := by
  have h0 : 0 < 1 + P := by linarith
  have h1 : 1 ≤ 1 + P := by linarith
  have a1 : P/(1+P)^2 ≤ tent P := by
    refine le_min (div_le_self hP.le (one_le_pow₀ h1)) ?_
    rw [div_le_div_iff₀ (by positivity) hP]; nlinarith
  have hτ1 : τ ≤ 1 + P := by nlinarith [sq_nonneg (τ-1)]
  have a2 : τ^2/(1+P)^6 ≤ tent τ := by
    refine le_min ?_ ?_
    · rw [div_le_iff₀ (by positivity), pow_two]
      exact mul_le_mul_of_nonneg_left (hτ1.trans (le_self_pow₀ h1 (by norm_num))) hτ.le
    · rw [div_le_div_iff₀ (by positivity) hτ, one_mul]
      calc τ^2*τ = τ^3 := by ring
        _ ≤ (1+P)^3 := pow_le_pow_left₀ hτ.le hτ1 3
        _ ≤ (1+P)^6 := pow_le_pow_right₀ h1 (by norm_num)
  calc _ = P/(1+P)^2 * (τ^2/(1+P)^6) := by field_simp
    _ ≤ _ := mul_le_mul a1 a2 (by positivity) (tent_nonneg hP)

/-- An error of size ε + κlb at length l within 2b of x, for some dyadic l ≤ b. -/
def ScaleBad (f : ℝ → ℝ) (n : ℕ) (ε x κ : ℝ) : Set (Fin n → ℝ) :=
  ⋃ i : ℕ, ⋃ j : ℕ, ⋃ (_ : j ≤ i) (_ : 1 ≤ n*(1/2:ℝ)^i),
    Loud f n ((1/2)^i) (max 0 (x-2*(1/2)^j)) (min 1 (x+2*(1/2)^j)) ((ε+κ*(1/2)^i*(1/2)^j)/2)

/-- Case (i) and (ii) of step 2. The bound is C ω^{-6} with ω = n^{2/3} ε. -/
theorem scale_prob (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hκ : 0 < κ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
      sampleLaw f n (ScaleBad f n ε x κ) ≤ ENNReal.ofReal (C * (1/(n^4*ε^6))) := by
  obtain ⟨M, hM, h⟩ := loud_prob hf (k := 8) (by norm_num)
  refine ⟨16*(M*5*2^8/κ^2), by positivity, fun n hn ε hε => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let D := M*5*2^8/κ^2 * (1/(n^4*ε^6))
  have hD : 0 ≤ D := by positivity
  let τ := √(κ/ε)
  have hτ : 0 < τ := Real.sqrt_pos.2 (by positivity)
  have hτ2 : τ^2 = κ/ε := Real.sq_sqrt (by positivity)
  have key (i j : ℕ) : sampleLaw f n (⋃ (_ : j ≤ i) (_ : 1 ≤ n*(1/2:ℝ)^i),
      Loud f n ((1/2)^i) (max 0 (x-2*(1/2)^j)) (min 1 (x+2*(1/2)^j))
        ((ε+κ*(1/2)^i*(1/2)^j)/2)) ≤
      ENNReal.ofReal (D * tent (τ*(1/2)^i) * tent (κ*(1/2)^i/ε*(1/2)^j)) := by
    by_cases hij : j ≤ i
    swap
    · simp [hij]
    by_cases hl : 1 ≤ n*(1/2:ℝ)^i
    swap
    · simp only [hl, iUnion_of_empty, iUnion_empty, measure_empty]; exact zero_le
    simp only [hij, hl, iUnion_true]
    have hlb : ((1/2:ℝ))^i ≤ (1/2)^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    have hl0 := half_pow_pos i
    have hb0 := half_pow_pos j
    set l := ((1/2:ℝ))^i
    set b := ((1/2:ℝ))^j
    have huv : max 0 (x-2*b) ≤ min 1 (x+2*b) := max_le (le_min zero_le_one (by linarith [hx.1]))
      (le_min (by linarith [hx.2]) (by linarith))
    refine (h n hn l hl _ _ (le_max_left _ _) huv (min_le_left _ _) _ (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (min 1 (x+2*b) - max 0 (x-2*b))/l + 1 ≤ 5*b/l := by
      rw [div_add_one hl0.ne']
      refine div_le_div_of_nonneg_right ?_ hl0.le
      linarith [min_le_right 1 (x+2*b), le_max_right 0 (x-2*b)]
    have h2 : √(l/n)^8 = (l/n)^4 := by
      rw [show 8 = 2*4 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have h3 := tent_bound (P := κ*l/ε*b) (τ := τ*l) (by positivity) (by positivity) (by
      rw [mul_pow, hτ2, pow_two, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlb (by positivity)) hε.le)
    rw [h2]
    calc M * ((min 1 (x+2*b) - max 0 (x-2*b))/l + 1) * (l/n)^4 / ((ε+κ*l*b)/2)^8
        ≤ M * (5*b/l) * (l/n)^4 / ((ε+κ*l*b)/2)^8 := by gcongr
      _ = D * (κ*l/ε*b*(τ*l)^2/(1+κ*l/ε*b)^8) := by
          rw [mul_pow τ, hτ2, show 1+κ*l/ε*b = (ε+κ*l*b)/ε by field_simp]
          simp only [D]
          field_simp
      _ ≤ D * (tent (κ*l/ε*b) * tent (τ*l)) := mul_le_mul_of_nonneg_left h3 hD
      _ = _ := by ring
  calc sampleLaw f n (ScaleBad f n ε x κ)
      ≤ ∑' i, ∑' j, ENNReal.ofReal (D * tent (τ*(1/2)^i) * tent (κ*(1/2)^i/ε*(1/2)^j)) :=
        (measure_iUnion_le _).trans (tsum_le_tsum fun i => (measure_iUnion_le _).trans
          (tsum_le_tsum fun j => key i j))
    _ ≤ ∑' i, ENNReal.ofReal ((4*D) * tent (τ*(1/2)^i)) := by
        refine tsum_le_tsum fun i => (tent_tsum (mul_nonneg hD
          (tent_nonneg (by positivity))) (by positivity)).trans_eq (by congr 1; ring)
    _ ≤ ENNReal.ofReal (4*(4*D)) := tent_tsum (by positivity) hτ
    _ = _ := by congr 1; simp only [D]; ring

/-- An error of size κhl at some dyadic length l ≥ h around x. -/
def FarBad (f : ℝ → ℝ) (n : ℕ) (x h κ : ℝ) : Set (Fin n → ℝ) :=
  ⋃ i : ℕ, ⋃ (_ : h ≤ (1/2:ℝ)^i), Loud f n ((1/2)^i) x x (κ*h*(1/2)^i)

/-- Step 3. For h = K n^{-1/3} the bound is C K^{-3}. -/
theorem far_prob (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hκ : 0 < κ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ h : ℝ, 1 ≤ n*h →
      sampleLaw f n (FarBad f n x h κ) ≤ ENNReal.ofReal (C * (1/(n*h^3))) := by
  obtain ⟨M, hM, hL⟩ := loud_prob hf (k := 2) (by norm_num)
  refine ⟨4*(M/κ^2), by positivity, fun n hn h hnh => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := pos_of_mul_pos_right (by linarith) hn0.le
  let D := M/κ^2 * (1/(n*h^3))
  have hD : 0 ≤ D := by positivity
  calc sampleLaw f n (FarBad f n x h κ)
      ≤ ∑' i : ℕ, ENNReal.ofReal (D * tent (1/h*(1/2)^i)) := by
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_)
        by_cases hl : h ≤ (1/2:ℝ)^i
        swap
        · simp only [hl, iUnion_of_empty, measure_empty]; exact zero_le
        simp only [hl, iUnion_true]
        have hl0 := half_pow_pos i
        set l := ((1/2:ℝ))^i
        refine (hL n hn l (hnh.trans (mul_le_mul_of_nonneg_left hl hn0.le)) x x hx.1.le le_rfl
          hx.2.le _ (by positivity)).trans_eq ?_
        congr 1
        have h1 : tent (1/h*l) = h/l := by
          have : 1 ≤ 1/h*l := by rw [one_div_mul_eq_div]; exact (one_le_div hh).2 hl
          rw [tent, min_eq_right]
          · field_simp
          · rw [div_le_iff₀ (by positivity)]; nlinarith
        rw [h1, Real.sq_sqrt (by positivity), sub_self, zero_div, zero_add]
        simp only [D]
        field_simp
    _ ≤ ENNReal.ofReal (4*D) := tent_tsum hD (by positivity)
    _ = _ := by congr 1; simp only [D]; ring

/-! ### The errors are small -/

/-- Outside the three events and the event of `short_rare` the errors are small as in `Quiet`. -/
theorem quiet_of (hf : H1Density f) {ε : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hhδ : h ≤ δ)
    (hn : 0 < n) (h0 : 0 < x - 3*δ) (h1 : x + 3*δ < 1) (a1 : X ∉ ScaleBad f n ε x (κ/4))
    (a2 : X ∉ FarBad f n x h (κ/8)) (a3 : X ∉ Loud f n (2*h) x x ε)
    (a4 : ¬ ∃ x ∈ Icc (0:ℝ) 1, ∃ l : ℝ, 0 < l ∧ l ≤ 1/n ∧ 1/2 * ε ≤ dev f X l x) :
    Quiet (gapErr f X) ε x h δ κ := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have level {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : ∃ k : ℕ, (1/2:ℝ)^k < 2*s ∧ s ≤ (1/2)^k := by
    obtain ⟨k, b1, b2⟩ := exists_nat_pow_near_of_lt_one hs hs1 (show (0:ℝ) < 1/2 by norm_num)
      (by norm_num)
    exact ⟨k, by rw [pow_succ] at b1; linarith, b2⟩
  refine ⟨fun y z β hβ hβδ hy hz hyz hzy => ?_, fun a b y z ha hb hx hab hy hz => ?_,
    fun y hy z hz => ?_⟩
  · have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hz1 : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hyy : 0 ≤ z - y := sub_nonneg.2 hyz
    by_contra! hE
    rcases le_or_gt (z-y) (1/n) with b1 | b1
    · refine a4 ⟨y, hy1, 1/n, by positivity, le_rfl, le_trans ?_ (hE.trans
        (gapErr_le_dev hf hy1 (by positivity) ⟨by linarith [one_div_pos.2 hn0],
          by linarith [one_div_pos.2 hn0]⟩ hy1 ⟨by linarith, by linarith⟩ hz1))⟩
      have : 0 ≤ κ*(z-y)*β := by positivity
      linarith
    · have hs : 0 < z - y := (one_div_pos.2 hn0).trans b1
      obtain ⟨i, c1, c2⟩ := level hs (by linarith)
      obtain ⟨j, d1, d2⟩ := level hβ (by linarith)
      have hij : j ≤ i := by
        by_contra! hij
        have : ((1/2:ℝ))^j ≤ (1/2)^(i+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
        rw [pow_succ] at this
        linarith
      refine a1 ?_
      simp only [ScaleBad, mem_iUnion]
      refine ⟨i, j, hij, ?_, y, ⟨max_le hy1.1 (by linarith [hy.1]),
        le_min hy1.2 (by linarith [hy.2])⟩, le_trans ?_ (hE.trans (gapErr_le_dev hf hy1
          (half_pow_pos i) ⟨by linarith [half_pow_pos i], by linarith [half_pow_pos i]⟩ hy1
          ⟨by linarith [half_pow_pos i], by linarith⟩ hz1))⟩
      · rw [div_lt_iff₀ hn0] at b1; nlinarith
      · have e1 : ((1/2:ℝ))^i * (1/2)^j ≤ (2*(z-y))*(2*β) :=
          mul_le_mul c1.le d1.le (half_pow_pos j).le (by linarith)
        have e2 := mul_le_mul_of_nonneg_left e1 hκ.le
        linarith
  · have hs : 0 < b - a := hh.trans_le hab
    obtain ⟨i, c1, c2⟩ := level hs (by linarith)
    by_contra! hE
    refine a2 ?_
    simp only [FarBad, mem_iUnion]
    refine ⟨i, hab.trans c2, x, ⟨le_rfl, le_rfl⟩, le_trans ?_ (hE.trans (gapErr_le_dev hf hx1
      (half_pow_pos i) ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith [hz.1, hx.2], by linarith [hz.2, hx.1]⟩
      ⟨by linarith [hz.1], by linarith [hz.2]⟩))⟩
    have := mul_le_mul_of_nonneg_left c1.le (by positivity : 0 ≤ κ/8*h)
    linarith
  · by_contra! hE
    exact a3 ⟨x, ⟨le_rfl, le_rfl⟩, hE.trans (gapErr_le_dev hf hx1 (by linarith) hy
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ hz ⟨by linarith [hz.1], by linarith [hz.2]⟩)⟩

/-! ### The probability of a quiet sample -/

theorem errors_sample (f : ℝ → ℝ) (X : Fin n → ℝ) :
    Errors (upCdf X) (loCdf X) (prim f) (gapErr f X) where
  symm _ _ := gapErr_comm
  le _ := loCdf_le_upCdf _ _
  LL _ _ _ _ := gam_le_gapErr true true
  UU _ _ _ _ := gam_le_gapErr false false
  LU _ _ _ _ := gam_le_gapErr true false

/-- For large K and n the sample is quiet near x with probability at least 1 - η. -/
theorem quiet_prob (hf : H1Density f) (hε : Radius ε) (hδ : 0 < δ) (h0 : 0 < x - 3*δ)
    (h1 : x + 3*δ < 1) (hκ : 0 < κ) (hη : 0 < η) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 0 < ε n ∧ 0 < K*(n:ℝ)^(-(1/3):ℝ) ∧ K*(n:ℝ)^(-(1/3):ℝ) ≤ δ ∧ 20*ε n ≤ κ*δ^2 ∧
      (sampleLaw f n).real {X | ¬ Quiet (gapErr f X) (ε n) x (K*(n:ℝ)^(-(1/3):ℝ)) δ κ} ≤ η := by
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have := hf.prob
  obtain ⟨C₁, hC₁, p1⟩ := scale_prob hf hx (show 0 < κ/4 by positivity)
  obtain ⟨C₂, hC₂, p2⟩ := far_prob hf hx (show 0 < κ/8 by positivity)
  obtain ⟨M, hM, p3⟩ := loud_prob hf (k := 2) (by norm_num)
  refine ⟨max 1 (4*C₂/η), by positivity, fun K hK => ?_⟩
  obtain ⟨hK1, hK2⟩ := max_le_iff.1 hK
  have hK0 : 0 < K := by linarith
  -- limits
  have hr0 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have l1 : ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^(-(1/3):ℝ) ≤ δ := by
    have := hr0.const_mul K
    rw [mul_zero] at this
    exact this.eventually_le_const hδ
  have hω := hε.large
  have l2 : ∀ᶠ n : ℕ in atTop, C₁ * (1/((n:ℝ)^(2/3:ℝ) * ε n)^6) ≤ η/4 := by
    have := ((tendsto_pow_atTop (n := 6) (by norm_num)).comp hω).inv_tendsto_atTop.const_mul C₁
    rw [mul_zero] at this
    filter_upwards [this.eventually_le_const (show 0 < η/4 by positivity)] with n hn
    simpa using hn
  have l3 : ∀ᶠ n : ℕ in atTop, M*(2*K) * (1/((n:ℝ)^(2/3:ℝ) * ε n)^2) ≤ η/4 := by
    have := ((tendsto_pow_atTop (n := 2) (by norm_num)).comp hω).inv_tendsto_atTop.const_mul
      (M*(2*K))
    rw [mul_zero] at this
    filter_upwards [this.eventually_le_const (show 0 < η/4 by positivity)] with n hn
    simpa using hn
  have l4 : ∀ᶠ n : ℕ in atTop, 20*ε n ≤ κ*δ^2 := by
    obtain ⟨c, hc⟩ := hε.small
    have h2 : Tendsto (fun n : ℕ => 20*(c*(n:ℝ)^(-(1/2):ℝ))) atTop (𝓝 0) := by
      have := (((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul c).const_mul 20
      simpa using this
    filter_upwards [hc, h2.eventually_le_const (show 0 < κ*δ^2 by positivity)] with n h3 h4
    linarith
  have l5 := (short_rare hf hε (show (0:ℝ) < 1/2 by norm_num) 0).eventually_le_const
    (show 0 < η/4 by positivity)
  filter_upwards [l1, l2, l3, l4, l5, hω.eventually_gt_atTop 0, eventually_ge_atTop 2]
    with n b1 b2 b3 b4 b5 b6 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hε0 : 0 < ε n := pos_of_mul_pos_right b6 (by positivity)
  set r := (n:ℝ)^(-(1/3):ℝ) with hr
  have hrp : 0 < r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hr3 : n * r^3 = 1 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  have hr2 : (n:ℝ)^(2/3:ℝ) * r^2 = 1 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]; norm_num
  set ω := (n:ℝ)^(2/3:ℝ) * ε n with hωn
  have hεω : ε n = ω * r^2 := by rw [hωn]; linear_combination -(ε n) * hr2
  have hnr : (n:ℝ) = 1/r^3 := by field_simp; exact hr3
  have hh : 0 < K*r := by positivity
  have hnh : 1 ≤ n*(K*r) := by
    have : n*r^3 ≤ n*r := mul_le_mul_of_nonneg_left (pow_le_of_le_one hrp.le hr1 (by norm_num)) hn0.le
    nlinarith
  refine ⟨hn, hε0, hh, b1, b4, ?_⟩
  -- the four events
  have e1 : (sampleLaw f n).real (ScaleBad f n (ε n) x (κ/4)) ≤ η/4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((p1 n hn _ hε0).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ b2)))
    rw [hεω, hnr]; field_simp
  have e2 : (sampleLaw f n).real (FarBad f n x (K*r) (κ/8)) ≤ η/4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((p2 n hn _ hnh).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have c1 : n*(K*r)^3 = K^3 := by linear_combination K^3 * hr3
    have c2 : K ≤ K^3 := le_self_pow₀ hK1 (by norm_num)
    rw [c1, mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη] at hK2
    nlinarith
  have e3 : (sampleLaw f n).real (Loud f n (2*(K*r)) x x (ε n)) ≤ η/4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((p3 n hn _ (by linarith) x x hx.1.le
      le_rfl hx.2.le _ hε0).trans (ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ b3)))
    rw [sub_self, zero_div, zero_add, Real.sq_sqrt (by positivity), hεω, hnr]; field_simp
  rw [pow_zero, one_mul] at b5
  set A₄ := {X : Fin n → ℝ | ∃ x ∈ Icc (0:ℝ) 1, ∃ l : ℝ, 0 < l ∧ l ≤ 1/n ∧
    1/2 * ε n ≤ dev f X l x}
  calc _ ≤ (sampleLaw f n).real (((ScaleBad f n (ε n) x (κ/4) ∪ FarBad f n x (K*r) (κ/8)) ∪
        Loud f n (2*(K*r)) x x (ε n)) ∪ A₄) := by
        refine measureReal_mono fun X hX => ?_
        by_contra hN
        simp only [mem_union, not_or] at hN
        exact hX (quiet_of hf hκ hh b1 (by omega) h0 h1 hN.1.1.1 hN.1.1.2 hN.1.2 hN.2)
    _ ≤ η/4 + η/4 + η/4 + η/4 := by
        refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
          (add_le_add ((measureReal_union_le _ _).trans (add_le_add e1 e2)) e3)) b5)
    _ = η := by ring

/-- The same with a measurable event, outside of which the sample is also regular. -/
theorem quiet_event (hf : H1Density f) (hε : Radius ε) (hδ : 0 < δ) (h0 : 0 < x - 3*δ)
    (h1 : x + 3*δ < 1) (hκ : 0 < κ) (hη : 0 < η) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 0 < ε n ∧ 0 < K*(n:ℝ)^(-(1/3):ℝ) ∧ K*(n:ℝ)^(-(1/3):ℝ) ≤ δ ∧ 20*ε n ≤ κ*δ^2 ∧
      ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧ (sampleLaw f n).real A ≤ η ∧ ∀ X ∉ A,
        Quiet (gapErr f X) (ε n) x (K*(n:ℝ)^(-(1/3):ℝ)) δ κ ∧ (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧
          ∀ i, X i ≠ x := by
  have := hf.prob
  obtain ⟨K₀, hK₀, h⟩ := quiet_prob hf hε hδ h0 h1 hκ hη
  refine ⟨K₀, hK₀, fun K hK => (h K hK).mono fun n ⟨a1, a2, a3, a4, a5, a6⟩ =>
    ⟨a1, a2, a3, a4, a5, ?_⟩⟩
  have hreg : ∀ᵐ X ∂sampleLaw f n, (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ ∀ i, X i ≠ x := by
    have b1 := hf.dens.reg n
    have b2 := ae_ne_point hf.dens n x
    rw [hf.law_ext] at b1 b2
    filter_upwards [b1, b2] with X c1 c2 using ⟨c1.mem, c2⟩
  set P := {X : Fin n → ℝ | ¬ Quiet (gapErr f X) (ε n) x (K*(n:ℝ)^(-(1/3):ℝ)) δ κ}
  let N := {X : Fin n → ℝ | ¬ ((∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ ∀ i, X i ≠ x)}
  have hN : sampleLaw f n N = 0 := ae_iff.1 hreg
  refine ⟨toMeasurable (sampleLaw f n) (P ∪ N), measurableSet_toMeasurable _ _, ?_, fun X hX => ?_⟩
  · rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    refine (measureReal_union_le _ _).trans ?_
    rwa [measureReal_def _ N, hN, ENNReal.toReal_zero, add_zero]
  · have hX : X ∉ P ∪ N := fun h => hX (subset_toMeasurable _ _ h)
    simp only [mem_union, not_or] at hX
    exact ⟨not_not.1 hX.1, not_not.1 hX.2⟩

end OracleCount.TautString
