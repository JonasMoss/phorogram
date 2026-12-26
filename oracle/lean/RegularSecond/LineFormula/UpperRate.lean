module

public import RegularSecond.LineFormula.Lists

/-! # Polynomial Gaussian tail bounds for the common form and finite lists -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineH1
open Noise LineFormula Upper Formula

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

omit hΩ hf in
theorem absorb_power (C : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^(-x) ≤ (n:ℝ)^(-(x / 2)) := by
  filter_upwards [((tendsto_rpow_atTop (half_pos hx)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C,
    eventually_gt_atTop 0] with n hn hp
  have h : (0:ℝ) < n := by exact_mod_cast hp
  calc _ ≤ (n:ℝ) ^ (x/2) * (n:ℝ)^(-x) := mul_le_mul_of_nonneg_right hn (by positivity)
       _ = _ := by rw [← rpow_add h]; ring_nf

theorem count_power {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, lineCount f' n ^ (-x) ≤ (n:ℝ)^(-(x / 4)) := by
  have hA := slope_pos hΩ hf
  filter_upwards [scale_facts hΩ hf (6 / ∫ x, f' x ^ 2)] with n ⟨hn, hb1, hb, _⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := count_cube hΩ hf n
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  rw [div_le_iff₀ hA] at hb
  have h2 : (n:ℝ) ≤ b ^ 4 := by
    have : b ^ 4 = b * (∫ x, f' x ^ 2) * n / 6 := by rw [pow_succ, h1]; ring
    rw [this, le_div_iff₀ (by norm_num)]; nlinarith
  calc _ = (b ^ (4:ℝ)) ^ (-(x / 4)) := by rw [← rpow_mul hb0.le]; ring_nf
       _ ≤ _ := by
         apply rpow_le_rpow_of_nonpos hn' _ (by linarith)
         norm_cast

/-- A polynomial bound for the two tails of the common Gaussian form. -/
theorem common_rate (T : ℝ) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ l : ℝ, ∀ P : Finset ℝ, (∀ k < K, Cut f n l P (refG f' T n k)) →
    gVar (comG f f' T K n l P) 0 ≤ 2 * varV f f' n →
    (normalLaw (Finset P)).real {w | ε * lineScale f f' n ≤ |gForm (comG f f' T K n l P) 0 w|} ≤
      (n:ℝ)^(-α) := by
  set q := 1 + √(∫ t, f' t ^ 2)
  set η := ε ^ 2 / 18
  have hη : 0 < η := by positivity
  refine ⟨(η * (1/2)) / 4, by positivity, ?_⟩
  filter_upwards [scale_facts hΩ hf 1, op_small hΩ hf q η (by positivity) hη.le
    (show (0:ℝ) < (1/2) / 66 by norm_num),
    ((tendsto_rpow_atTop hη).comp (count_tendsto hΩ hf)).eventually_ge_atTop 2,
    count_power hΩ hf (show 0 < η * (1/2) by positivity)]
    with n ⟨hn,hb1,_,hl,_⟩ hop hN hpow l P hP hv
  have hV := varV_pos hΩ hf hn
  obtain ⟨-, o1, -, o2⟩ := model_op hΩ hf hn hK hP (hP 0 hK)
  set b := lineCount f' n
  set V := varV f f' n
  set A := comG f f' T K n l P
  have hb : 0 < b := by linarith
  change 2 ≤ b ^ η at hN
  have hL : q / n * gLevel (b ^ η) ≤ (1/2) / 66 * √(2 * V) :=
    hop.trans (by gcongr; linarith)
  have hmax := maxima_upper (ε := 1/2) ⟨by norm_num, by norm_num⟩
    (κ := Finset P) (ι := Bool) (fun i => if i then A else -A) (fun _ => 0)
    (N := b ^ η) (σ := √(2 * V)) (q := q / n) (by linarith)
    (by simpa using hN) (by positivity)
    (by rintro (_|_) <;> simp [Matrix.IsSymm, Matrix.transpose_neg, show A.transpose = A from o1])
    (by rintro (_|_); exact opBound_neg o2; exact o2)
    hL (by
      have hh : gVar A 0 ≤ (1 + 1/2/66) * √(2 * V) ^ 2 := by
        rw [sq_sqrt (by positivity)]; linarith
      rintro (_|_); simpa only [Bool.false_eq_true, ↓reduceIte, gVar_neg] using hh; exact hh)
    (z := 0) le_rfl
  have ht : √(2 * V) * ((1 + 1/2) * gLevel (b ^ η) + 0) ≤ ε * lineScale f f' n := by
    rw [scale_eq hf hn hb1, gLevel, log_rpow hb]
    change _ ≤ ε * (√(V / 2) * √(log b))
    have hlb := log_pos hb1
    apply le_of_sq_le_sq _ (by positivity)
    simp only [add_zero, mul_pow, sq_sqrt (by positivity : 0 ≤ 2 * V),
      sq_sqrt (by positivity : 0 ≤ 2 * (η * log b)),
      sq_sqrt (by positivity : 0 ≤ V / 2), sq_sqrt hlb.le, η]
    exact le_of_eq (by ring)
  refine (measureReal_mono fun w hw => ?_).trans (hmax.trans ?_)
  · rcases le_abs.mp (ht.trans hw.out) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,by simpa only [Bool.false_eq_true, ↓reduceIte, gForm_neg] using h⟩
  · rw [zero_mul, neg_zero, exp_zero, mul_one, ← rpow_mul hb.le, mul_neg]
    exact hpow

/-- **Upper bound for a list.** -/
theorem gauss_upper_rate {ε : ℝ} (hε : 0 < ε) : ∃ ω > (0:ℝ), ω ≤ 1 / 4 ∧ ∃ T > (0:ℝ), ∃ K > (0:ℕ), ∃ α > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ lineCount f' n * √(lineCount f' n) →
    ∀ P : Finset ℝ, (∀ k < K, Cut f n l P (refG f' T n k)) → ∀ S : Finset (ℝ × ℝ),
    (∀ G ∈ S, Win f' n ω G.1 ∧ Cut f n l P G) → (S.card:ℝ) ≤ lineCount f' n ^ 2 →
    (normalLaw (Finset P)).real {w | ∃ G ∈ S, (lev (lineCount f' n) S.card + ε) *
      lineScale f f' n < -gForm (matG f n l P G) 0 w} ≤ (n:ℝ)^(-α) := by
  set x := min (1 / 2) (ε / 8)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := min_le_left _ _
  have hx2 : x ≤ ε / 8 := min_le_right _ _
  obtain ⟨ω, hω, hω1, T, hT, K, hK, hmod⟩ := model hΩ hf (show 0 < x / 66 / 3 by positivity)
    (by linarith)
  set q := 1 + √(∫ t, f' t ^ 2)
  set η := 3 / 4 * x ^ 2
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 2 := by simp only [η]; nlinarith
  obtain ⟨a,ha,hcom⟩ := common_rate hΩ hf T hK (half_pos hε)
  set d := min a (η * x / 4)
  have hd : 0 < d := by positivity
  refine ⟨ω, hω, hω1, T, hT, K, hK, d/2, half_pos hd, ?_⟩
  filter_upwards [hmod, scale_facts hΩ hf 6, op_small hΩ hf (2 * q) 2 (by positivity) (by norm_num)
    (show 0 < x / 66 / 2 by positivity), count_power hΩ hf (mul_pos hη hx0),
    hcom, absorb_power 2 hd]
    with n h1 ⟨hn, hb1, _, hlb, hγ⟩ h5 h6 h7 hsum l hl hl2 P hP S hS hcard
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hab : (n:ℝ)^(-a) + (n:ℝ)^(-(η*x/4)) ≤ (n:ℝ)^(-(d/2)) := by
    refine le_trans ?_ hsum
    rw [two_mul]
    exact add_le_add (rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _)))
      (rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _)))
  obtain ⟨hvC, hm⟩ := h1 l hl hl2 P hP
  have h8 := h7 l P hP hvC
  have hV := varV_pos hΩ hf hn
  set b := lineCount f' n
  set γ := lineScale f f' n
  set V := varV f f' n
  have hb0 : 0 < b := by linarith
  have hlb0 : 0 < log b := by linarith
  set N := max (S.card:ℝ) (b ^ η)
  have hbη : 1 ≤ b ^ η := one_le_rpow hb1.le hη.le
  have hN1 : 1 ≤ N := hbη.trans (le_max_right _ _)
  have hNb : N ≤ b ^ 2 := by
    refine max_le hcard ?_
    calc b ^ η ≤ b ^ (2:ℝ) := rpow_le_rpow_of_exponent_le hb1.le hη1
      _ = _ := rpow_two b
  have hσ : 0 < √(V / 3) := sqrt_pos.mpr (by positivity)
  have ops (G : ℝ × ℝ) (hG : G ∈ S) := model_op hΩ hf hn (l := l) (T := T) hK hP (hS G hG).2
  have hmax := maxima_upper (ε := x) ⟨hx0, by linarith⟩ (κ := Finset P) (ι := {G // G ∈ S})
    (fun G => -(matG f n l P G - comG f f' T K n l P)) (fun _ => 0) (N := N) (σ := √(V / 3))
    (q := 2 * (q / n)) hN1 (by rw [Fintype.card_coe]; exact le_max_left _ _) hσ
    (fun G => by rw [Matrix.IsSymm, Matrix.transpose_neg, (ops G G.2).1])
    (fun G => opBound_neg (ops G G.2).2.2.1)
    (by
      have e1 : √V ≤ 2 * √(V / 3) := by
        rw [show V = 3 * (V / 3) by ring, sqrt_mul (by norm_num)]
        have : √3 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [show 3 * (V / 3) / 3 = V / 3 by ring]; gcongr
      calc _ ≤ 2 * q / n * gLevel (b ^ (2:ℝ)) := by
            rw [← mul_div_assoc]
            gcongr
            rw [gLevel, gLevel, rpow_two]
            exact sqrt_le_sqrt (by gcongr)
        _ ≤ x / 66 / 2 * √V := h5
        _ ≤ x / 66 / 2 * (2 * √(V / 3)) := by gcongr
        _ = _ := by ring)
    (fun G => by
      rw [gVar_neg, sq_sqrt (by positivity)]
      have := (abs_le.mp (hm G (hS G G.2).1 (hS G G.2).2).1).2
      linarith) (z := 0) le_rfl
  refine (measureReal_mono (s₂ := {w | ε / 2 * γ ≤ |gForm (comG f f' T K n l P) 0 w|} ∪
    {w | ∃ G : {G // G ∈ S}, √(V / 3) * ((1 + x) * gLevel N + 0) ≤
      gForm (-(matG f n l P G - comG f f' T K n l P)) 0 w}) fun w hw => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h8 (hmax.trans ?_)).trans hab))
  · obtain ⟨G, hG, h⟩ := hw
    by_cases hC : ε / 2 * γ ≤ |gForm (comG f f' T K n l P) 0 w|
    · exact .inl hC
    refine .inr ⟨⟨G, hG⟩, ?_⟩
    have hC := (abs_lt.mp (not_le.mp hC)).1
    rw [form_split (f' := f') T K] at h
    rw [gForm_neg]
    refine le_trans (b := (lev b S.card + ε / 2) * γ) ?_ (by linarith)
    rw [add_zero, show √(V / 3) * ((1 + x) * gLevel N) = (1 + x) * (√(V / 3) * gLevel N) by ring,
      lev_scale hΩ hf hn hb1 hN1, ← mul_assoc]
    gcongr
    have hlogS : 0 ≤ log (S.card:ℝ) := log_natCast_nonneg _
    have k1 : lev b N ≤ lev b S.card + x := by
      refine lev_add hlb0 hx0.le hlogS ?_
      rcases max_cases (S.card:ℝ) (b ^ η) with ⟨e, _⟩ | ⟨e, _⟩
      · simp only [N, e]
        have : 0 ≤ 3 / 4 * x ^ 2 * log b := by positivity
        linarith
      · simp only [N, e]; rw [log_rpow hb0]; simp only [η]; linarith
    have k2 : lev b N ≤ 2 := lev_two hb1 (by linarith) hNb
    nlinarith
  · rw [zero_mul, neg_zero, exp_zero, mul_one]
    refine le_trans ?_ h6
    calc _ ≤ (b ^ η) ^ (-x) := rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by linarith)
      _ = _ := by rw [← rpow_mul hb0.le, mul_neg]

end OracleCount.RegularSecond.LineH1
