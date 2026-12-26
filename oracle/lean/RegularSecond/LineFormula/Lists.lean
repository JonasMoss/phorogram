module

public import RegularSecond.LineFormula.Model
public import RegularSecond.Formula.Lower

/-! # Finite lists of grids in the Gaussian model

The largest gain over a list of N grids is at most $\sqrt{\tfrac43\log N/\log m_0}\,\gamma_n$. It is
at least that if the numbers of bins per unit length differ by a large constant. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineH1
open Noise LineFormula Upper Formula

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

theorem lev_scale {n : ℕ} {N : ℝ} (hn : 0 < n) (hb : 1 < lineCount f' n) (hN : 1 ≤ N) :
    √(varV f f' n / 3) * gLevel N = lev (lineCount f' n) N * lineScale f f' n := by
  have hV := varV_pos hΩ hf hn
  have hl := log_pos hb
  have hN := log_nonneg hN
  rw [scale_eq hf hn hb, gLevel, lev, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity),
    ← sqrt_mul (by positivity)]
  congr 1; field_simp; ring

/-- Norms O(1/n) are small against √V, also after multiplication by a level. -/
theorem op_small (q A : ℝ) (_hq : 0 ≤ q) (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    q / n * gLevel (lineCount f' n ^ A) ≤ ε * √(varV f f' n) := by
  have hb := count_tendsto hΩ hf
  have hQ := sq_pos hf
  set Q := ∫ x, f x ^ 2 with hQd
  have h3 := hb.eventually
    (isLittleO_log_id_atTop.bound (show 0 < ε ^ 2 * Q / (q ^ 2 * A + 1) by positivity))
  filter_upwards [eventually_gt_atTop 0, h3, hb.eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have hlb := log_nonneg h3
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hlb] at h2
  have hb0 : 0 < lineCount f' n := by linarith
  rw [abs_of_pos hb0] at h2
  set b := lineCount f' n
  rw [gLevel, log_rpow hb0, varV, ← hQd]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), div_pow]
  have h4 : q ^ 2 * A * log b ≤ ε ^ 2 * Q * b := by
    calc q ^ 2 * A * log b ≤ (q ^ 2 * A + 1) * log b := by gcongr; linarith
      _ ≤ (q ^ 2 * A + 1) * (ε ^ 2 * Q / (q ^ 2 * A + 1) * b) := by gcongr
      _ = _ := by field_simp
  calc q ^ 2 / n ^ 2 * (2 * (A * log b)) = 2 * (q ^ 2 * A * log b) / n ^ 2 := by ring
    _ ≤ 2 * (ε ^ 2 * Q * b) / n ^ 2 := by gcongr
    _ = _ := by ring

/-- The scale against √V. -/
theorem scale_big (M : ℝ) : ∀ᶠ n : ℕ in atTop, M * √(varV f f' n) ≤ lineScale f f' n := by
  filter_upwards [scale_facts hΩ hf (max (2 * M ^ 2) 1)] with n ⟨hn, hb1, _, hl, _⟩
  have hV := varV_pos hΩ hf hn
  have h1 := (le_max_left _ _).trans hl
  rw [scale_eq hf hn hb1, ← sqrt_mul (by positivity)]
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_sqrt hV.le]
  nlinarith

/-- **The common part is small.** -/
theorem common_small (T : ℝ) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ l : ℝ, ∀ P : Finset ℝ, (∀ k < K, Cut f n l P (refG f' T n k)) →
    gVar (comG f f' T K n l P) 0 ≤ 2 * varV f f' n →
    (normalLaw (Finset P)).real {w | ε * lineScale f f' n ≤ |gForm (comG f f' T K n l P) 0 w|} ≤
      ε := by
  set q := 1 + √(∫ t, f' t ^ 2)
  set s := max 1 (1 - log (ε / 2)) with hs
  have hs0 : 1 ≤ s := le_max_left _ _
  filter_upwards [scale_big hΩ hf (2 * s / ε), op_small hΩ hf q 1 (by positivity) zero_le_one
    (show (0:ℝ) < 1 / 8 by norm_num), scale_facts hΩ hf 1] with n h1 h2 ⟨hn, hb1, _, hl, _⟩ l P hP hv
  have hV := varV_pos hΩ hf hn
  obtain ⟨-, o1, -, o2⟩ := model_op hΩ hf hn hK hP (hP 0 hK)
  have hg : 1 ≤ gLevel (lineCount f' n ^ (1:ℝ)) := by
    rw [rpow_one, gLevel]; exact one_le_sqrt.mpr (by linarith)
  have h3 : √(varV f f' n) ≤ √(2 * varV f f' n) := sqrt_le_sqrt (by linarith)
  have h4 : 8 * (q / n) ≤ √(2 * varV f f' n) := by
    have : q / n * 1 ≤ q / n * gLevel (lineCount f' n ^ (1:ℝ)) := by gcongr
    linarith
  have h := gauss_tail o1 o2 0 (by positivity) h4 hv s
  refine (measureReal_mono fun w hw => ?_).trans (h.trans ?_)
  · refine le_trans ?_ hw.out
    have h5 : √(2 * varV f f' n) ≤ 2 * √(varV f f' n) := by
      rw [sqrt_mul (by norm_num)]
      gcongr
      exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc s * √(2 * varV f f' n) ≤ s * (2 * √(varV f f' n)) := by gcongr
      _ = ε * (2 * s / ε * √(varV f f' n)) := by field_simp
      _ ≤ _ := by gcongr
  · have : 1 - s ≤ log (ε / 2) := by have := le_max_right 1 (1 - log (ε / 2)); linarith
    calc _ ≤ 2 * exp (log (ε / 2)) := by gcongr
      _ = ε := by rw [exp_log (by positivity)]; ring

omit hΩ hf in
theorem form_split (T : ℝ) (K n : ℕ) (l : ℝ) (P : Finset ℝ) (G : ℝ × ℝ) (w : Finset P → ℝ) :
    gForm (matG f n l P G) 0 w = gForm (matG f n l P G - comG f f' T K n l P) 0 w +
      gForm (comG f f' T K n l P) 0 w := by
  have := gForm_sub (matG f n l P G) (comG f f' T K n l P) 0 0 w
  rw [sub_zero] at this; linarith

omit hΩ hf in
theorem lev_two {b N : ℝ} (hb : 1 < b) (hN : 0 < N) (h : N ≤ b ^ 2) : lev b N ≤ 2 := by
  have hl := log_pos hb
  refine lev_le hl (by norm_num) ?_
  have := log_le_log hN h
  rw [log_pow] at this; push_cast at this; linarith

/-- **Upper bound for a list.** -/
theorem gauss_upper {ε : ℝ} (hε : 0 < ε) : ∃ ω > (0:ℝ), ω ≤ 1 / 4 ∧ ∃ T > (0:ℝ), ∃ K > (0:ℕ),
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ lineCount f' n * √(lineCount f' n) →
    ∀ P : Finset ℝ, (∀ k < K, Cut f n l P (refG f' T n k)) → ∀ S : Finset (ℝ × ℝ),
    (∀ G ∈ S, Win f' n ω G.1 ∧ Cut f n l P G) → (S.card:ℝ) ≤ lineCount f' n ^ 2 →
    (normalLaw (Finset P)).real {w | ∃ G ∈ S, (lev (lineCount f' n) S.card + ε) *
      lineScale f f' n < -gForm (matG f n l P G) 0 w} ≤ ε := by
  set x := min (1 / 2) (ε / 8)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := min_le_left _ _
  have hx2 : x ≤ ε / 8 := min_le_right _ _
  obtain ⟨ω, hω, hω1, T, hT, K, hK, hmod⟩ := model hΩ hf (show 0 < x / 66 / 3 by positivity)
    (by linarith)
  refine ⟨ω, hω, hω1, T, hT, K, hK, ?_⟩
  set q := 1 + √(∫ t, f' t ^ 2)
  set η := 3 / 4 * x ^ 2
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 2 := by simp only [η]; nlinarith
  have hpow := (tendsto_rpow_neg_atTop (show 0 < η * x by positivity)).comp (count_tendsto hΩ hf)
  filter_upwards [hmod, scale_facts hΩ hf 6, op_small hΩ hf (2 * q) 2 (by positivity) (by norm_num)
    (show 0 < x / 66 / 2 by positivity), hpow.eventually_lt_const (half_pos hε),
    common_small hΩ hf T hK (half_pos hε)]
    with n h1 ⟨hn, hb1, _, hlb, hγ⟩ h5 h6 h7 l hl hl2 P hP S hS hcard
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
    ((measureReal_union_le _ _).trans ((add_le_add h8 (hmax.trans ?_)).trans_eq (add_halves ε)))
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
    refine le_trans ?_ h6.le
    calc _ ≤ (b ^ η) ^ (-x) := rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by linarith)
      _ = _ := by rw [← rpow_mul hb0.le, mul_neg]; rfl

end OracleCount.RegularSecond.LineH1
