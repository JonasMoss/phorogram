module

public import TameBins.ProfileRhoExample
public import TameBins.SparseProbFrame
import Mathlib.Tactic

/-!
# Windows in the example densities

The places of `ex s` with strength in `(lam₀, lam₁)` are a window for `1 < s < 3 / 2`, and `total g`
is `β - α` times the mean of `g` with the weight `lam ^ (-(1 / s))`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Rho
open Real (exp log)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame)

variable {s x y lam lam₀ lam₁ M : ℝ} {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {z r₀ Y α β : ℝ} {r₁ : EReal}

/-- The mean of `g` over `(a, b)` with the weight `lam ^ (-(1 / s))`. -/
def avg (s a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ lam in a..b, g lam * lam ^ (-(1 / s))) / ∫ lam in a..b, lam ^ (-(1 / s))

/-- The place with strength `lam`, seen from the place with strength `M`. -/
def far (s M lam : ℝ) (n : ℕ) : ℝ := amp s n * (M ^ (1 - 1 / s) - lam ^ (1 - 1 / s))

theorem frame_ex (hs : 1 < s) (hn : 1 ≤ n) (hM : 0 < M) (h : M ≤ n * (s - 1)) :
    Frame (ex s) univ n M 0 (spot s n M) ⊤ (amp s n * M ^ (1 - 1 / s)) := by
  have h1 := le_spot hs hM h
  have h2 : ∀ x ∈ seg (spot s n M) ⊤, spot s n M < x := fun x hx => EReal.coe_lt_coe_iff.1 hx.1
  refine ⟨density_ex hs, isDomain_univ _, hn, (Real.exp_pos _).le, EReal.coe_lt_top _,
    fun x hx => ex_pos hs (h1.trans (h2 x hx).le),
    ex_smooth.continuousOn.mono fun x hx => h1.trans_lt (h2 x hx), fun x hx => ?_, ?_⟩
  · have := strength_lt hs hn h1 (h2 x hx)
    rw [strength_spot hs hM h] at this
    exact this.le
  · rw [total_ex hs hn h1, strength_spot hs hM h]

theorem mem_between (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) (h2 : lam₁ < M)
    (h : M ≤ n * (s - 1)) :
    x ∈ between (ex s) n (spot s n M) ⊤ (far s M lam₁ n) (far s M lam₀ n) ↔
      exp 1 ≤ x ∧ strength (ex s) n 0 x ∈ Ioo lam₀ lam₁ := by
  have hA := amp_pos hs hn
  have hM : 0 < M := by linarith
  have hθ : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one (by linarith)]; exact hs
  have h3 := le_spot hs hM h
  have key : exp 1 ≤ x → (place (ex s) n (spot s n M) x ∈ Ioo (far s M lam₁ n) (far s M lam₀ n) ↔
      strength (ex s) n 0 x ∈ Ioo lam₀ lam₁) := fun hx => by
    have h4 := strength_pos hs hn hx
    rw [place_ex hs hn h3 hx, strength_spot hs hM h, ← mul_sub, far, far, mem_Ioo, mem_Ioo,
      mul_lt_mul_iff_right₀ hA, mul_lt_mul_iff_right₀ hA, sub_lt_sub_iff_left, sub_lt_sub_iff_left,
      Real.rpow_lt_rpow_iff h0.le h4.le hθ, Real.rpow_lt_rpow_iff h4.le (h0.trans h1).le hθ,
      and_comm]
  constructor
  · rintro ⟨h4, h5⟩
    have h6 := h3.trans (EReal.coe_lt_coe_iff.1 h4.1).le
    exact ⟨h6, (key h6).1 h5⟩
  · rintro ⟨h4, h5⟩
    refine ⟨⟨EReal.coe_lt_coe_iff.2 ?_, EReal.coe_lt_top _⟩, (key h4).2 h5⟩
    rw [← strength_lt_iff hs hn h3 h4, strength_spot hs hM h]
    exact h5.2.trans h2

theorem between_ex (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) (h2 : lam₁ < M)
    (h : M ≤ n * (s - 1)) :
    between (ex s) n (spot s n M) ⊤ (far s M lam₁ n) (far s M lam₀ n) =
      Ioo (spot s n lam₁) (spot s n lam₀) := by
  ext x
  rw [mem_between hs hn h0 h1 h2 h]
  have h3 := le_spot hs (h0.trans h1) (h2.le.trans h)
  have h4 := le_spot hs h0 (by linarith)
  have key : exp 1 ≤ x → (strength (ex s) n 0 x ∈ Ioo lam₀ lam₁ ↔
      x ∈ Ioo (spot s n lam₁) (spot s n lam₀)) := fun hx => by
    rw [mem_Ioo, mem_Ioo, ← strength_lt_iff hs hn h3 hx, ← strength_lt_iff hs hn hx h4,
      strength_spot hs h0 (by linarith), strength_spot hs (h0.trans h1) (by linarith), and_comm]
  exact ⟨fun h5 => (key h5.1).1 h5.2, fun h5 => ⟨h3.trans h5.1.le, (key (h3.trans h5.1.le)).2 h5⟩⟩

/-! ## The integrals -/

theorem spot_deriv (hs : 1 < s) (hn : 1 ≤ n) (hl : 0 < lam) : HasDerivAt (spot s n)
    (-(spot s n lam * ((n * (s - 1)) ^ (1 / s) / s * lam ^ (-(1 / s)) / lam))) lam := by
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 hs
  have h5 : 0 < n * (s - 1) := by positivity
  have h1 : HasDerivAt (fun t => (n * (s - 1)) ^ (1 / s) * t ^ (-(1 / s)))
      ((n * (s - 1)) ^ (1 / s) * (-(1 / s) * lam ^ (-(1 / s) - 1))) lam :=
    (Real.hasDerivAt_rpow_const (.inl hl.ne')).const_mul _
  have h2 := h1.exp
  have e : ∀ t : ℝ, 0 < t → exp ((n * (s - 1)) ^ (1 / s) * t ^ (-(1 / s))) = spot s n t :=
    fun t ht => by rw [spot, Real.div_rpow h5.le ht.le, Real.rpow_neg ht.le, ← div_eq_mul_inv]
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hl] with t ht using (e t ht).symm
  · rw [e lam hl, Real.rpow_sub_one hl.ne']; ring

theorem total_formula (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) (h2 : lam₁ < M)
    (h : M ≤ n * (s - 1)) (g : ℝ → ℝ) :
    total g (ex s) n 0 (spot s n M) ⊤ (far s M lam₁ n) (far s M lam₀ n) =
      (n * (s - 1)) ^ (1 / s) / s * ∫ lam in lam₀..lam₁, g lam * lam ^ (-(1 / s)) := by
  have him : between (ex s) n (spot s n M) ⊤ (far s M lam₁ n) (far s M lam₀ n) =
      spot s n '' Ioo lam₀ lam₁ := by
    ext x
    rw [mem_between hs hn h0 h1 h2 h]
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨_, h4, spot_strength hs hn h3⟩
    · rintro ⟨l, hl, rfl⟩
      have h3 : l ≤ n * (s - 1) := by linarith [hl.2]
      exact ⟨le_spot hs (h0.trans hl.1) h3, by rwa [strength_spot hs (h0.trans hl.1) h3]⟩
  have hinj : InjOn (spot s n) (Ioo lam₀ lam₁) := fun a ha b hb hab => by
    rw [← strength_spot hs (h0.trans ha.1) (by linarith [ha.2] : a ≤ n * (s - 1)), hab,
      strength_spot hs (h0.trans hb.1) (by linarith [hb.2])]
  rw [total, him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (spot_deriv hs hn (h0.trans hx.1)).hasDerivWithinAt) hinj,
    intervalIntegral.integral_of_le h1.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
  have h3 : l ≤ n * (s - 1) := by linarith [hl.2]
  have h4 := h0.trans hl.1
  have h5 := strength_spot hs h4 h3
  have h6 : 0 < spot s n l := Real.exp_pos _
  have h7 : (n : ℝ) * ex s (spot s n l) = l / spot s n l := by
    rw [eq_div_iff h6.ne']; nth_rw 3 [← h5]; rw [strength, sub_zero]; ring
  have h8 : 0 < n * (s - 1) := h4.trans_le h3
  have h9 := Real.rpow_pos_of_pos h4 (-(1 / s))
  simp only [smul_eq_mul]
  rw [h5, h7, abs_neg, abs_of_pos (by positivity)]
  field_simp

/-- The integral of 1 is the length. -/
theorem total_one (h : Frame f D n M z r₀ r₁ Y) (h0 : 0 ≤ α) (hab : α ≤ β) (h1 : β ≤ Y) :
    total (fun _ => 1) f n z r₀ r₁ α β = β - α := by
  have hf := h.density
  have := hf.tail
  have hn : (0 : ℝ) < n := by exact_mod_cast h.one_le
  have hs := Sparse.Prob.spread h (Ioo α β) (Ioo_subset_Ioo h0 h1) measurableSet_Ioo
  have hm := (Sparse.Prob.place_cont (n := n) (r₀ := r₀) hf).measurable
  have he : between f n r₀ r₁ α β = place f n r₀ ⁻¹' Ioo α β := by
    ext x
    exact ⟨fun h => h.2, fun hx =>
      ⟨(Sparse.Prob.place_mem h x).1 ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩, hx⟩⟩
  rw [Measure.map_apply hm measurableSet_Ioo, Real.volume_Ioo] at hs
  have h2 := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_natCast,
    ← measureReal_def, hf.real_eq (hm measurableSet_Ioo)] at h2
  rw [total, he]
  simp only [one_mul]
  rw [integral_const_mul]; exact h2

theorem weight_int (h0 : 0 < lam₀) (h1 : lam₀ ≤ lam₁) :
    IntervalIntegrable (fun t : ℝ => t ^ (-(1 / s))) volume lam₀ lam₁ :=
  (continuousOn_id.rpow_const fun x hx => .inl (by
    rw [uIcc_of_le h1] at hx; exact (h0.trans_le hx.1).ne')).intervalIntegrable

theorem weight_pos (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) : 0 < ∫ t in lam₀..lam₁, t ^ (-(1 / s)) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (weight_int h0 h1.le)
    (fun _ hx => Real.rpow_pos_of_pos (h0.trans hx.1) _) h1

theorem far_bounds (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) (h2 : lam₁ < M) :
    0 ≤ far s M lam₁ n ∧ far s M lam₁ n < far s M lam₀ n ∧
      far s M lam₀ n ≤ amp s n * M ^ (1 - 1 / s) := by
  have hA := amp_pos hs hn
  have hθ : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one (by linarith)]; exact hs
  have h3 := Real.rpow_lt_rpow h0.le h1 hθ
  have h4 := Real.rpow_lt_rpow (h0.trans h1).le h2 hθ
  have h5 := Real.rpow_pos_of_pos h0 (1 - 1 / s)
  refine ⟨mul_nonneg hA.le (by linarith), ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (by linarith) hA
  · exact mul_le_mul_of_nonneg_left (by linarith) hA.le

/-- `total g` is the length times the mean of `g`. -/
theorem total_avg (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) (h2 : lam₁ < M)
    (h : M ≤ n * (s - 1)) (g : ℝ → ℝ) :
    total g (ex s) n 0 (spot s n M) ⊤ (far s M lam₁ n) (far s M lam₀ n) =
      (far s M lam₀ n - far s M lam₁ n) * avg s lam₀ lam₁ g := by
  obtain ⟨b1, b2, b3⟩ := far_bounds hs hn h0 h1 h2
  have h3 := total_one (frame_ex hs hn (by linarith) h) b1 b2.le b3
  rw [total_formula hs hn h0 h1 h2 h] at h3
  simp only [one_mul] at h3
  rw [total_formula hs hn h0 h1 h2 h, ← h3, avg]
  have := (weight_pos (s := s) h0 h1).ne'
  field_simp

/-! ## The window -/

theorem amp_ge (hs : 1 < s) {r : ℝ} (hr : r < 1 / s) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ r ≤ amp s n := by
  have h0 : 0 < (s - 1) ^ (-(1 - 1 / s)) := Real.rpow_pos_of_pos (sub_pos.2 hs) _
  have h1 := ((tendsto_rpow_atTop (sub_pos.2 hr)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop h0
  filter_upwards [h1.eventually_ge_atTop K, eventually_gt_atTop 0] with n h2 h3
  have h3 : (0 : ℝ) < n := by exact_mod_cast h3
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h3.le r)
  rwa [Function.comp, mul_assoc, ← Real.rpow_add h3, sub_add_cancel, ← amp_growth hs] at h4

theorem log_le_amp (hs : 1 < s) (hs' : s < 3 / 2) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * log n ≤ amp s n := by
  have hr : (1 / 2 : ℝ) < 1 / s := by
    rw [div_lt_div_iff₀ two_pos (by linarith)]; linarith
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
  filter_upwards [amp_ge hs hr |K|, tendsto_natCast_atTop_atTop.eventually h1] with n h2 h3
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
  calc K * log n ≤ |K * log n| := le_abs_self _
    _ = |K| * |log n| := abs_mul _ _
    _ ≤ |K| * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    _ ≤ _ := h2

theorem amp_small (hs : 1 < s) : Tendsto (fun n : ℕ => amp s n / n) atTop (𝓝 0) := by
  have h1 : 1 / s - 1 < 0 := by rw [sub_neg, div_lt_one (by linarith)]; exact hs
  have h2 := ((tendsto_rpow_neg_atTop (neg_pos.2 h1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((s - 1) ^ (-(1 - 1 / s)))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n h3
  have h3 : (0 : ℝ) < n := by exact_mod_cast h3
  rw [Function.comp, neg_neg, Real.rpow_sub_one h3.ne', amp_growth hs, mul_div_assoc]

theorem amp_top (hs : 1 < s) : Tendsto (amp s) atTop atTop := by
  have h0 : 0 < (s - 1) ^ (-(1 - 1 / s)) := Real.rpow_pos_of_pos (sub_pos.2 hs) _
  refine (((tendsto_rpow_atTop (show 0 < 1 / s by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop h0).congr fun n => ?_
  rw [amp_growth hs]; rfl

/-- From some `n` on all strengths up to `M` occur. -/
theorem eventually_reach (hs : 1 < s) (M : ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ M ≤ n * (s - 1) :=
  (eventually_ge_atTop 1).and (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (sub_pos.2 hs)).eventually_ge_atTop M)

/-- **The windows in the examples.** -/
theorem window_ex (hs : 1 < s) (hs' : s < 3 / 2) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) (h2 : lam₁ < M)
    {ε M' : ℝ} (hε : ε ≤ lam₀) (hM' : M ≤ M') :
    Window (ex s) univ ε M' 0 (fun n => spot s n M) (fun _ => ⊤)
      (fun n => amp s n * M ^ (1 - 1 / s)) (far s M lam₁) (far s M lam₀) := by
  have hM : 0 < M := by linarith
  have hθ : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one (by linarith)]; exact hs
  have g0 := Real.rpow_pos_of_pos h0 (1 - 1 / s)
  have g1 := sub_pos.2 (Real.rpow_lt_rpow h0.le h1 hθ)
  have g2 := sub_pos.2 (Real.rpow_lt_rpow (h0.trans h1).le h2 hθ)
  have g3 := Real.rpow_pos_of_pos hM (1 - 1 / s)
  have hr : (2 / 3 : ℝ) < 1 / s := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have ev := eventually_reach hs M
  constructor
  · filter_upwards [ev] with n hn
    have h3 := frame_ex hs hn.1 hM hn.2
    exact { h3 with small := fun x hx => (h3.small x hx).trans hM' }
  · filter_upwards [ev] with n hn
    exact (ex_anti hs).mono fun x hx =>
      (le_spot hs hM hn.2).trans (EReal.coe_lt_coe_iff.1 hx.1).le
  · filter_upwards [amp_ge hs hr (24 / (M ^ (1 - 1 / s) - lam₁ ^ (1 - 1 / s)))] with n h3
    rwa [div_mul_eq_mul_div, div_le_iff₀ g2] at h3
  · refine ((amp_top hs).atTop_mul_const g1).congr fun n => ?_
    rw [far, far]; ring
  · intro C
    filter_upwards [log_le_amp hs hs' (C / lam₀ ^ (1 - 1 / s))] with n h3
    rw [div_mul_eq_mul_div, div_le_iff₀ g0] at h3
    rw [far]; linarith
  · intro C
    have h3 : 0 < 1 / 4 / M ^ (1 - 1 / s) := by positivity
    filter_upwards [log_le_amp hs hs' (C / M ^ (1 - 1 / s)),
      (amp_small hs).eventually (ge_mem_nhds h3), eventually_gt_atTop 0] with n h4 h5 h6
    have h6 : (0 : ℝ) < n := by exact_mod_cast h6
    rw [div_mul_eq_mul_div, div_le_iff₀ g3] at h4
    rw [div_le_iff₀ h6, div_mul_eq_mul_div, le_div_iff₀ g3] at h5
    have h7 : 0 < amp s n * lam₀ ^ (1 - 1 / s) := by
      rw [amp_growth hs]
      have := sub_pos.2 hs
      positivity
    rw [far]; linarith
  · filter_upwards [ev] with n hn x hx
    exact hε.trans ((mem_between hs hn.1 h0 h1 h2 hn.2).1 hx).2.1.le
  · intro L η hL hη
    have hc : ContinuousOn (fun t : ℝ => t ^ (1 / (1 - 1 / s)))
        (Icc (lam₀ ^ (1 - 1 / s)) (lam₁ ^ (1 - 1 / s))) :=
      continuousOn_id.rpow_const fun x hx => .inr (by positivity)
    obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) η hη
    filter_upwards [ev, (amp_top hs).eventually_gt_atTop (L / δ)] with n hn h4 x hx x' hx' h5
    have hA := amp_pos hs hn.1
    obtain ⟨a1, a2⟩ := (mem_between hs hn.1 h0 h1 h2 hn.2).1 hx
    obtain ⟨b1, b2⟩ := (mem_between hs hn.1 h0 h1 h2 hn.2).1 hx'
    have h6 := le_spot hs hM hn.2
    rw [place_ex hs hn.1 h6 a1, place_ex hs hn.1 h6 b1, sub_sub_sub_cancel_left, ← mul_sub,
      abs_mul, abs_of_pos hA, abs_sub_comm] at h5
    have key : ∀ t ∈ Ioo lam₀ lam₁, t ^ (1 - 1 / s) ∈
        Icc (lam₀ ^ (1 - 1 / s)) (lam₁ ^ (1 - 1 / s)) ∧
        (t ^ (1 - 1 / s)) ^ (1 / (1 - 1 / s)) = t := fun t ht => by
      have ht0 := h0.trans ht.1
      refine ⟨⟨Real.rpow_le_rpow h0.le ht.1.le hθ.le, Real.rpow_le_rpow ht0.le ht.2.le hθ.le⟩, ?_⟩
      rw [← Real.rpow_mul ht0.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
    have h7 := h3 _ (key _ a2).1 _ (key _ b2).1 (by
      rw [Real.dist_eq]
      rw [div_lt_iff₀ hδ] at h4
      exact lt_of_mul_lt_mul_left (h5.trans_lt h4) hA.le)
    rw [(key _ a2).2, (key _ b2).2, Real.dist_eq] at h7
    exact h7.le

end TameBins.Profile.Rho
