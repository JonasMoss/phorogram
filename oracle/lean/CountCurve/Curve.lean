import CountCurve.Signed

/-! # The limiting curve

`curve θ F p q` is the limiting least cost at price p per bin and tilt q, for a density with
heights F and scaled slopes θ. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

/-- Scaled slopes θ and heights F, with bounds. -/
structure Profile (θ F : ℝ → ℝ) (m M Θ : ℝ) : Prop where
  slope_cont : Continuous θ
  height_cont : Continuous F
  pos : 0 < m
  low : ∀ y, m ≤ F y
  high : ∀ y, F y ≤ M
  slope : ∀ y, |θ y| ≤ Θ

def curve (θ F : ℝ → ℝ) (p q : ℝ) : ℝ := ∫ y in (0:ℝ)..1, F y * H (θ y) (p / F y) q

def curveAt (θ F : ℝ → ℝ) (p q : ℝ) (J : ℕ) : ℝ :=
  ∫ y in (0:ℝ)..1, F y * (mean (θ y) (p / F y) q J / J)

variable {θ F : ℝ → ℝ} {m M Θ p q : ℝ}

theorem H_low (x p : ℝ) (hq : |q| ≤ 1/2) : -(1800*V) - |p| ≤ H x p q := by
  have h1 := H_price_le x 0 p hq
  have h2 := (H_bounds x le_rfl hq).1
  rw [zero_sub, abs_neg] at h1; linarith

theorem mean_low (x p : ℝ) (hq : |q| ≤ 1/2) {J : ℕ} (hJ : 0 < J) :
    -(1800*V) - |p| ≤ mean x p q J / J := by
  have h := div_le_div_of_nonneg_right (mean_price_le x 0 p hq J) (Nat.cast_nonneg J)
  rw [zero_sub,abs_neg,add_div,mul_div_cancel_right₀ _ (by positivity : (J:ℝ) ≠ 0)] at h
  linarith [mean_lower x le_rfl hq J]

theorem H_le_mean (x p : ℝ) (hq : |q| ≤ 1/2) {J : ℕ} (hJ : 0 < J) : H x p q ≤ mean x p q J / J := by
  simpa only [H, Subadditive.lim] using
    (mean_subadditive_signed x p hq).lim_le_div (mean_limit_signed x p hq).bddBelow_range hJ.ne'

theorem mean_mul (x p : ℝ) (hq : |q| ≤ 1/2) (J : ℕ) :
    ∀ k : ℕ, mean x p q (k*J) ≤ k * mean x p q J := by
  intro k
  induction k with
  | zero =>
    have : mean x p q 0 = 0 := by
      refine (integral_congr_ae (ae_of_all _ fun W => ?_)).trans (integral_zero _ _)
      obtain ⟨l,hl,he⟩ := attained x p q 0 W
      have h0 := value_le x p q W (by simpa using Tiles.nil (0:ℝ) : Tiles 0 ((0:ℕ):ℝ) [])
      have : l = [] := by
        rcases hl with _ | ⟨hab, ht⟩
        · rfl
        · have := ht.ordered; norm_num at this hab; linarith
      simp only [he, this, total, List.map_nil, List.sum_nil]
    simp [this]
  | succ k ih =>
    have := mean_subadditive_signed x p hq (k*J) J
    rw [Nat.succ_mul]; push_cast; linarith

theorem mean_one (x p : ℝ) (hq : |q| ≤ 1/2) {J : ℕ} (hJ : 0 < J) :
    mean x p q J / J ≤ x^2/6 + |p| + 1800*V := by
  have h := mean_mul x p hq 1 J
  rw [mul_one] at h
  have h1 := mean_price_le x p 0 hq 1
  have h2 := (mean_bounds x le_rfl hq 1).2
  rw [sub_zero] at h1
  norm_num at h1 h2
  rw [div_le_iff₀ (by positivity)]
  have : (0:ℝ) < J := by positivity
  nlinarith

theorem H_high (x p : ℝ) (hq : |q| ≤ 1/2) : H x p q ≤ x^2/6 + |p| + 1800*V :=
  (H_le_mean x p hq one_pos).trans (mean_one x p hq one_pos)

section
variable (P : Profile θ F m M Θ)
include P

theorem Profile.F_pos (y : ℝ) : 0 < F y := P.pos.trans_le (P.low y)

theorem Profile.bound (p : ℝ) (y : ℝ) {u : ℝ}
    (h1 : -(1800*V) - |p/F y| ≤ u) (h2 : u ≤ θ y^2/6 + |p/F y| + 1800*V) :
    |F y*u| ≤ M*(Θ^2 + 1800*V) + |p| := by
  have hF := P.F_pos y
  have h3 : θ y^2 ≤ Θ^2 := by rw [← sq_abs (θ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (P.slope y) 2
  have h4 : |u| ≤ Θ^2 + 1800*V + |p/F y| := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg Θ, V_nonneg]
  rw [abs_mul, abs_of_pos hF]
  have h5 := mul_le_mul_of_nonneg_left h4 hF.le
  have h6 : F y * |p/F y| = |p| := by rw [abs_div, abs_of_pos hF]; field_simp
  have h7 := mul_le_mul_of_nonneg_right (P.high y)
    (add_nonneg (sq_nonneg Θ) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1800) V_nonneg))
  nlinarith

theorem Profile.mean_cont (p : ℝ) (hq : |q| ≤ 1/2) (J : ℕ) :
    Continuous fun y => F y * (mean (θ y) (p / F y) q J / J) := by
  have h1 : Continuous fun y => (θ y, p / F y) :=
    P.slope_cont.prodMk (continuous_const.div P.height_cont fun y => (P.F_pos y).ne')
  exact P.height_cont.mul (((CountCurve.mean_cont hq J).comp h1).div_const _)

theorem Profile.H_meas (p : ℝ) (hq : |q| ≤ 1/2) :
    Measurable fun y => F y * H (θ y) (p / F y) q := by
  refine measurable_of_tendsto_metrizable (fun J => (P.mean_cont p hq J).measurable) ?_
  exact tendsto_pi_nhds.mpr fun y => (mean_limit_signed (θ y) (p/F y) hq).const_mul (F y)

theorem Profile.H_int (p : ℝ) (hq : |q| ≤ 1/2) :
    IntervalIntegrable (fun y => F y * H (θ y) (p / F y) q) volume 0 1 := by
  refine (intervalIntegrable_const (c := M*(Θ^2 + 1800*V) + |p|)).mono_fun
    (P.H_meas p hq).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖F y * H (θ y) (p / F y) q‖ ≤ |(M * (Θ ^ 2 + 1800 * V) + |p| )|
  rw [Real.norm_eq_abs]
  exact (P.bound p y (H_low _ _ hq) (H_high _ _ hq)).trans (le_abs_self _)

theorem Profile.curveAt_tendsto (p : ℝ) (hq : |q| ≤ 1/2) :
    Tendsto (curveAt θ F p q) atTop (𝓝 (curve θ F p q)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M*(Θ^2 + 1800*V) + |p|)
    (Eventually.of_forall fun J => (P.mean_cont p hq J).aestronglyMeasurable) ?_
    intervalIntegrable_const (ae_of_all _ fun y _ =>
      (mean_limit_signed (θ y) (p/F y) hq).const_mul (F y))
  filter_upwards [eventually_gt_atTop 0] with J hJ
  exact ae_of_all _ fun y _ => (Real.norm_eq_abs _).le.trans
    (P.bound p y (mean_low _ _ hq hJ) (mean_one _ _ hq hJ))

theorem Profile.curve_le_at (p : ℝ) (hq : |q| ≤ 1/2) {J : ℕ} (hJ : 0 < J) :
    curve θ F p q ≤ curveAt θ F p q J :=
  intervalIntegral.integral_mono_on zero_le_one (P.H_int p hq)
    ((P.mean_cont p hq J).intervalIntegrable _ _) fun y _ =>
      mul_le_mul_of_nonneg_left (H_le_mean _ _ hq hJ) (P.F_pos y).le

theorem Profile.curve_price (p s : ℝ) (hq : |q| ≤ 1/2) :
    curve θ F p q ≤ curve θ F s q + |p-s| := by
  have h := intervalIntegral.integral_mono_on zero_le_one (P.H_int p hq)
    ((P.H_int s hq).add (intervalIntegrable_const (c := |p-s|))) fun y _ => by
      have hF := P.F_pos y
      have h1 := mul_le_mul_of_nonneg_left (H_price_le (θ y) (p/F y) (s/F y) hq) hF.le
      have h2 : F y * |p/F y - s/F y| = |p-s| := by
        rw [← sub_div, abs_div, abs_of_pos hF]; field_simp
      show _ ≤ F y * H (θ y) (s/F y) q + |p-s|
      linarith
  rw [intervalIntegral.integral_add (P.H_int s hq) intervalIntegrable_const] at h
  simpa [curve] using h

end

/-! ### The tilt -/

theorem H_concave (x p : ℝ) {a b s t : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s+t = 1) : s * H x p a + t * H x p b ≤ H x p (s*a+t*b) := by
  have hab : |s*a+t*b| ≤ 1/2 := by
    rw [abs_le] at *; constructor <;> nlinarith
  refine le_of_tendsto_of_tendsto'
    (((mean_limit_signed x p ha).const_mul s).add ((mean_limit_signed x p hb).const_mul t))
    (mean_limit_signed x p hab) fun n => ?_
  have h := integral_mono (((value_int_signed x p ha n).const_mul s).add
    ((value_int_signed x p hb n).const_mul t)) (value_int_signed x p hab n) fun W => by
      have := value_concave x p p a b n W hs ht hst
      rwa [show s*p+t*p = p by rw [← add_mul, hst, one_mul]] at this
  simp only [Pi.add_apply] at h
  rw [integral_add ((value_int_signed x p ha n).const_mul s)
    ((value_int_signed x p hb n).const_mul t), integral_const_mul, integral_const_mul] at h
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

/-- The kink at tilt zero, seen at scale q. -/
def kink (x p q : ℝ) : ℝ := (2*H x p 0 - H x p q - H x p (-q))/q

theorem kink_mono (x p : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    kink x p a ≤ kink x p b := by
  have hb0 := ha.trans_le hab
  have hb' : |b| ≤ 1/2 := by rwa [abs_of_pos hb0]
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hs : 0 ≤ a/b := by positivity
  have ht : 0 ≤ 1-a/b := by rw [sub_nonneg, div_le_one hb0]; exact hab
  have h1 := H_concave x p hb' h0 hs ht (by ring)
  have h2 := H_concave x p (a := -b) (by rwa [abs_neg]) h0 hs ht (by ring)
  have e1 : a/b*b + (1-a/b)*0 = a := by field_simp; ring
  have e2 : a/b*(-b) + (1-a/b)*0 = -a := by field_simp; ring
  rw [e1] at h1; rw [e2] at h2
  unfold kink
  rw [div_le_div_iff₀ ha hb0]
  have h3 : 2*H x p 0 - H x p a - H x p (-a) ≤ a/b*(2*H x p 0 - H x p b - H x p (-b)) := by linarith
  calc _ ≤ a/b*(2*H x p 0 - H x p b - H x p (-b))*b := mul_le_mul_of_nonneg_right h3 hb0.le
    _ = _ := by field_simp

theorem kink_nonneg (x p : ℝ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/2) : 0 ≤ kink x p a := by
  have h := H_concave x p (a := a) (b := -a) (by rwa [abs_of_pos ha])
    (by rwa [abs_neg, abs_of_pos ha]) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have e : 1/2*a + 1/2*(-a) = 0 := by ring
  rw [e] at h
  exact div_nonneg (by linarith) ha.le

theorem kink_tendsto (x p : ℝ) : Tendsto (kink x p) (𝓝[>] 0) (𝓝 0) := by
  have h := (brownian_deriv_signed x p).2
  have h1 := h.tendsto_slope_zero_right
  have h2 := h.tendsto_slope_zero_left
  have h3 : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    have := tendsto_neg_nhdsGT (a := (0:ℝ)); simpa using this
  have h4 := (h2.comp h3).sub h1
  rw [sub_self] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := (show 0 < t from ht).ne'
  simp only [Function.comp, zero_add, smul_eq_mul, kink]
  field_simp
  ring

variable (P : Profile θ F m M Θ)
include P

theorem Profile.kink_bound (p y : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2) :
    ‖F y * kink (θ y) (p/F y) q‖ ≤ 8*(M*(Θ^2 + 1800*V) + |p|) := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hF := P.F_pos y
  rw [Real.norm_of_nonneg (mul_nonneg hF.le (kink_nonneg _ _ hq hq'))]
  refine (mul_le_mul_of_nonneg_left (kink_mono _ _ hq hq' le_rfl) hF.le).trans ?_
  have a1 : |(1/2:ℝ)| ≤ 1/2 := by norm_num
  have a2 : |-(1/2:ℝ)| ≤ 1/2 := by norm_num
  have b0 := abs_le.mp (P.bound p y (H_low (θ y) (p/F y) h0) (H_high _ _ h0))
  have b1 := abs_le.mp (P.bound p y (H_low (θ y) (p/F y) a1) (H_high _ _ a1))
  have b2 := abs_le.mp (P.bound p y (H_low (θ y) (p/F y) a2) (H_high _ _ a2))
  have e : F y * kink (θ y) (p/F y) (1/2) = 2*(2*(F y*H (θ y) (p/F y) 0) -
      F y*H (θ y) (p/F y) (1/2) - F y*H (θ y) (p/F y) (-(1/2))) := by
    unfold kink; ring
  rw [e]
  linarith [b0.2, b1.1, b2.1]

theorem Profile.kink_tendsto (p : ℝ) : Tendsto (fun q =>
    (2*curve θ F p 0 - curve θ F p q - curve θ F p (-q))/q) (𝓝[>] 0) (𝓝 0) := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hs : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ q ≤ 1/2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with q h1 h2 using ⟨h1,h2⟩
  have e : ∀ᶠ q : ℝ in 𝓝[>] 0, (∫ y in (0:ℝ)..1, F y * kink (θ y) (p/F y) q) =
      (2*curve θ F p 0 - curve θ F p q - curve θ F p (-q))/q := by
    filter_upwards [hs] with q ⟨hq,hq'⟩
    have a1 : |q| ≤ 1/2 := by rwa [abs_of_pos hq]
    have a2 : |-q| ≤ 1/2 := by rwa [abs_neg]
    unfold curve
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((P.H_int p h0).const_mul 2) (P.H_int p a1), ← intervalIntegral.integral_sub
      (((P.H_int p h0).const_mul 2).sub (P.H_int p a1)) (P.H_int p a2),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [kink]; ring
  refine Tendsto.congr' e ?_
  have hz : (∫ y in (0:ℝ)..1, F y * 0) = 0 := by simp
  suffices h : Tendsto (fun q => ∫ y in (0:ℝ)..1, F y * kink (θ y) (p/F y) q) (𝓝[>] 0)
      (𝓝 (∫ y in (0:ℝ)..1, F y * 0)) by rwa [hz] at h
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 8*(M*(Θ^2 + 1800*V) + |p|)) ?_ ?_ intervalIntegrable_const
    (ae_of_all _ fun y _ => (CountCurve.kink_tendsto _ _).const_mul _)
  · filter_upwards [hs] with q ⟨hq,hq'⟩
    have a1 : |q| ≤ 1/2 := by rwa [abs_of_pos hq]
    have a2 : |-q| ≤ 1/2 := by rwa [abs_neg]
    have : (fun y => F y * kink (θ y) (p/F y) q) = fun y => (2*(F y * H (θ y) (p/F y) 0) -
        F y * H (θ y) (p/F y) q - F y * H (θ y) (p/F y) (-q))/q := by
      funext y; simp only [kink]; ring
    rw [this]
    exact ((((P.H_meas p h0).const_mul 2).sub (P.H_meas p a1)).sub
      (P.H_meas p a2)).div_const q |>.aestronglyMeasurable
  · filter_upwards [hs] with q ⟨hq,hq'⟩
    exact ae_of_all _ fun y _ => P.kink_bound p y hq hq'

/-- One small tilt serves all prices in a bounded range. -/
theorem Profile.tilt (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q, 0 < q ∧ q ≤ ε ∧ q ≤ 1/8 ∧
    ∀ p, |p| ≤ B → 2*curve θ F p 0 - curve θ F p q - curve θ F p (-q) ≤ ε*q := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have key : ∀ p0 : ℝ, ∃ q, 0 < q ∧ q ≤ 1/2 ∧
      2*curve θ F p0 0 - curve θ F p0 q - curve θ F p0 (-q) < ε/2*q := by
    intro p0
    have := (P.kink_tendsto p0).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨q, h1, h2, h3⟩ := (this.and (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))))).exists
    have hq : 0 < q := h2
    exact ⟨q, hq, h3, by rwa [div_lt_iff₀ hq] at h1⟩
  choose Q hQ hQ' hk using key
  obtain ⟨T, hT, hcov⟩ := (isCompact_Icc (a := -B) (b := B)).elim_nhds_subcover
    (fun p0 => Metric.ball p0 (ε*Q p0/8)) fun p0 _ => Metric.ball_mem_nhds _ (by
      have := hQ p0; positivity)
  have hmono : ∀ p a b, 0 < a → a ≤ b → b ≤ 1/2 →
      2*curve θ F p 0 - curve θ F p b - curve θ F p (-b) ≤ ε*b →
      2*curve θ F p 0 - curve θ F p a - curve θ F p (-a) ≤ ε*a := by
    intro p a b ha hab hb h
    have hb0 := ha.trans_le hab
    have a1 : |a| ≤ 1/2 := by rw [abs_of_pos ha]; linarith
    have a2 : |-a| ≤ 1/2 := by rwa [abs_neg]
    have b1 : |b| ≤ 1/2 := by rwa [abs_of_pos hb0]
    have b2 : |-b| ≤ 1/2 := by rwa [abs_neg]
    have e : ∀ q : ℝ, |q| ≤ 1/2 → |-q| ≤ 1/2 → 0 < q →
        2*curve θ F p 0 - curve θ F p q - curve θ F p (-q) =
        q * ∫ y in (0:ℝ)..1, F y * kink (θ y) (p/F y) q := by
      intro q q1 q2 q0
      unfold curve
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((P.H_int p h0).const_mul 2) (P.H_int p q1), ← intervalIntegral.integral_sub
        (((P.H_int p h0).const_mul 2).sub (P.H_int p q1)) (P.H_int p q2),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [kink]; field_simp
    have ki : ∀ q : ℝ, |q| ≤ 1/2 → |-q| ≤ 1/2 →
        IntervalIntegrable (fun y => F y * kink (θ y) (p/F y) q) volume 0 1 := by
      intro q q1 q2
      refine ((((P.H_int p h0).const_mul 2).sub (P.H_int p q1)).sub
        (P.H_int p q2)).div_const q |>.congr ?_
      exact fun y _ => by simp only [kink]; ring
    rw [e b b1 b2 hb0, mul_comm ε, mul_le_mul_iff_right₀ hb0] at h
    rw [e a a1 a2 ha, mul_comm ε, mul_le_mul_iff_right₀ ha]
    refine le_trans ?_ h
    exact intervalIntegral.integral_mono_on zero_le_one (ki a a1 a2) (ki b b1 b2) fun y _ =>
      mul_le_mul_of_nonneg_left (kink_mono _ _ ha hab hb) (P.F_pos y).le
  obtain ⟨q, hq, hqT⟩ : ∃ q > 0, ∀ p0 ∈ T, q ≤ Q p0 := by
    clear hcov hT
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a T _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      refine ⟨min q (Q a), lt_min hq (hQ a), fun p0 hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h p0 hp)
  refine ⟨min q (min ε (1/8)), by positivity, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun p hp => ?_⟩
  obtain ⟨p0, hp0, hpb⟩ := mem_iUnion₂.mp (hcov (abs_le.mp hp))
  rw [Metric.mem_ball, Real.dist_eq] at hpb
  have b1 : |Q p0| ≤ 1/2 := by rw [abs_of_pos (hQ p0)]; exact hQ' p0
  have b2 : |-Q p0| ≤ 1/2 := by rwa [abs_neg]
  refine hmono p _ (Q p0) (by positivity) ((min_le_left _ _).trans (hqT p0 hp0)) (hQ' p0) ?_
  have c0 := P.curve_price p p0 h0
  have c1 := P.curve_price p0 p b1
  have c2 := P.curve_price p0 p b2
  rw [abs_sub_comm] at c1 c2
  linarith [hk p0]

end OracleCount.CountCurve
