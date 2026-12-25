module

public import TameBins.CriticalCutFlat
import Mathlib.Tactic

/-!
# The two sides of a place on an arm

The place is `e.pt v`, at the distance `t = exp (ρ v)`. Bounds for the mass between `e.pt v` and
`y`: `low_gap` and `far_gap` for `y` at a larger distance, `near_gap` and `high_gap` for `y` at a
smaller distance. The first two hold also if `y` lies beyond the arm.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Cut
open TameBins.Sparse.Ends OracleCount

variable {f : ℝ → ℝ} {e : End} {a b c u v w x y z p C : ℝ}

theorem loc_pt (e : End) (u : ℝ) : loc e (e.pt u) = u := by
  rw [loc, far_pt, Real.log_exp, ← mul_assoc, e.sq_rho, one_mul]

theorem loc_sub (e : End) (x v : ℝ) : |loc e x - v| = |Real.log (far e x) - e.ρ * v| := by
  rw [show loc e x - v = e.ρ * (Real.log (far e x) - e.ρ * v) by
    rw [loc]; linear_combination v * e.sq_rho,
    abs_mul, e.abs_rho, one_mul]

theorem f_at (e : End) (f : ℝ → ℝ) (v : ℝ) : f (e.pt v) = e.psi f v / Real.exp (e.ρ * v) := by
  rw [e.f_pt f, Real.exp_neg, inv_mul_eq_div]

theorem dist_at (h : Real.exp (e.ρ * v) ≤ far e y) :
    |y - e.pt v| = far e y - Real.exp (e.ρ * v) := by
  rw [← abs_far e, far_pt, abs_of_nonneg (sub_nonneg.2 h)]

theorem dist_at' (h : far e y ≤ Real.exp (e.ρ * v)) :
    |y - e.pt v| = Real.exp (e.ρ * v) - far e y := by
  rw [← abs_far e, far_pt, abs_of_nonpos (sub_nonpos.2 h)]; ring

/-- A place at a larger distance lies on the arm, or the end is a pole and the distance is at least
`exp (-b)`. -/
theorem on_arm (hv : b ≤ v) (h : Real.exp (e.ρ * v) ≤ far e y) :
    b ≤ loc e y ∨ e.ρ = -1 ∧ Real.exp (-b) ≤ far e y := by
  have h0 := (Real.exp_pos _).trans_le h
  rcases e.rho with h1 | h1
  · left
    rw [h1, one_mul] at h
    rw [loc, h1, one_mul]
    exact hv.trans ((Real.le_log_iff_exp_le h0).2 h)
  · refine or_iff_not_imp_left.2 fun h2 => ⟨h1, ?_⟩
    rw [loc, h1] at h2
    refine (Real.le_log_iff_exp_le h0).1 ?_
    linarith

/-- For large `v` the numbers `ψ(v) / t` are large, at a pole. -/
theorem Flat.beyond (h : Flat f e b) (hv : b + 1 ≤ v) (h1 : e.ρ = -1)
    (h2 : Real.exp (-b) ≤ far e y) :
    Real.exp (-((v - b) / 250)) * e.psi f b ≤ e.psi f v ∧
      Real.exp (v - b) / 2 ≤ (far e y - Real.exp (e.ρ * v)) / Real.exp (e.ρ * v) := by
  constructor
  · have h3 := h.le b self_mem_Ici v (by simp only [mem_Ici]; linarith)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    rwa [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ v - b)] at h3
  · rw [h1, neg_one_mul, sub_div, div_self (Real.exp_pos _).ne', le_sub_iff_add_le]
    have h3 : Real.exp (v - b) ≤ far e y / Real.exp (-v) := by
      rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
      rwa [show v - b + -v = -b by ring]
    linarith [Real.add_one_le_exp (v - b)]

/-- (b): the mean of the density over an interval that starts at `e.pt v` and leaves the end is at
most `f (e.pt v)`. -/
theorem low_gap (hf : Density f) (h : Flat f e b) : ∃ v₀, ∀ v ≥ v₀, ∀ y,
    Real.exp (e.ρ * v) < far e y →
      gapOf f (e.pt v) y ≤ e.psi f v / Real.exp (e.ρ * v) * |y - e.pt v| := by
  have hψ := h.pos b self_mem_Ici
  refine ⟨b + 1 + 4 / e.psi f b, fun v hv y hy => ?_⟩
  have h0 : 0 < 4 / e.psi f b := by positivity
  have hbv : b ≤ v := by linarith
  have ht := Real.exp_pos (e.ρ * v)
  rcases on_arm hbv hy.le with h1 | ⟨h1, h2⟩
  · rw [← f_at]
    refine gapOf_le hf fun s hs => ?_
    have h2 := far_mem e hs
    rw [far_pt, uIcc_of_le hy.le] at h2
    have h3 : 0 < far e s := ht.trans_le h2.1
    refine h.anti (by rwa [far_pt]) (by rw [far_pt]; exact h2.1) (by rwa [loc_pt]) ?_
    rcases e.rho with h4 | h4
    · rcases on_arm hbv h2.1 with h5 | h5
      · exact h5
      · rw [h4] at h5; norm_num at h5
    · refine h1.trans ?_
      rw [loc, loc, h4]
      linarith [Real.log_le_log h3 h2.2]
  · obtain ⟨h3, h4⟩ := h.beyond (v := v) (by linarith) h1 h2
    refine (gapOf_le_one f _ _).trans ?_
    rw [dist_at hy.le, div_mul_eq_mul_div, mul_div_assoc]
    calc 1 ≤ e.psi f b * ((v - b) / 2) / 2 := by
          have : 4 / e.psi f b ≤ v - b := by linarith
          rw [div_le_iff₀ hψ] at this
          linarith
      _ ≤ e.psi f b * Real.exp ((v - b) / 2) / 2 := by
          gcongr; linarith [Real.add_one_le_exp ((v - b) / 2)]
      _ ≤ e.psi f b * (Real.exp (-((v - b) / 250)) * Real.exp (v - b)) / 2 := by
          rw [← Real.exp_add]; gcongr; linarith
      _ = (Real.exp (-((v - b) / 250)) * e.psi f b) * (Real.exp (v - b) / 2) := by ring
      _ ≤ _ := mul_le_mul h3 h4 (by positivity) (psi_nonneg hf e v)

/-- (c) and the growth of the mass: it is at most a multiple of the root of the length. -/
theorem far_gap (hf : Density f) (h : Flat f e b) : ∃ C, 0 < C ∧ ∀ v ≥ b + 1, ∀ y,
    Real.exp (e.ρ * v) < far e y → Real.exp (e.ρ * v) ≤ |y - e.pt v| →
      gapOf f (e.pt v) y ≤ C * e.psi f v * √(|y - e.pt v| / Real.exp (e.ρ * v)) := by
  have hψ := h.pos b self_mem_Ici
  refine ⟨8 + 2 / e.psi f b, by positivity, fun v hv y hy hty => ?_⟩
  have hbv : b ≤ v := by linarith
  have hv0 := h.pos v hbv
  have ht := Real.exp_pos (e.ρ * v)
  rw [dist_at hy.le] at hty ⊢
  rcases on_arm hbv hy.le with h1 | ⟨h1, h2⟩
  · have hy0 := ht.trans hy
    have h2 := (h.gap hf hbv h1).1
    rw [pt_loc e hy0] at h2
    set d := |loc e y - v|
    have hd0 : 0 ≤ d := abs_nonneg _
    have hd : Real.exp (d / 2) ≤ 2 * √((far e y - Real.exp (e.ρ * v)) / Real.exp (e.ρ * v)) := by
      have h3 : d = Real.log (far e y) - e.ρ * v := by
        rw [show d = _ from loc_sub e y v, abs_of_nonneg]
        exact sub_nonneg.2 ((Real.le_log_iff_exp_le hy0).2 hy.le)
      have h4 : Real.exp d = far e y / Real.exp (e.ρ * v) := by
        rw [h3, Real.exp_sub, Real.exp_log hy0]
      rw [Real.exp_half, h4, show (2:ℝ) = √4 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le], ← Real.sqrt_mul (by norm_num),
        mul_div_assoc']
      refine Real.sqrt_le_sqrt ?_
      gcongr; linarith
    have h5 : d * Real.exp (d / 250) ≤ 4 * Real.exp (d / 2) := by
      calc d * Real.exp (d / 250) ≤ (4 * Real.exp (d / 4)) * Real.exp (d / 250) := by
            gcongr; linarith [Real.add_one_le_exp (d / 4)]
        _ = 4 * Real.exp (d / 4 + d / 250) := by rw [Real.exp_add]; ring
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ d * Real.exp (d / 250) * e.psi f v := by linarith
      _ ≤ 4 * (2 * √((far e y - Real.exp (e.ρ * v)) / Real.exp (e.ρ * v))) * e.psi f v := by
          refine mul_le_mul_of_nonneg_right (h5.trans ?_) hv0.le
          linarith
      _ = 8 * e.psi f v * √((far e y - Real.exp (e.ρ * v)) / Real.exp (e.ρ * v)) := by ring
      _ ≤ _ := by gcongr; linarith [show 0 < 2 / e.psi f b by positivity]
  · obtain ⟨h3, h4⟩ := h.beyond hv h1 h2
    refine (gapOf_le_one f _ _).trans ?_
    have h5 : Real.exp ((v - b) / 2) / 2 ≤
        √((far e y - Real.exp (e.ρ * v)) / Real.exp (e.ρ * v)) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ h4)
      rw [div_pow, ← Real.exp_natCast_mul]
      push_cast
      rw [mul_div_cancel₀ _ two_ne_zero]
      linarith [Real.exp_pos (v - b)]
    calc 1 = 2 / e.psi f b * (1 * e.psi f b) * (1 / 2) := by field_simp
      _ ≤ 2 / e.psi f b * (Real.exp (-((v - b) / 250) + (v - b) / 2) * e.psi f b) * (1 / 2) := by
          gcongr; exact Real.one_le_exp (by linarith)
      _ = 2 / e.psi f b * (Real.exp (-((v - b) / 250)) * e.psi f b) *
          (Real.exp ((v - b) / 2) / 2) := by rw [Real.exp_add]; ring
      _ ≤ 2 / e.psi f b * e.psi f v *
          √((far e y - Real.exp (e.ρ * v)) / Real.exp (e.ρ * v)) := by gcongr
      _ ≤ _ := by gcongr; linarith

theorem log_two_bounds : 0.693 < Real.log 2 ∧ Real.log 2 < 0.694 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- Places at a distance between `t / 2` and `t`. -/
theorem near_loc (hv : b + 1 ≤ v) (h1 : Real.exp (e.ρ * v) / 2 ≤ far e y)
    (h2 : far e y ≤ Real.exp (e.ρ * v)) : |loc e y - v| ≤ 1 ∧ b ≤ loc e y := by
  have ht := Real.exp_pos (e.ρ * v)
  have h0 : 0 < far e y := by linarith
  have h3 : |loc e y - v| ≤ 1 := by
    rw [loc_sub, abs_le]
    have h4 := Real.log_le_log h0 h2
    have h5 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp] at h4
    rw [Real.log_div ht.ne' two_ne_zero, Real.log_exp] at h5
    constructor <;> linarith [log_two_bounds.2]
  exact ⟨h3, by linarith [(abs_le.1 h3).1]⟩

theorem near_gap (hf : Density f) (h : Flat f e b) (hv : b + 1 ≤ v)
    (h1 : far e y ≤ Real.exp (e.ρ * v)) (h2 : |y - e.pt v| ≤ Real.exp (e.ρ * v) / 2) :
    gapOf f (e.pt v) y ≤ 3 * e.psi f v / Real.exp (e.ρ * v) * |y - e.pt v| := by
  have ht := Real.exp_pos (e.ρ * v)
  have hv0 := h.pos v (by simp only [mem_Ici]; linarith)
  rw [dist_at' h1] at h2
  refine gapOf_le hf fun s hs => ?_
  have h3 := far_mem e hs
  rw [far_pt, uIcc_of_ge h1] at h3
  have h4 : 0 < far e s := by linarith [h3.1]
  obtain ⟨h5, h6⟩ := near_loc (b := b) hv (by linarith [h3.1]) h3.2
  have h7 : Real.exp (|loc e s - v| / 250) ≤ 3 / 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 250) (by norm_num) (by norm_num)
    refine (Real.exp_le_exp.2 (by linarith)).trans (this.trans (by norm_num))
  have h8 : f s = e.psi f (loc e s) / far e s := by
    have := f_at e f (loc e s)
    rwa [← far_pt, pt_loc e h4] at this
  rw [h8]
  calc _ ≤ (3 / 2 * e.psi f v) / (Real.exp (e.ρ * v) / 2) := by
        gcongr
        · exact (h.le _ h6 v (by simp only [mem_Ici]; linarith)).trans (by gcongr)
        · linarith [h3.1]
    _ = _ := by field_simp

/-- The mean of the density between `e.pt v` and a place much closer to the end is larger than
`1.38 f (e.pt v)`. For an end of the line, `y` may lie before the arm. Then the mass is at least the
constant `q`, and there is less mass beyond `e.pt v`. -/
theorem high_gap (hf : Density f) (h : Flat f e b) : ∃ q, 0 < q ∧ ∃ v₀, ∀ v ≥ v₀, ∀ y,
    far e y < Real.exp (e.ρ * v) → (e.ρ = 1 ∨ 0 < far e y) →
    Real.exp (e.ρ * v) / 2 < |y - e.pt v| → e.psi f v / 2 ≤ gapOf f (e.pt v) y ∧
      (1.38 * (e.psi f v / Real.exp (e.ρ * v)) * |y - e.pt v| ≤ gapOf f (e.pt v) y ∨
        q ≤ gapOf f (e.pt v) y ∧ ∀ y', Real.exp (e.ρ * v) < far e y' →
          gapOf f (e.pt v) y' ≤ q) := by
  have hψ := h.pos b self_mem_Ici
  have hb1 : b + 1 ∈ Ici b := by simp only [mem_Ici]; linarith
  have hq : 0 < gapOf f (e.pt (b + 1)) (e.pt b) := by
    refine lt_of_lt_of_le ?_ (h.gap hf hb1 self_mem_Ici).2
    have := h.pos _ hb1
    rw [show |b - (b + 1)| = 1 by rw [sub_add_cancel_left, abs_neg, abs_one]]
    positivity
  have htail := Exhaust.tail_top ((integrable_indicator_iff measurableSet_Ioi).2
    (integrableOn_psi hf.integrable e (measurableSet_Ioi (a := b))))
  obtain ⟨v₁, hv₁⟩ := eventually_atTop.1 (htail.eventually_lt_const hq)
  refine ⟨_, hq, max v₁ (b + 1), fun v hv y hy hy' hh => ?_⟩
  have hv1 : v₁ ≤ v := (le_max_left _ _).trans hv
  have hbv : b + 1 ≤ v := (le_max_right _ _).trans hv
  have hbv' : v ∈ Ici b := by simp only [mem_Ici]; linarith
  have hv0 := h.pos v hbv'
  have ht := Real.exp_pos (e.ρ * v)
  rw [dist_at' hy.le] at hh ⊢
  -- the place at half the distance
  set m := e.pt (v - e.ρ * Real.log 2)
  have hm : far e m = Real.exp (e.ρ * v) / 2 := by
    rw [far_pt, mul_sub, ← mul_assoc, e.sq_rho, one_mul, Real.exp_sub, Real.exp_log two_pos]
  obtain ⟨-, hmb⟩ := near_loc (e := e) (y := m) hbv (by rw [hm]) (by rw [hm]; linarith)
  have hg : 0.69 * e.psi f v ≤ gapOf f (e.pt v) m := by
    have h1 := (h.gap hf hbv' hmb).2
    rw [pt_loc e (by rw [hm]; positivity)] at h1
    have h2 : |loc e m - v| = Real.log 2 := by
      rw [loc_pt, sub_sub_cancel_left, abs_neg, abs_mul, e.abs_rho, one_mul,
        abs_of_pos (Real.log_pos one_lt_two)]
    rw [h2] at h1
    refine le_trans ?_ h1
    rw [← mul_assoc]
    gcongr
    have h3 := Real.add_one_le_exp (-(Real.log 2 / 250))
    obtain ⟨h4, h5⟩ := log_two_bounds
    nlinarith
  have hmy : m ∈ uIcc (e.pt v) y := by
    refine mem_far e ?_
    rw [far_pt, hm, uIcc_of_ge hy.le]; constructor <;> linarith
  refine ⟨by linarith [gapOf_mono f hmy], ?_⟩
  by_cases hs : 0 < far e y ∧ b ≤ loc e y
  · left
    have h1 : f m * |y - m| ≤ gapOf f m y := by
      refine le_gapOf hf fun s hs' => ?_
      have h2 := far_mem e hs'
      rw [hm, uIcc_of_ge (by linarith)] at h2
      have h3 := hs.1.trans_le h2.1
      refine h.anti h3 (by rw [hm]; exact h2.2) ?_ hmb
      rcases e.rho with h4 | h4
      · refine hs.2.trans ?_
        rw [loc, loc, h4]
        linarith [Real.log_le_log hs.1 h2.1]
      · refine hmb.trans ?_
        rw [loc, loc, h4, hm]
        linarith [Real.log_le_log h3 h2.2]
    have h2 : gapOf f (e.pt v) m ≤ f m * |m - e.pt v| := by
      refine gapOf_le hf fun s hs' => ?_
      have h2 := far_mem e hs'
      rw [far_pt, hm, uIcc_of_ge (by linarith)] at h2
      exact h.anti (by rw [hm]; positivity) (by rw [hm]; exact h2.1) hmb (near_loc hbv h2.1 h2.2).2
    rw [dist_at' (by rw [hm]; linarith), hm] at h2
    rw [← abs_far, hm, abs_of_nonpos (by linarith)] at h1
    rw [gapOf_add f hmy]
    set t := Real.exp (e.ρ * v)
    have h3 : 1.38 * (e.psi f v / t) ≤ f m := by
      rw [mul_div_assoc', div_le_iff₀ ht]; linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ t / 2 - far e y),
      mul_div_cancel₀ (e.psi f v) ht.ne']
  · right
    have hρ : e.ρ = 1 := by
      refine e.rho.resolve_right fun h1 => hs ?_
      have h2 := hy'.resolve_left (by rw [h1]; norm_num)
      refine ⟨h2, ?_⟩
      have h3 := Real.log_le_log h2 hy.le
      rw [Real.log_exp, h1] at h3
      rw [loc, h1]; linarith
    rw [hρ, one_mul] at hy ⊢
    have h1 : far e y ≤ Real.exp b := by
      by_cases h2 : 0 < far e y
      · have h3 : loc e y < b := not_le.1 fun h3 => hs ⟨h2, h3⟩
        rw [loc, hρ, one_mul, Real.log_lt_iff_lt_exp h2] at h3
        exact h3.le
      · linarith [Real.exp_pos b]
    have e1 : ∀ u, far e (e.pt u) = Real.exp u := fun u => by rw [far_pt, hρ, one_mul]
    constructor
    · have h2 : e.pt b ∈ uIcc (e.pt v) y := by
        refine mem_far e ?_
        rw [e1, e1, uIcc_of_ge hy.le]; exact ⟨h1, Real.exp_le_exp.2 hbv'⟩
      have h3 : e.pt (b + 1) ∈ uIcc (e.pt b) (e.pt v) := by
        refine mem_far e ?_
        rw [e1, e1, e1, uIcc_of_le (Real.exp_le_exp.2 hbv')]
        exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 hbv⟩
      refine le_trans ?_ (gapOf_mono f h2)
      rw [gapOf_comm, gapOf_comm f (e.pt v)]
      exact gapOf_mono f h3
    · intro y' h2
      have h3 := (Real.exp_pos v).trans h2
      have h4 : v ≤ loc e y' := by
        rw [loc, hρ, one_mul]; exact (Real.le_log_iff_exp_le h3).2 h2.le
      rw [← pt_loc e h3, gapOf_pt hf e h4, intervalIntegral.integral_of_le h4]
      have hi := integrableOn_psi hf.integrable e (measurableSet_Ioi (a := v))
      refine (setIntegral_mono_set hi (.of_forall fun s => psi_nonneg hf e s)
        (.of_forall Ioc_subset_Ioi_self)).trans ((le_of_eq ?_).trans (hv₁ v hv1).le)
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      exact (indicator_of_mem (lt_of_le_of_lt hbv' hs) _).symm

end TameBins.Profile.Tails.Cut
