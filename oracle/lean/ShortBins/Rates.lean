import ShortBins.Counts
import ShortBins.Units
import Mathlib.Tactic

/-! # The range of widths

The least width w satisfies n^κ ≤ n² w ≤ n^(3/5-κ). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot

/-- Least widths between n^(κ-2) and n^(-7/5-κ). -/
structure InRange (κ : ℝ) (w : ℕ → ℝ) : Prop where
  pos : 0 < κ
  mem : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ)

/-- The squared sample size times the least width. -/
def uu (w : ℕ → ℝ) (n : ℕ) : ℝ := n^2*w n

variable {κ : ℝ} {w : ℕ → ℝ} (hr : InRange κ w)
include hr

theorem InRange.u_top : Tendsto (uu w) atTop atTop :=
  tendsto_atTop_mono' atTop (hr.mem.mono fun _ h => h.1)
    ((tendsto_rpow_atTop hr.pos).comp tendsto_natCast_atTop_atTop)

theorem InRange.u_one : ∀ᶠ n in atTop, 1 ≤ uu w n := hr.u_top.eventually_ge_atTop 1

theorem InRange.w_pos : ∀ᶠ n in atTop, 0 < w n := by
  filter_upwards [hr.u_one, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold uu at h
  by_contra hw
  push Not at hw
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (neg_nonneg.mpr hw)]

/-- Powers of u against powers of n. -/
theorem InRange.power_le {a b : ℝ} (ha : 0 ≤ a) (hab : 3/5*a ≤ b) :
    ∀ᶠ n : ℕ in atTop, uu w n^a*(n:ℝ)^(-b) ≤ (n:ℝ)^(-(κ*a)) := by
  filter_upwards [hr.mem, hr.u_one, eventually_gt_atTop 0] with n h h1 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc _ ≤ ((n:ℝ)^(3/5-κ))^a*(n:ℝ)^(-b) := by
        gcongr
        exact h.2
    _ = (n:ℝ)^((3/5-κ)*a+-b) := by rw [← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)

theorem InRange.power {a b : ℝ} (ha : 0 < a) (hab : 3/5*a ≤ b) :
    Tendsto (fun n : ℕ => uu w n^a*(n:ℝ)^(-b)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (mul_pos hr.pos ha)).comp tendsto_natCast_atTop_atTop) ?_
    (hr.power_le ha.le hab)
  filter_upwards [hr.u_one] with n h
  have : 0 ≤ uu w n := by linarith
  positivity

omit hr in
/-- The largest width of a bin that counts as short. -/
def beta (w : ℕ → ℝ) (n : ℕ) : ℝ := uu w n^(-(1/6):ℝ)*(n:ℝ)^(-(1/2):ℝ)

theorem InRange.nw : Tendsto (fun n : ℕ => n*w n) atTop (𝓝 0) := by
  refine (hr.power (a := 1) (b := 1) one_pos (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_one, Real.rpow_neg_one, uu]; field_simp

theorem InRange.beta_u : Tendsto (fun n : ℕ => beta w n*uu w n) atTop (𝓝 0) := by
  refine (hr.power (a := 5/6) (b := 1/2) (by norm_num) (by norm_num)).congr' ?_
  filter_upwards [hr.u_one] with n h
  have hu : 0 < uu w n := by linarith
  rw [beta, mul_right_comm]
  nth_rw 3 [← Real.rpow_one (uu w n)]
  rw [← Real.rpow_add hu]; norm_num

theorem InRange.beta_n : Tendsto (fun n : ℕ => uu w n^(2/3:ℝ)*(1/(n*beta w n))) atTop (𝓝 0) := by
  refine (hr.power (a := 5/6) (b := 1/2) (by norm_num) (by norm_num)).congr' ?_
  filter_upwards [hr.u_one, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu : 0 < uu w n := by linarith
  have e1 : (n:ℝ)*beta w n = uu w n^(-(1/6):ℝ)*(n:ℝ)^(1/2:ℝ) := by
    rw [beta, mul_left_comm]
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn']; norm_num
  rw [e1, mul_one_div, eq_div_iff (by positivity), mul_mul_mul_comm, ← Real.rpow_add hu,
    ← Real.rpow_add hn']
  norm_num

theorem InRange.beta_pos : ∀ᶠ n in atTop, 0 < beta w n := by
  filter_upwards [hr.u_one, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu : 0 < uu w n := by linarith
  unfold beta; positivity

theorem InRange.beta_zero : Tendsto (beta w) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr.beta_u
    (hr.beta_pos.mono fun _ h => h.le) ?_
  filter_upwards [hr.beta_pos, hr.u_one] with n h1 h2
  exact le_mul_of_one_le_right h1.le h2

theorem InRange.beta_n_one : ∀ᶠ n : ℕ in atTop, 1 ≤ n*beta w n := by
  filter_upwards [hr.beta_n.eventually (gt_mem_nhds one_pos), hr.beta_pos, hr.u_one,
    eventually_gt_atTop 0] with n h1 h2 h3 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 : 1 ≤ uu w n^(2/3:ℝ) := Real.one_le_rpow h3 (by norm_num)
  have h5 : 1/(n*beta w n) ≤ uu w n^(2/3:ℝ)*(1/(n*beta w n)) := le_mul_of_one_le_left (by positivity) h4
  have h6 := h5.trans h1.le
  rwa [div_le_one (by positivity)] at h6

theorem InRange.w_beta : Tendsto (fun n => w n/beta w n) atTop (𝓝 0) := by
  refine (hr.power (a := 7/6) (b := 3/2) (by norm_num) (by norm_num)).congr' ?_
  filter_upwards [hr.u_one, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu : 0 < uu w n := by linarith
  have e : w n = uu w n^(1:ℝ)*(n:ℝ)^(-2:ℝ) := by
    rw [Real.rpow_one, uu, Real.rpow_neg hn'.le, Real.rpow_ofNat]; field_simp
  rw [beta, eq_div_iff (by positivity), e, mul_mul_mul_comm, ← Real.rpow_add hu,
    ← Real.rpow_add hn']; norm_num

omit hr in
theorem small_event {n C ε w x : ℝ} {s : ℕ} (hn1 : 1 ≤ n) (hC : 0 ≤ C) (hε : 0 < ε) (hw : 0 < w)
    (hu : 1 ≤ n^2*w) (hx : 0 ≤ x) (h3 : 2*(4*ε+1)*C^s ≤ n) (h6 : x^s ≤ 1/n^14) :
    (n+1)*((1/(w/(4*ε))+1)*(C^s*x^s)) ≤ 1/n^9 := by
  have hn' : 0 < n := by linarith
  have h7 : 1/(w/(4*ε)) + 1 ≤ (4*ε+1)*n^2 := by
    have : 1/(w/(4*ε)) = 4*ε*(1/w) := by field_simp
    have h8 : 1/w ≤ n^2 := by rw [div_le_iff₀ hw]; exact hu
    rw [this]
    have : (1:ℝ) ≤ n^2 := one_le_pow₀ hn1
    have := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4*ε by positivity)
    linarith
  calc _ ≤ (2*n)*((4*ε+1)*n^2*(C^s*(1/n^14))) := by gcongr; linarith
    _ = 2*(4*ε+1)*C^s*(1/n^11) := by field_simp
    _ ≤ n*(1/n^11) := by gcongr
    _ = 1/n^10 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))

omit hr in
theorem pow_small {n x a : ℝ} {s : ℕ} (hn1 : 1 ≤ n) (h : x ≤ n^(-a)) (hx : 0 ≤ x) (hs : 14 ≤ s*a) :
    x^s ≤ 1/n^14 := by
  have hn' : 0 < n := by linarith
  refine (pow_le_pow_left₀ hx h s).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn'.le]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)

/-- **The counts are calm but on an event of small probability.** -/
theorem InRange.calm {f g : ℝ → ℝ} (hD : Dens f g) {F : ℝ} (hF0 : 0 < F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) {ε : ℝ} (hε : 0 < ε) : ∃ t₀ : ℕ, 2 ≤ t₀ ∧
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (∀ X, X ∉ E → Calm (w n/(4*ε)) (beta w n) t₀ X) ∧ (sampleLaw f n).real E ≤ 1/(n:ℝ)^9 := by
  obtain ⟨s, hs⟩ := exists_nat_ge (14/(κ*(5/6)))
  have hκ : 0 < κ*(5/6) := mul_pos hr.pos (by norm_num)
  have hs0 : 0 < s := by
    have : (0:ℝ) < s := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast this
  rw [div_le_iff₀ hκ] at hs
  obtain ⟨C, hC⟩ : ∃ C, C = 16*(2*Real.exp 1*F)^2/(4*ε) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨2*s, by omega, ?_⟩
  have h1 := (hr.beta_u.const_mul C).eventually (gt_mem_nhds (show C*0 < 1 by rw [mul_zero]; exact one_pos))
  have h2 := hr.w_beta.eventually (gt_mem_nhds (show (0:ℝ) < 16*ε/((2*s:ℕ):ℝ)^2 by positivity))
  have h3 := tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(4*ε+1)*C^s)
  filter_upwards [h1, h2, h3, hr.w_pos, hr.beta_pos, hr.u_one, eventually_gt_atTop 0,
    hr.power_le (a := 5/6) (b := 1/2) (by norm_num) (by norm_num)] with n h1 h2 h3 hw hβ hu hn h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : 0 < uu w n := by linarith
  have hx : 0 ≤ C*(beta w n*uu w n) := by positivity
  obtain ⟨E, e1, e2, e3⟩ := calm_prob (n := n) hD hF0.le hF (v := w n/(4*ε)) (β := beta w n)
    (t₀ := 2*s) (by positivity) (by omega) (by
      rw [div_lt_div_iff₀ hβ (by positivity)] at h2
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)
    (ρ := √(C*(beta w n*uu w n))) (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr
      ⟨zero_le_one, by linarith⟩) (by
      rw [Real.sq_sqrt hx]
      exact le_of_eq (by rw [hC, uu]; ring))
  refine ⟨E, e1, e2, e3.trans ?_⟩
  rw [pow_mul, Real.sq_sqrt hx, mul_pow]
  have h5 : beta w n*uu w n = uu w n^(5/6:ℝ)*(n:ℝ)^(-(1/2):ℝ) := by
    rw [beta, mul_right_comm]
    nth_rw 2 [← Real.rpow_one (uu w n)]
    rw [← Real.rpow_add hu0]; norm_num
  have h6 := pow_small (s := s) hn1 (h5.le.trans h4) (by positivity) hs
  exact small_event hn1 hC0.le hε hw hu (by positivity) h3 h6

variable {f : ℝ → ℝ}

theorem InRange.best_top (hc : 0 < cst f) : Tendsto (fun n => best f (uu w n)) atTop atTop := by
  refine (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp ?_
  have := hr.u_top.const_mul_atTop (show 0 < cst f/2 by positivity)
  exact this.congr fun n => by ring

omit hr in
/-- The unit of loss is a fixed multiple of u^(-2/3). -/
theorem unit_eq (hc : 0 < cst f) {u : ℝ} (hu : 0 < u) :
    unit f u*u^(2/3:ℝ) = (4*cst f)^(1/3:ℝ) := by
  have h1 : best f u^2 = (cst f/2)^(2/3:ℝ)*u^(2/3:ℝ) := by
    rw [best, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) hu.le]
    norm_num; congr 1; ring
  have h2 : 0 < u^(2/3:ℝ) := by positivity
  have h3 : 0 < (cst f/2)^(2/3:ℝ) := by positivity
  rw [unit, h1]
  have e : cst f/((cst f/2)^(2/3:ℝ)*u^(2/3:ℝ))*u^(2/3:ℝ) = cst f/(cst f/2)^(2/3:ℝ) := by field_simp
  rw [e, div_eq_iff h3.ne']
  have e2 : 4*cst f = 8*(cst f/2) := by ring
  rw [e2, Real.mul_rpow (by norm_num) (by positivity), mul_assoc, ← Real.rpow_add (by positivity)]
  have e3 : (8:ℝ)^(1/3:ℝ) = 2 := by
    rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [e3]; norm_num; ring

theorem InRange.unit_small (hc : 0 < cst f) {q : ℕ → ℝ}
    (h : Tendsto (fun n => uu w n^(2/3:ℝ)*q n) atTop (𝓝 0)) :
    Tendsto (fun n => q n/unit f (uu w n)) atTop (𝓝 0) := by
  have h2 := h.const_mul (1/(4*cst f)^(1/3:ℝ))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hr.u_one] with n hu
  have hu0 : 0 < uu w n := by linarith
  have := unit_pos hc hu0
  have : 0 < uu w n^(2/3:ℝ) := by positivity
  rw [← unit_eq hc hu0]; field_simp

end OracleCount.ShortBins
