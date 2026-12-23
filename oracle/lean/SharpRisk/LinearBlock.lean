module

public import SharpRisk.BlockLimit
public import SharpRisk.Squares

/-! # A crude lower bound for the linear density

For f = 1/2 + x the risk is at least of order n^{-2/3}. So the constant of the sharp risk is
positive. In every block of length n^{-1/3} either a zone near an end has no knot, which costs
bias, or there are knots near both ends, which costs variance. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-- The linear density, extended by constants. -/
abbrev lin : ℝ → ℝ := ext density

theorem lin_dens : Dens lin ((Ioc (0:ℝ) 1).indicator (deriv density)) := density_h1.dens

theorem lin_mass {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (r-l)/2 ≤ prim lin r - prim lin l ∧ prim lin r - prim lin l ≤ 3/2*(r-l) := by
  have hi := lin_dens.cont.intervalIntegrable (μ := volume) l r
  have hb : ∀ x ∈ Icc l r, 1/2 ≤ lin x ∧ lin x ≤ 3/2 := fun x hx => by
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hx.1, hx.2.trans hr⟩
    rw [lin, ext_eq hx']; exact density_bounds hx'
  rw [prim_sub lin_dens.cont]
  have h1 := intervalIntegral.integral_mono_on hlr intervalIntegrable_const hi
    fun x hx => (hb x hx).1
  have h2 := intervalIntegral.integral_mono_on hlr hi intervalIntegrable_const
    fun x hx => (hb x hx).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  constructor <;> linarith

/-- Approximating the linear density by a constant. -/
theorem lin_const {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (c : ℝ) :
    (r-l)^3/12 ≤ ∫ x in l..r, (c - lin x)^2 := by
  have h1 : ∫ x in l..r, (c - lin x)^2 = ∫ x in l..r, ((c-1/2) - x)^2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlr] at hx
    simp only [lin, ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩), density]
    ring
  rw [h1, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2), integral_pow]
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr hlr) (sq_nonneg ((c-1/2-l) - (r-l)/2))]

section
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem err_int (hB : FreePartition B) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable (fun x => histogram X B x - lin x) volume l r ∧
      IntervalIntegrable (fun x => (histogram X B x - lin x)^2) volume l r := by
  exact ⟨(hist_int X hB hl hlr hr).sub (lin_dens.cont.intervalIntegrable _ _),
    hist_err_int lin_dens.cont X hB hl hlr hr⟩

/-- Restricting the loss to a smaller interval. -/
theorem err_mono (hB : FreePartition B) {l r p q : ℝ} (hl : 0 ≤ l) (hlp : l ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hr : r ≤ 1) : (∫ x in p..q, (histogram X B x - lin x)^2) ≤
      ∫ x in l..r, (histogram X B x - lin x)^2 :=
  intervalIntegral.integral_mono_interval hlp hpq hqr (Eventually.of_forall fun _ => sq_nonneg _)
    (err_int hB hl (hlp.trans (hpq.trans hqr)) hr).2

/-- A zone without knots costs bias. -/
theorem no_knot_cost (hB : FreePartition B) {l r p q : ℝ} (hl : 0 ≤ l) (hlp : l ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hr : r ≤ 1) (h : ∀ x ∈ Ioo p q, ¬ IsKnot B x) :
    (q-p)^3/12 ≤ ∫ x in l..r, (histogram X B x - lin x)^2 := by
  obtain ⟨c, hc⟩ := const_of_no_knot X hB (hl.trans hlp) (hqr.trans hr) h
  refine le_trans ?_ (err_mono hB hl hlp hpq hqr hr)
  refine (lin_const (hl.trans hlp) hpq (hqr.trans hr) c).trans_eq ?_
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hc x hx]

/-- Two knots cost the variance between them. -/
theorem knots_cost (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B) {l r s t : ℝ}
    (hl : 0 ≤ l) (hls : l ≤ s) (hst : s < t) (htr : t ≤ r) (hr : r ≤ 1) (hs : IsKnot B s)
    (ht : IsKnot B t) : massErr lin X s t ^ 2 ≤
      (r-l) * ∫ x in l..r, (histogram X B x - lin x)^2 := by
  have hi := err_int (X := X) hB (hl.trans hls) hst.le (htr.trans hr)
  rw [← knot_integral lin_dens hn hX hB hst.le hs ht]
  refine (integral_cauchy hst hi.1 hi.2).trans ?_
  exact mul_le_mul (by linarith) (err_mono hB hl hls hst.le htr hr)
    (intervalIntegral.integral_nonneg_of_forall hst.le fun _ => sq_nonneg _) (by linarith)

/-- The cost of a block when its count error is large and those of the end zones are small. -/
theorem good_block (hn : 0 < n) (hX : ∀ i, 0 ≤ X i) (hB : FreePartition B) {z H θ A : ℝ}
    (hz : 0 ≤ z) (hH : 0 < H) (hzH : z + H ≤ 1) (hθ : 0 < θ) (hθ1 : θ < 1/2)
    (hnH : 1/8 ≤ n*H^3) (hA : n*(H/2) ≤ A)
    (h1 : ∀ s, z ≤ s → s ≤ z + θ*H → (n*massErr lin X z s)^4 ≤ A^2/4096)
    (h2 : ∀ t, z + H - θ*H ≤ t → t ≤ z + H → (n*massErr lin X t (z+H))^4 ≤ A^2/4096)
    (hY : A/4 ≤ (n*massErr lin X z (z+H))^2) :
    θ^3/96 ≤ n * ∫ x in z..z+H, (histogram X B x - lin x)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hθH : 0 < θ*H := by positivity
  have hθH1 : θ*H < H/2 := by nlinarith
  have hbias : θ^3/96 ≤ n*((θ*H)^3/12) := by
    have := mul_le_mul_of_nonneg_left hnH (show 0 ≤ θ^3/12 by positivity)
    linarith
  by_cases k1 : ∃ s ∈ Ioo z (z+θ*H), IsKnot B s
  swap
  · have h := no_knot_cost (X := X) hB hz le_rfl (show z ≤ z+θ*H by linarith)
      (show z+θ*H ≤ z+H by linarith) hzH fun x hx hk => k1 ⟨x, hx, hk⟩
    rw [add_sub_cancel_left] at h
    exact hbias.trans (mul_le_mul_of_nonneg_left h hn'.le)
  by_cases k2 : ∃ t ∈ Ioo (z+H-θ*H) (z+H), IsKnot B t
  swap
  · have h := no_knot_cost (X := X) hB hz (show z ≤ z+H-θ*H by linarith)
      (show z+H-θ*H ≤ z+H by linarith) le_rfl hzH fun x hx hk => k2 ⟨x, hx, hk⟩
    rw [sub_sub_cancel] at h
    exact hbias.trans (mul_le_mul_of_nonneg_left h hn'.le)
  obtain ⟨s, hs, ks⟩ := k1
  obtain ⟨t, ht, kt⟩ := k2
  have hst : s < t := by linarith [hs.2, ht.1]
  have h3 := knots_cost hn hX hB hz hs.1.le hst ht.2.le hzH ks kt
  have h4 := h1 s hs.1.le hs.2.le
  have h5 := h2 t ht.1.le ht.2.le
  rw [← massErr_add lin X hs.1.le (hst.le.trans ht.2.le),
    ← massErr_add lin X hst.le ht.2.le] at hY
  rw [add_sub_cancel_left] at h3
  set I := ∫ x in z..z+H, (histogram X B x - lin x)^2
  set a := n*massErr lin X z s with ha
  set b := n*massErr lin X t (z+H) with hb
  set m := massErr lin X s t with hm
  have sq_of {u : ℝ} (hu : u^4 ≤ A^2/4096) : u^2 ≤ A/64 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (u^2)^2 = u^4 := by ring
      _ ≤ A^2/4096 := hu
      _ = (A/64)^2 := by ring
  have h6 := sq_of h4
  have h7 := sq_of h5
  have h8 : A/16 ≤ (n*m)^2 := by
    have e : (n:ℝ)*(massErr lin X z s + (m + massErr lin X t (z+H))) = a + b + n*m := by
      rw [ha, hb]; ring
    rw [e] at hY
    nlinarith [sq_nonneg (a+b-n*m), sq_nonneg (a-b)]
  have h9 : (n:ℝ)*(H/2)/16 ≤ n*(H*(n*I)) := by
    have := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ n^2 by positivity)
    nlinarith
  have h10 : 1/32 ≤ n*I := by
    have h11 : (n*H)*(1/32) ≤ (n*H)*(n*I) := by linarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have h12 : θ^3 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  linarith

end

end OracleCount.SharpRisk
