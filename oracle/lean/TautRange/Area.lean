import TautRange.Stop
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-! # The mean of the maximum as an integral

The two halves of the path are independent, so the maximum exceeds x with probability
1 - (1-ψ(x))². In q = exp(-x/2) the bounds for ψ are polynomials, and the integral of
2ψ - ψ² between two values of q is a rational number. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.TautRange
open OracleCount.Penalised.Local (Path)

/-- The chance that the maximum is at least x. -/
def phi (x : ℝ) : ℝ := 1 - (1 - psi x)^2

theorem max_tail {x : ℝ} : two.real {p | x ≤ M p} = phi x := by
  have h1 : {p | x ≤ M p} =ᵐ[two] ((Reach x)ᶜ ×ˢ (Reach x)ᶜ : Set (Path × Path))ᶜ := by
    filter_upwards [Z_top] with p hp
    change x ≤ M p ↔ ¬ (p.1 ∉ Reach x ∧ p.2 ∉ Reach x)
    constructor
    · rintro h ⟨h2, h3⟩
      rcases le_total 0 (Z p) with h4 | h4
      · refine h2 ⟨(Z p).toNNReal, ?_⟩
        rw [low, ← X_right h4, Real.coe_toNNReal _ h4]; exact h
      · refine h3 ⟨(-Z p).toNNReal, ?_⟩
        rw [low, ← X_left h4, Real.coe_toNNReal _ (neg_nonneg.2 h4), neg_sq]; exact h
    · intro h
      rw [not_and_or, not_not, not_not] at h
      rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
      · have h5 := hp s
        rw [X_right s.coe_nonneg, Real.toNNReal_coe] at h5
        exact hs.trans h5
      · have h5 := hp (-s)
        rw [X_left (neg_nonpos.2 s.coe_nonneg), neg_neg, Real.toNNReal_coe, neg_sq] at h5
        exact hs.trans h5
  have hc := (reach_measurable x).compl
  rw [measureReal_congr h1, probReal_compl_eq_one_sub (hc.prod hc), measureReal_prod_prod,
    probReal_compl_eq_one_sub (reach_measurable x), phi, psi, sq]

theorem mean_eq : ∫ p, M p ∂two = ∫ x in Ioi (0:ℝ), phi x := by
  rw [M_int.integral_eq_integral_meas_le M_nonneg]
  simp only [max_tail]

theorem mean_pos : 0 < ∫ p, M p ∂two := by
  have hp := Real.pi_pos
  have h := var_ge (a := (1/(4*Real.pi))^(1/3:ℝ)) (by positivity) (by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num; field_simp)
  have : (0:ℝ) < ((1/(4*Real.pi))^(1/3:ℝ))^2 := by positivity
  rw [mean_max M_int]; linarith

theorem phi_int : IntegrableOn phi (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [← mean_eq]; exact mean_pos.ne'

theorem psi_mem (x : ℝ) : psi x ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  have := psi_mem x; unfold phi; nlinarith [this.1, this.2]

theorem phi_le_one (x : ℝ) : phi x ≤ 1 := by unfold phi; nlinarith [sq_nonneg (1 - psi x)]

/-! ### The polynomial in q -/

theorem ev_mulL (s : Int) (l m : List Int) (x : ℝ) : ev (mulL s l m) x = s * ev l x * ev m x := by
  induction l with
  | nil => simp [mulL, ev]
  | cons a l ih => rw [mulL, ev_addMul, ev, ev, ih]; push_cast; ring

/-- The antiderivative for real q. -/
def primR : ℕ → List Int → ℝ → ℝ
  | _, [], _ => 0
  | k, a :: l, q => a / ((k + 1 : ℕ) : ℝ) + q * primR (k+1) l q

theorem primR_cast (k : ℕ) (l : List Int) (q : ℚ) : primR k l q = (prim k l q : ℚ) := by
  induction l generalizing k with
  | nil => simp [primR, prim]
  | cons a l ih => rw [primR, prim, ih]; push_cast; ring

theorem primR_deriv (k : ℕ) (l : List Int) (q : ℝ) :
    HasDerivAt (fun q => q^(k+1) * primR k l q) (q^k * ev l q) q := by
  induction l generalizing k with
  | nil => simpa [primR, ev] using hasDerivAt_const q (0:ℝ)
  | cons a l ih =>
    have h1 := ((hasDerivAt_pow (k+1) q).const_mul ((a:ℝ) / ((k + 1 : ℕ) : ℝ))).add (ih (k+1))
    have e : (fun q => q^(k+1) * primR k (a :: l) q) =
        (fun q => (a:ℝ) / ((k + 1 : ℕ) : ℝ) * q^(k+1)) + fun q => q^(k+1+1) * primR (k+1) l q := by
      funext q; simp only [primR, Pi.add_apply]; ring
    rw [e]
    refine h1.congr_deriv ?_
    rw [ev, Nat.add_sub_cancel]
    have : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ this]; ring

/-- The antiderivative of the bound, for real q. -/
def areaR (s d : Int) (c : List Int) (q : ℝ) : ℝ := 2 * (q * primR 0 (den s d c) q)

theorem areaR_cast (s d : Int) (c : List Int) (q : ℚ) : areaR s d c q = (area s d c q : ℚ) := by
  rw [areaR, area, primR_cast]; push_cast; ring

/-- The polynomial bound at x. -/
def bd (c : List Int) (x : ℝ) : ℝ := psum c 1 0 x

theorem tsum_zero (c : List Int) (j : Int) (q : ℝ) : tsum c j 0 q = ev c q := by
  induction c generalizing j with
  | nil => rfl
  | cons a c ih => rw [tsum, ev, ih, fe]; simp

theorem bd_eq (c : List Int) (x : ℝ) : bd c x = Real.exp (-x/2) * ev c (Real.exp (-x/2)) := by
  rw [bd, psum_eq, tsum_zero]; simp

theorem bd_cont (c : List Int) : Continuous (bd c) := by
  have h : Continuous (ev c) := by
    induction c with
    | nil => exact continuous_const
    | cons a c ih => exact continuous_const.add (continuous_id.mul ih)
  have : bd c = fun x => Real.exp (-x/2) * ev c (Real.exp (-x/2)) := funext (bd_eq c)
  rw [this]; fun_prop

theorem area_deriv (s d : Int) (c : List Int) (x : ℝ) :
    HasDerivAt (fun x => -areaR s d c (Real.exp (-x/2))) (2*s*d*bd c x - bd c x^2) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x/2)) (Real.exp (-x/2) * (-1/2)) x :=
    (((hasDerivAt_id' x).neg).div_const 2).exp
  have h2 := ((primR_deriv 0 (den s d c) (Real.exp (-x/2))).const_mul 2).comp x h1
  have e : (fun x => -areaR s d c (Real.exp (-x/2))) =
      -((fun q => 2 * (q^(0+1) * primR 0 (den s d c) q)) ∘ fun x : ℝ => Real.exp (-x/2)) := by
    funext x; simp [areaR]
  rw [e]
  refine h2.neg.congr_deriv ?_
  rw [bd_eq, den, ev_addMul, ev, ev_mulL]; push_cast; ring

/-- The value of x for q. -/
def xq (q : ℝ) : ℝ := -(2 * Real.log q)

theorem exp_xq {q : ℝ} (hq : 0 < q) : Real.exp (-xq q/2) = q := by
  rw [xq, show -(-(2 * Real.log q))/2 = Real.log q by ring, Real.exp_log hq]

theorem xq_le {a b : ℝ} (hb : 0 < b) (h : b ≤ a) : xq a ≤ xq b := by
  have := Real.log_le_log hb h; unfold xq; linarith

theorem xq_nonneg {a : ℝ} (ha : 0 < a) (h : a ≤ 1) : 0 ≤ xq a := by
  have := Real.log_nonpos ha.le h; unfold xq; linarith

theorem win_int (s d : Int) (c : List Int) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in xq a..xq b, (2*s*d*bd c x - bd c x^2) = areaR s d c a - areaR s d c b := by
  have hc := bd_cont c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => area_deriv s d c x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), exp_xq ha, exp_xq hb]; ring

theorem phi_win {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable phi volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (phi_int.mono_set fun _ hx => lt_of_le_of_lt ha hx.1)

/-- The lower bound for the integral over a window. Here c is minus the list of the coefficients. -/
theorem win_ge {d : Int} {c : List Int} (hc : ∀ x, 0 ≤ x → -bd c x ≤ d * psi x) (hd : 0 ≤ d)
    {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1) :
    areaR (-1) d c a - areaR (-1) d c b ≤ (d:ℝ)^2 * ∫ x in xq a..xq b, phi x := by
  have h0 := xq_nonneg (hb.trans_le hab) ha
  have hbc := bd_cont c
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  rw [← win_int (-1) d c (hb.trans_le hab) hb, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (xq_le hb hab)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((phi_win h0 (xq_le hb hab)).const_mul _) fun x hx => ?_
  have h1 := hc x (h0.trans hx.1)
  obtain ⟨h2, h3⟩ := psi_mem x
  have h4 : (d:ℝ) * psi x ≤ d := mul_le_of_le_one_right hd' h3
  unfold phi; push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 2*d - d*psi x + bd c x)]

theorem point_le {d : Int} {c : List Int} {x : ℝ} (hc : d * psi x ≤ bd c x) (hd : 0 ≤ d)
    (h1 : bd c x ≤ d) : (d:ℝ)^2 * phi x ≤ 2*((1:Int):ℝ)*d*bd c x - bd c x^2 := by
  obtain ⟨h2, h3⟩ := psi_mem x
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (d:ℝ) * psi x ≤ d := mul_le_of_le_one_right hd' h3
  unfold phi; push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0:ℝ) ≤ 2*d - d*psi x - bd c x)]

theorem exp_mem {a x : ℝ} (ha : 0 < a) (hx : xq a ≤ x) : Real.exp (-x/2) ∈ Icc (0:ℝ) a := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [← exp_xq ha]; exact Real.exp_le_exp.2 (by linarith)

/-- The upper bound for the integral over a window. -/
theorem win_le {d : Int} {c : List Int} (hc : ∀ x, 0 ≤ x → d * psi x ≤ bd c x) (hd : 0 ≤ d)
    {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1) (h1 : ∀ q ∈ Icc 0 a, q * ev c q ≤ d) :
    (d:ℝ)^2 * (∫ x in xq a..xq b, phi x) ≤ areaR 1 d c a - areaR 1 d c b := by
  have h0 := xq_nonneg (hb.trans_le hab) ha
  have hbc := bd_cont c
  rw [← win_int 1 d c (hb.trans_le hab) hb, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (xq_le hb hab)
    ((phi_win h0 (xq_le hb hab)).const_mul _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
  refine point_le (hc x (h0.trans hx.1)) hd ?_
  rw [bd_eq]; exact h1 _ (exp_mem (hb.trans_le hab) hx.1)

/-- The upper bound for the rest of the integral. -/
theorem tail_le {d : Int} {c : List Int} (hc : ∀ x, 0 ≤ x → d * psi x ≤ bd c x) (hd : 0 ≤ d)
    {a : ℝ} (h0 : 0 < a) (ha : a ≤ 1) (h1 : ∀ q ∈ Icc 0 a, q * ev c q ≤ d) :
    (d:ℝ)^2 * (∫ x in Ioi (xq a), phi x) ≤ areaR 1 d c a := by
  have hx0 := xq_nonneg h0 ha
  have hp (x : ℝ) (hx : x ∈ Ioi (xq a)) := point_le (hc x (hx0.trans (le_of_lt hx))) hd
    (by rw [bd_eq]; exact h1 _ (exp_mem h0 (le_of_lt hx)))
  have hnn (x : ℝ) (hx : x ∈ Ioi (xq a)) : 0 ≤ 2*((1:Int):ℝ)*d*bd c x - bd c x^2 :=
    (mul_nonneg (sq_nonneg _) (phi_nonneg x)).trans (hp x hx)
  have hlim : Tendsto (fun x => -areaR 1 d c (Real.exp (-x/2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.exp (-x/2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot).atBot_div_const two_pos)
    have h3 : ContinuousAt (areaR 1 d c) 0 := by
      have := ((primR_deriv 0 (den 1 d c) 0).const_mul 2).continuousAt
      have e : areaR 1 d c = fun q => 2 * (q^(0+1) * primR 0 (den 1 d c) q) := by
        funext q; simp [areaR]
      rw [e]; exact this
    have h4 := (h3.tendsto.comp h2).neg
    simpa [areaR, Function.comp_def] using h4
  have hi := integrableOn_Ioi_deriv_of_nonneg' (fun x _ => area_deriv 1 d c x) hnn hlim
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => area_deriv 1 d c x) hnn hlim
  rw [exp_xq h0, zero_sub, neg_neg] at hv
  rw [← hv, ← integral_const_mul]
  exact setIntegral_mono_on ((phi_int.mono_set (Ioi_subset_Ioi hx0)).const_mul _) hi
    measurableSet_Ioi hp

theorem ev_map (u : Int) (l : List Int) (x : ℝ) : ev (l.map (u * ·)) x = u * ev l x := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => rw [List.map_cons, ev, ev, ih]; push_cast; ring

theorem ev_scl (u v : Int) (hv : 0 < v) (l : List Int) (x : ℝ) :
    ev (scl u v l) x = v^l.length * ev l (u*x/v) := by
  have : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  induction l with
  | nil => simp [scl, ev]
  | cons a l ih =>
    rw [scl, ev, ev, ev_map, ih, List.length_cons]; push_cast
    rw [pow_succ]; field_simp

theorem cap_sound {u v d : Int} {c : List Int} (hu : 0 < u) (hv : 0 < v)
    (h : capOk u v d c = true) : ∀ q ∈ Icc (0:ℝ) (u/v), q * ev c q ≤ d := by
  intro q hq
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have h1 := pos_sound h (x := q*v/u) ⟨by have := hq.1; positivity, by
    rw [div_le_one hu']; exact (le_div_iff₀ hv').1 hq.2⟩
  rw [ev_scl _ _ hv, show u*(q*v/u)/(v:ℝ) = q by field_simp] at h1
  have h2 := nonneg_of_mul_nonneg_right h1 (by positivity)
  rw [ev_addMul] at h2
  simp only [ev] at h2
  push_cast at h2; linarith

end OracleCount.TautRange
