module

public import HaarRisk.WhiteField
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # The law of the gain when only halving is allowed

Let G be the gain of the best tree of halvings over no cut, on an interval of length h = eˣ. Then
G has the law of (h³/16 - Y² + G' + G'')⁺, where G' and G'' are the gains of two intervals of half
the length, Y is standard normal, and the three are independent (`gain_law`). -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Halving
open HaarRisk

/-- The menu with halving only. -/
def half : Finset ℝ := {1/2}

theorem half_mem : ∀ p ∈ half, p ∈ Ioo (0:ℝ) 1 := by
  intro p hp
  rw [Finset.mem_singleton.1 hp]
  norm_num

theorem half_ne : half.Nonempty := Finset.singleton_nonempty _

theorem val_half (p : half) : p.val = 1/2 := Finset.mem_singleton.1 p.2

/-- The oracle that may only halve, on a Brownian path. -/
abbrev field : SplitField pathLaw half := whiteField half_mem

def L (w : ℝ → ℝ) : ℝ → ℝ := zoom 1 0 (1/2) w
def R (w : ℝ → ℝ) : ℝ → ℝ := zoom 1 (1/2) 1 w

/-- Subtract the straight line. -/
def bridge (w : ℝ → ℝ) (t : ℝ) : ℝ := w t - w 1 * whiteEnd t

/-- The gain on an interval of length eˣ over no cut. -/
def gain (x : ℝ) (w : ℝ → ℝ) : ℝ := Real.exp (3*x)/12 + w 1^2 - Real.exp x * field.best x w

variable {x : ℝ} {w : ℝ → ℝ}

theorem wE0 : whiteEnd 0 = 0 := whiteEnd_eq ⟨le_rfl, zero_le_one⟩
theorem wE1 : whiteEnd 1 = 1 := whiteEnd_eq ⟨zero_le_one, le_rfl⟩
theorem wEh : whiteEnd (1/2) = 1/2 := whiteEnd_eq (by norm_num)

theorem L_eq (w : ℝ → ℝ) (t : ℝ) : L w t = √2 * (w (whiteEnd t/2) - w 0) := by
  rw [L, zoom, atTime, show (1:ℝ)*(1/2-0) = 2⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
  congr 3; ring

theorem R_eq (w : ℝ → ℝ) (t : ℝ) : R w t = √2 * (w (1/2 + whiteEnd t/2) - w (1/2)) := by
  rw [R, zoom, atTime, show (1:ℝ)*(1-1/2) = 2⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
  congr 3; ring

theorem L_zero (w : ℝ → ℝ) : L w 0 = 0 := by rw [L_eq, wE0]; simp
theorem R_zero (w : ℝ → ℝ) : R w 0 = 0 := by rw [R_eq, wE0]; simp
theorem L_one (w : ℝ → ℝ) : L w 1 = √2 * (w (1/2) - w 0) := by rw [L_eq, wE1]
theorem R_one (w : ℝ → ℝ) : R w 1 = √2 * (w 1 - w (1/2)) := by rw [R_eq, wE1]; norm_num

theorem s2 : √(2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)

theorem cost_leaf (x : ℝ) (w : ℝ → ℝ) :
    field.cost x w .leaf = Real.exp (2*x)/12 + Real.exp (-x) * w 1^2 := rfl

theorem cost_fork (x : ℝ) (w : ℝ → ℝ) (p : half) (T U : Shape half) :
    field.cost x w (.fork p T U) = 1/2 * field.cost (x-Real.log 2) (L w) T +
      1/2 * field.cost (x-Real.log 2) (R w) U := by
  have hp := val_half p
  have e1 : x + Real.log p.val = x - Real.log 2 := by
    rw [hp, one_div, Real.log_inv]; ring
  have e2 : x + Real.log (1-p.val) = x - Real.log 2 := by
    rw [hp, show (1:ℝ)-1/2 = 2⁻¹ by norm_num, Real.log_inv]; ring
  have e3 : field.left p w = L w := by change zoom 1 0 p.val w = _; rw [hp]; rfl
  have e4 : field.right p w = R w := by change zoom 1 p.val 1 w = _; rw [hp]; rfl
  rw [SplitField.cost, e1, e2, e3, e4, hp]
  norm_num

theorem exp_half (x : ℝ) : Real.exp (-(x-Real.log 2)) = 2*Real.exp (-x) := by
  rw [show -(x-Real.log 2) = Real.log 2 + -x by ring, Real.exp_add, Real.exp_log two_pos]

/-- No tree is better than the noise of the whole interval. -/
theorem cost_ge (T : Shape half) (hw : w 0 = 0) : Real.exp (-x) * w 1^2 ≤ field.cost x w T := by
  induction T generalizing x w with
  | leaf => rw [cost_leaf]; have := Real.exp_pos (2*x); linarith
  | fork p T U ih jh =>
    have h1 := ih (x := x-Real.log 2) (w := L w) (L_zero w)
    have h2 := jh (x := x-Real.log 2) (w := R w) (R_zero w)
    rw [cost_fork]
    rw [exp_half, L_one, mul_pow, s2, hw] at h1
    rw [exp_half, R_one, mul_pow, s2] at h2
    have := Real.exp_pos (-x)
    nlinarith [mul_nonneg this.le (sq_nonneg (w 1 - 2*w (1/2)))]

/-- A straight line changes the cost of all trees by the same amount. -/
theorem cost_line (T : Shape half) (hw : w 0 = 0) (c : ℝ) :
    field.cost x (fun t => w t + c*whiteEnd t) T =
      field.cost x w T + Real.exp (-x)*((w 1 + c)^2 - w 1^2) := by
  induction T generalizing x w c with
  | leaf => simp only [cost_leaf, wE1]; ring
  | fork p T U ih jh =>
    have e1 : L (fun t => w t + c*whiteEnd t) = fun t => L w t + (√2*c/2)*whiteEnd t := by
      funext t
      have := whiteEnd_mem t
      rw [L_eq, L_eq, wE0, whiteEnd_eq (t := whiteEnd t/2) ⟨by linarith [this.1], by linarith [this.2]⟩]
      ring
    have e2 : R (fun t => w t + c*whiteEnd t) = fun t => R w t + (√2*c/2)*whiteEnd t := by
      funext t
      have := whiteEnd_mem t
      rw [R_eq, R_eq, wEh, whiteEnd_eq (t := 1/2+whiteEnd t/2)
        ⟨by linarith [this.1], by linarith [this.2]⟩]
      ring
    rw [cost_fork, cost_fork, e1, e2, ih (L_zero w), jh (R_zero w), exp_half, L_one, R_one, hw]
    have h1 : (√2*(w (1/2)-0)+√2*c/2)^2 = 2*(w (1/2)+c/2)^2 := by
      rw [show √2*(w (1/2)-0)+√2*c/2 = √2*(w (1/2)+c/2) by ring, mul_pow, s2]
    have h2 : (√2*(w 1-w (1/2))+√2*c/2)^2 = 2*(w 1-w (1/2)+c/2)^2 := by
      rw [show √2*(w 1-w (1/2))+√2*c/2 = √2*(w 1-w (1/2)+c/2) by ring, mul_pow, s2]
    rw [h1, h2, mul_pow, mul_pow, s2]
    ring

theorem best_line (hw : w 0 = 0) (c : ℝ) : field.best x (fun t => w t + c*whiteEnd t) =
    field.best x w + Real.exp (-x)*((w 1 + c)^2 - w 1^2) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun T => ?_
    have := field.best_le x (fun t => w t + c*whiteEnd t) T
    rw [cost_line T hw] at this
    linarith
  · refine le_ciInf fun T => ?_
    rw [cost_line T hw]
    linarith [field.best_le x w T]

/-- The gain depends on the bridge alone. -/
theorem gain_bridge (hw : w 0 = 0) : gain x (bridge w) = gain x w := by
  have e : bridge w = fun t => w t + (-w 1)*whiteEnd t := by funext t; rw [bridge]; ring
  have h1 : bridge w 1 = 0 := by rw [bridge, wE1]; ring
  rw [gain, gain, h1, e, best_line hw]
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(w 1 + -w 1)^2 + w 1^2)*this

theorem gain_nonneg (x : ℝ) (w : ℝ → ℝ) : 0 ≤ gain x w := by
  have h := field.best_le x w .leaf
  rw [cost_leaf] at h
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp x * Real.exp (2*x) = Real.exp (3*x) := by rw [← Real.exp_add]; ring_nf
  have : Real.exp x * (Real.exp (2*x)/12 + Real.exp (-x)*w 1^2) = Real.exp (3*x)/12 + w 1^2 := by
    linear_combination e2/12 + w 1^2*e1
  rw [gain]; linarith

theorem gain_le (x : ℝ) (hw : w 0 = 0) : gain x w ≤ Real.exp (3*x)/12 := by
  have h : Real.exp (-x) * w 1^2 ≤ field.best x w := le_ciInf fun T => cost_ge T hw
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_assoc, e1, one_mul] at h1
  rw [gain]; linarith

theorem gain_meas (x : ℝ) : Measurable (gain x) :=
  (((measurable_pi_apply (1:ℝ)).pow_const 2).const_add _).sub ((field.best_meas x).const_mul _)

/-! ### One halving -/

/-- The value at t. -/
def ev (t : ℝ) (w : ℝ → ℝ) : ℝ := w t

theorem ev_clock : GaussianClock pathLaw ev whiteEnd := path_clock

/-- The noise that a cut in the middle adds. -/
def mid (w : ℝ → ℝ) : ℝ := (w (1/2) - w 0) - (w 1 - w (1/2))

theorem best_half (x : ℝ) (w : ℝ → ℝ) : field.best x w = min (field.cost x w .leaf)
    (1/2 * field.best (x-Real.log 2) (L w) + 1/2 * field.best (x-Real.log 2) (R w)) := by
  apply le_antisymm
  · refine le_min (field.best_le x w .leaf) (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨T, hT⟩ := exists_lt_of_ciInf_lt
      (show field.best (x-Real.log 2) (L w) < _ from lt_add_of_pos_right _ hε)
    obtain ⟨U, hU⟩ := exists_lt_of_ciInf_lt
      (show field.best (x-Real.log 2) (R w) < _ from lt_add_of_pos_right _ hε)
    refine (field.best_le x w (.fork ⟨1/2, Finset.mem_singleton_self _⟩ T U)).trans_lt ?_
    rw [cost_fork]; linarith
  · refine le_ciInf fun T => ?_
    cases T with
    | leaf => exact min_le_left _ _
    | fork p T U =>
      refine (min_le_right _ _).trans ?_
      rw [cost_fork]
      linarith [field.best_le (x-Real.log 2) (L w) T, field.best_le (x-Real.log 2) (R w) U]

theorem gain_rec (hw : w 0 = 0) : gain x w = max 0 (Real.exp (3*x)/16 - mid w^2 +
    gain (x-Real.log 2) (L w) + gain (x-Real.log 2) (R w)) := by
  have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp x * Real.exp (2*x) = Real.exp (3*x) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (x-Real.log 2) = Real.exp x/2 := by rw [Real.exp_sub, Real.exp_log two_pos]
  have e4 : Real.exp (3*(x-Real.log 2)) = Real.exp (3*x)/8 := by
    rw [show 3*(x-Real.log 2) = (x-Real.log 2)+(x-Real.log 2)+(x-Real.log 2) by ring,
      Real.exp_add, Real.exp_add, e3, show 3*x = x+x+x by ring, Real.exp_add, Real.exp_add]
    ring
  have h1 : Real.exp x * (Real.exp (2*x)/12 + Real.exp (-x)*w 1^2) = Real.exp (3*x)/12 + w 1^2 := by
    linear_combination e2/12 + w 1^2*e1
  simp only [gain, best_half x w, cost_leaf, e3, e4, L_one, R_one, mul_pow, s2, mid, hw]
  rw [mul_min_of_nonneg _ _ (Real.exp_pos x).le, h1]
  rcases le_total (Real.exp (3*x)/12 + w 1^2) (Real.exp x * (1/2 * field.best (x-Real.log 2) (L w) +
    1/2 * field.best (x-Real.log 2) (R w))) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith)]; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith)]; ring

/-! ### Independence -/

theorem path_zero : ∀ᵐ w ∂pathLaw, w 0 = 0 := by
  have m := (path_clock.gaussian.hasGaussianLaw_eval 0).memLp_two
  have h1 : Var[fun w : ℝ → ℝ => w 0; pathLaw] = 0 := by
    rw [← covariance_self (measurable_pi_apply _).aemeasurable]
    exact (path_clock.cov 0 0).trans (by rw [min_self, wE0])
  filter_upwards [ae_eq_integral_of_variance_eq_zero m h1] with w h
  rw [h]; exact path_clock.centered 0

def pair (w : ℝ → ℝ) : ℝ ⊕ ℝ → ℝ := Sum.elim (bridge (L w)) (bridge (R w))

theorem mem2 (t : ℝ) : MemLp (ev t) 2 pathLaw :=
  (path_clock.gaussian.hasGaussianLaw_eval t).memLp_two

theorem mid_gauss : pathLaw.map mid = gaussianReal 0 1 := by
  have hg : IsGaussianProcess (fun (_ : Unit) w => mid w) pathLaw := by
    apply path_clock.gaussian.of_isGaussianProcess
    intro _
    refine ⟨{0, 1/2, 1},
      { toFun u := (u ⟨1/2, by simp⟩ - u ⟨0, by simp⟩) - (u ⟨1, by simp⟩ - u ⟨1/2, by simp⟩)
        map_add' u v := by simp only [Pi.add_apply]; ring
        map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      fun w => rfl⟩
  have h := hg.hasGaussianLaw_eval ()
  have hm : Measurable mid := by unfold mid; fun_prop
  have i (t : ℝ) := (mem2 t).integrable (by norm_num)
  have h0 : ∫ w, mid w ∂pathLaw = 0 := by
    have e : mid = fun w => (ev (1/2) - ev 0) w - (ev 1 - ev (1/2)) w := rfl
    rw [e]
    beta_reduce
    rw [integral_sub ((i _).sub (i _)) ((i _).sub (i _)), ev_clock.increment_mean,
      ev_clock.increment_mean, sub_zero]
  have hv : Var[mid; pathLaw] = 1 := by
    rw [← covariance_self hm.aemeasurable]
    have e : mid = (ev (1/2) - ev 0) - (ev 1 - ev (1/2)) := rfl
    rw [e, covariance_sub_sub ((mem2 _).sub (mem2 _)) ((mem2 _).sub (mem2 _))
      ((mem2 _).sub (mem2 _)) ((mem2 _).sub (mem2 _)), ev_clock.increment_cov,
      ev_clock.increment_cov, ev_clock.increment_cov, ev_clock.increment_cov]
    norm_num [wE0, wE1, wEh]
  have := h.map_eq_gaussianReal
  rw [show (∫ w, mid w ∂pathLaw) = 0 from h0, show Var[mid; pathLaw] = 1 from hv] at this
  simpa using this

theorem pair_form (t : ℝ ⊕ ℝ) : ∃ a b c e : ℝ, a = b + e*(c-b) ∧ 0 ≤ b ∧ e ∈ Icc (0:ℝ) 1 ∧
    c = b + 1/2 ∧ (b = 0 ∨ b = 1/2) ∧ ∀ w, pair w t = √2*((w a - w b) - e*(w c - w b)) := by
  cases t with
  | inl t =>
    refine ⟨whiteEnd t/2, 0, 1/2, whiteEnd t, by ring, le_rfl, whiteEnd_mem t, by norm_num,
      .inl rfl, fun w => ?_⟩
    rw [pair, Sum.elim_inl, bridge, L_one, L_eq]; ring
  | inr t =>
    refine ⟨1/2 + whiteEnd t/2, 1/2, 1, whiteEnd t, by ring, by norm_num, whiteEnd_mem t,
      by norm_num, .inr rfl, fun w => ?_⟩
    rw [pair, Sum.elim_inr, bridge, R_one, R_eq]; ring

theorem pair_meas : Measurable pair := by
  refine Measurable.of_eval fun t => ?_
  obtain ⟨a, b, c, e, -, -, -, -, -, h⟩ := pair_form t
  simp only [h]; fun_prop

theorem mid_meas : Measurable mid := by unfold mid; fun_prop

theorem pair_indep : IndepFun pair mid pathLaw := by
  have hj : IsGaussianProcess (Sum.elim (fun t w => pair w t) fun (_ : Unit) w => mid w) pathLaw := by
    apply path_clock.gaussian.of_isGaussianProcess
    intro i
    cases i with
    | inl t =>
      obtain ⟨a, b, c, e, -, -, -, -, -, h⟩ := pair_form t
      refine ⟨{a, b, c},
        { toFun u := √2*((u ⟨a, by simp⟩ - u ⟨b, by simp⟩) - e*(u ⟨c, by simp⟩ - u ⟨b, by simp⟩))
          map_add' u v := by simp only [Pi.add_apply]; ring
          map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun w => ?_⟩
      exact h w
    | inr _ =>
      exact ⟨{0, 1/2, 1},
        { toFun u := (u ⟨1/2, by simp⟩ - u ⟨0, by simp⟩) - (u ⟨1, by simp⟩ - u ⟨1/2, by simp⟩)
          map_add' u v := by simp only [Pi.add_apply]; ring
          map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        fun w => rfl⟩
  refine (hj.indepFun_of_covariance_eq_zero
    (fun t => ((measurable_pi_apply t).comp pair_meas).aemeasurable)
    (fun _ => mid_meas.aemeasurable) fun t _ => ?_).comp measurable_id (measurable_pi_apply ())
  obtain ⟨a, b, c, e, ha, hb, he, hc, hb', h⟩ := pair_form t
  have m (s t : ℝ) := (mem2 s).sub (mem2 t)
  have e1 : (fun w => pair w t) = fun w =>
      √2*((ev a - ev b) - fun w => e*(ev c - ev b) w) w := by funext w; exact h w
  have e2 : (fun w => mid w) = (ev (1/2) - ev 0) - (ev 1 - ev (1/2)) := rfl
  rw [e1, e2, covariance_const_mul_left, covariance_sub_sub (m _ _) ((m _ _).const_mul e) (m _ _) (m _ _),
    covariance_const_mul_left, covariance_const_mul_left]
  simp only [ev_clock.increment_cov]
  have hw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : whiteEnd t = t := whiteEnd_eq ⟨h0, h1⟩
  rcases hb' with rfl | rfl
  · have a1 : a = e/2 := by rw [ha, hc]; ring
    have := he.1; have := he.2
    rw [show c = 1/2 by rw [hc]; ring, a1, min_eq_left (by linarith : e/2 ≤ 1/2),
      min_eq_right (by linarith : 0 ≤ e/2), min_eq_left (by linarith : e/2 ≤ 1),
      hw (by linarith : 0 ≤ e/2) (by linarith)]
    norm_num [wE0, wE1, wEh]
    ring
  · have a1 : a = 1/2+e/2 := by rw [ha, hc]; ring
    have := he.1; have := he.2
    rw [show c = 1 by rw [hc]; ring, a1, min_eq_right (by linarith : (1:ℝ)/2 ≤ 1/2+e/2),
      min_eq_right (by linarith : 0 ≤ 1/2+e/2), min_eq_left (by linarith : 1/2+e/2 ≤ 1),
      hw (by linarith : 0 ≤ 1/2+e/2) (by linarith)]
    norm_num [wE0, wE1, wEh]
    ring

/-- The law of the gain. -/
def law (x : ℝ) : Measure ℝ := pathLaw.map (gain x)

instance (x : ℝ) : IsProbabilityMeasure (law x) :=
  (Measure.isProbabilityMeasure_map_iff (gain_meas x).aemeasurable).2 inferInstance

/-- **The recursion for the law of the gain.** -/
theorem gain_law (x : ℝ) : law x = (((law (x-Real.log 2)).prod (law (x-Real.log 2))).prod
    (gaussianReal 0 1)).map fun q => max 0 (Real.exp (3*x)/16 - q.2^2 + q.1.1 + q.1.2) := by
  set y := x-Real.log 2
  have hm := gain_meas y
  have mL : Measurable L := (path_zoom le_rfl (by norm_num) (by norm_num)).measurable
  have mR : Measurable R := (path_zoom (by norm_num) (by norm_num) le_rfl).measurable
  have hΦ : Measurable fun q : (ℝ × ℝ) × ℝ =>
      max 0 (Real.exp (3*x)/16 - q.2^2 + q.1.1 + q.1.2) := by fun_prop
  have i1 : IndepFun (fun w => gain y (L w)) (fun w => gain y (R w)) pathLaw :=
    (zoom_independent path_clock (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)).comp hm hm
  have i2 : IndepFun (fun w => (gain y (L w), gain y (R w))) mid pathLaw := by
    have hψ : Measurable fun u : ℝ ⊕ ℝ → ℝ =>
        (gain y (fun t => u (.inl t)), gain y (fun t => u (.inr t))) :=
      (hm.comp (Measurable.of_eval fun t => measurable_pi_apply _)).prodMk
        (hm.comp (Measurable.of_eval fun t => measurable_pi_apply _))
    have := pair_indep.comp hψ measurable_id
    refine this.congr (ae_of_all _ fun w => ?_) (ae_of_all _ fun w => rfl)
    change (gain y (bridge (L w)), gain y (bridge (R w))) = _
    rw [gain_bridge (L_zero w), gain_bridge (R_zero w)]
  have gL : pathLaw.map (gain y ∘ L) = law y := (Measure.map_map hm mL).symm.trans
    (congrArg (Measure.map (gain y)) (path_zoom le_rfl (by norm_num) (by norm_num)).map_eq)
  have gR : pathLaw.map (gain y ∘ R) = law y := (Measure.map_map hm mR).symm.trans
    (congrArg (Measure.map (gain y)) (path_zoom (by norm_num) (by norm_num) le_rfl).map_eq)
  have p1 := ((indepFun_iff_map_prod_eq_prod_map_map (hm.comp mL).aemeasurable
    (hm.comp mR).aemeasurable).1 i1).trans (congrArg₂ Measure.prod gL gR)
  have p2 := ((indepFun_iff_map_prod_eq_prod_map_map
    ((hm.comp mL).prodMk (hm.comp mR)).aemeasurable mid_meas.aemeasurable).1 i2).trans
      (congrArg₂ Measure.prod p1 mid_gauss)
  rw [← p2, Measure.map_map hΦ (((hm.comp mL).prodMk (hm.comp mR)).prodMk mid_meas), law]
  refine Measure.map_congr ?_
  filter_upwards [path_zero] with w hw
  exact gain_rec hw

theorem law_supp (x : ℝ) : ∀ᵐ g ∂law x, 0 ≤ g ∧ g ≤ Real.exp (3*x)/12 := by
  rw [law, ae_map_iff (gain_meas x).aemeasurable measurableSet_Icc]
  filter_upwards [path_zero] with w hw
  exact ⟨gain_nonneg x w, gain_le x hw⟩

/-- The risk is the cost without cuts less the mean gain. -/
theorem risk_gain (x : ℝ) :
    Real.exp x * field.risk x = Real.exp (3*x)/12 + 1 - ∫ g, g ∂law x := by
  have h1 : ∫ w : ℝ → ℝ, w 1^2 ∂pathLaw = 1 := by
    have h := path_clock.second (zero_le_one)
    rw [wE0, wE1, sub_zero] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [path_zero] with w hw
    simp [hw]
  have i1 : Integrable (fun w : ℝ → ℝ => w 1^2) pathLaw := field.square
  rw [law, integral_map (f := fun g : ℝ => g) (gain_meas x).aemeasurable aestronglyMeasurable_id]
  have i2 : Integrable (fun w : ℝ → ℝ => Real.exp (3*x)/12 + w 1^2) pathLaw :=
    (integrable_const _).add i1
  simp only [gain]
  rw [integral_sub i2 ((field.best_int x).const_mul _),
    integral_add (integrable_const _) i1, h1, integral_const_mul]
  simp [SplitField.risk]

end OracleCount.Halving
