module

public import SharpRisk.Weak
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Estimates for the normal limit of a sum of independent pairs

Bounds for one factor of a characteristic function: `char_normal` compares it with a normal law,
`char_modulus` bounds its modulus. `tail_weight` turns the product of the second bounds into an
integrable function. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### Elementary bounds -/

theorem exp_I_third (y : ℝ) :
    ‖Complex.exp (Complex.I * y) - 1 - Complex.I * y + (y:ℂ)^2/2‖ ≤ 4 * |y|^3 := by
  rcases le_or_gt |y| 1 with h | h
  · refine (SharpRisk.exp_I_expand h).trans ?_
    have : 0 ≤ |y|^3 := by positivity
    linarith
  · have h1 : ‖Complex.exp (Complex.I * y)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.I * (y:ℂ)‖ = |y| := by simp
    have h3 : ‖(y:ℂ)^2/2‖ = |y|^2/2 := by simp
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [h1, h2, h3, norm_one]
    have a1 : |y| ≤ |y|^2 := le_self_pow₀ h.le two_ne_zero
    have a2 : |y|^2 ≤ |y|^3 := pow_le_pow_right₀ h.le (by norm_num)
    linarith

theorem exp_I_second (y : ℝ) : ‖Complex.exp (Complex.I * y) - 1 - Complex.I * y‖ ≤ 3 * y^2 := by
  have h2 : ‖Complex.I * (y:ℂ)‖ = |y| := by simp
  rw [← sq_abs]
  rcases le_or_gt |y| 1 with h | h
  · refine (Complex.norm_exp_sub_one_sub_id_le (h2.trans_le h)).trans ?_
    rw [h2]
    have : 0 ≤ |y|^2 := by positivity
    linarith
  · have h1 : ‖Complex.exp (Complex.I * y)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    rw [h1, h2, norm_one]
    have a1 : |y| ≤ |y|^2 := le_self_pow₀ h.le two_ne_zero
    linarith

theorem exp_neg_bounds {x : ℝ} (h : 0 ≤ x) :
    |Real.exp (-x) - 1 + x| ≤ x^2 ∧ (x ≤ 1 → Real.exp (-x) ≤ 1 - x/2) := by
  have h1 : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  constructor
  · rw [abs_le]
    refine ⟨by nlinarith [Real.add_one_le_exp (-x)], ?_⟩
    have : 1/(1+x) ≤ 1 - x + x^2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg h 3]
    linarith
  · intro h2
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Products of numbers in the unit disc. -/
theorem prod_sub_le {ι : Type*} (s : Finset ι) {a b : ι → ℂ} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb i (Finset.mem_insert_self _ _))).trans ih

/-! ### One factor -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem int_phase {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) :
    Integrable (fun w => Complex.exp (Complex.I * Z w)) P := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun w => ?_)
  · have := hZ.aemeasurable
    exact AEMeasurable.aestronglyMeasurable (by fun_prop)
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem norm_phase {Z : Ω → ℝ} : ‖∫ w, Complex.exp (Complex.I * Z w) ∂P‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun w => ?_)).trans (by simp)
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Moments of lower order, from the fourth moment. -/
theorem low_moments {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P)
    (h4 : Integrable (fun w => Z w ^ 4) P) {ε B : ℝ} (hε : 0 < ε)
    (hB : ∫ w, Z w ^ 4 ∂P ≤ ε^4*B) :
    Integrable Z P ∧ Integrable (fun w => Z w ^ 2) P ∧ Integrable (fun w => |Z w| ^ 3) P ∧
    ∫ w, |Z w| ∂P ≤ ε*(1+B) ∧ ∫ w, Z w ^ 2 ∂P ≤ ε^2*(1+B) ∧ ∫ w, |Z w| ^ 3 ∂P ≤ ε^3*(1+B) := by
  have key (k : ℕ) (hk : k ≤ 4) (z : ℝ) : |z|^k ≤ ε^k*(1 + z^4/ε^4) := by
    have h1 : (|z|/ε)^k ≤ 1 + (|z|/ε)^4 := by
      have h0 : 0 ≤ |z|/ε := by positivity
      rcases le_total (|z|/ε) 1 with h | h
      · linarith [pow_le_one₀ h0 h (n := k), pow_nonneg h0 4]
      · linarith [pow_le_pow_right₀ h hk]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε^k by positivity)
    rw [div_pow, mul_div_cancel₀ _ (by positivity), div_pow,
      Even.pow_abs (by decide : Even 4)] at h2
    exact h2
  have hi : Integrable (fun w => 1 + Z w ^ 4/ε^4) P := (integrable_const _).add (h4.div_const _)
  have hI : ∫ w, (1 + Z w ^ 4/ε^4) ∂P ≤ 1+B := by
    rw [integral_add (integrable_const _) (h4.div_const _), integral_div]
    have : (∫ w, Z w ^ 4 ∂P)/ε^4 ≤ B := by rw [div_le_iff₀ (by positivity)]; linarith
    simpa using this
  have hk (k : ℕ) (hk4 : k ≤ 4) : Integrable (fun w => |Z w| ^ k) P ∧
      ∫ w, |Z w| ^ k ∂P ≤ ε^k*(1+B) := by
    have h1 : Integrable (fun w => |Z w| ^ k) P := by
      refine (hi.const_mul (ε^k)).mono' (hZ.norm.pow k) (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (by positivity)]; exact key k hk4 _
    refine ⟨h1, (integral_mono h1 (hi.const_mul _) fun w => key k hk4 _).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI (by positivity)
  have h1 := hk 1 (by norm_num)
  have h2 := hk 2 (by norm_num)
  simp only [pow_one] at h1
  simp only [sq_abs] at h2
  exact ⟨(integrable_norm_iff hZ).mp h1.1, h2.1, (hk 3 (by norm_num)).1, h1.2, h2.2,
    (hk 3 (by norm_num)).2⟩

/-- **A small centred variable is almost normal.** -/
theorem char_normal {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P)
    (h4 : Integrable (fun w => Z w ^ 4) P) (h0 : ∫ w, Z w ∂P = 0) {ε B : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hB0 : 0 ≤ B) (hB : ∫ w, Z w ^ 4 ∂P ≤ ε^4*B) :
    ‖(∫ w, Complex.exp (Complex.I * Z w) ∂P) - Complex.exp (-(∫ w, Z w ^ 2 ∂P)/2 : ℝ)‖ ≤
      5*ε^3*(1+B)^2 := by
  obtain ⟨i1, i2, i3, -, m2, m3⟩ := low_moments hZ h4 hε hB
  set v := ∫ w, Z w ^ 2 ∂P
  have hv0 : 0 ≤ v := integral_nonneg fun w => sq_nonneg _
  have j1 : Integrable (fun w => Complex.I * (Z w : ℂ)) P := i1.ofReal.const_mul _
  have j2 : Integrable (fun w => (Z w : ℂ)^2/2) P := by
    have := i2.ofReal (𝕜 := ℂ)
    simp only [Complex.coe_algebraMap, Complex.ofReal_pow] at this
    exact this.div_const 2
  have j3 : Integrable (fun w => Complex.exp (Complex.I * Z w) - 1) P :=
    (int_phase hZ).sub (integrable_const _)
  have j4 : Integrable (fun w => Complex.exp (Complex.I * Z w) - 1 - Complex.I * Z w) P := j3.sub j1
  have e : (∫ w, Complex.exp (Complex.I * Z w) ∂P) - 1 + (v:ℂ)/2 =
      ∫ w, (Complex.exp (Complex.I * Z w) - 1 - Complex.I * Z w + (Z w : ℂ)^2/2) ∂P := by
    rw [integral_add j4 j2, integral_sub j3 j1, integral_sub (int_phase hZ)
      (integrable_const _), integral_const_mul, integral_complex_ofReal, h0, integral_div]
    have : ∫ w, (Z w : ℂ)^2 ∂P = (v : ℂ) := by
      rw [← integral_complex_ofReal]; simp
    rw [this]; simp
  have h1 : ‖(∫ w, Complex.exp (Complex.I * Z w) ∂P) - 1 + (v:ℂ)/2‖ ≤ 4*(ε^3*(1+B)) := by
    rw [e]
    refine (norm_integral_le_of_norm_le (i3.const_mul 4) (ae_of_all _ fun w =>
      exp_I_third (Z w))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left m3 (by norm_num)
  have h2 : ‖Complex.exp (-v/2 : ℝ) - 1 + (v:ℂ)/2‖ ≤ (v/2)^2 := by
    have := (exp_neg_bounds (show 0 ≤ v/2 by positivity)).1
    rw [← Real.norm_eq_abs, ← Complex.norm_real] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; push_cast; congr 3; ring
  have e2 : (∫ w, Complex.exp (Complex.I * Z w) ∂P) - Complex.exp (-v/2 : ℝ) =
      ((∫ w, Complex.exp (Complex.I * Z w) ∂P) - 1 + (v:ℂ)/2) -
        (Complex.exp (-v/2 : ℝ) - 1 + (v:ℂ)/2) := by ring
  rw [e2]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : v^2 ≤ (ε^2*(1+B))^2 := pow_le_pow_left₀ hv0 m2 2
  have h4' : ε^4 ≤ ε^3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have h5 : ε^4*(1+B)^2 ≤ ε^3*(1+B)^2 := mul_le_mul_of_nonneg_right h4' (sq_nonneg _)
  have h6 : ε^3*(1+B) ≤ ε^3*(1+B)^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h7 : 0 ≤ ε^3*(1+B)^2 := by positivity
  linarith

/-- **The modulus of one factor.** Only the variable U has a known characteristic function. The
covariance of the pair does not enter. -/
theorem char_modulus {Y U : Ω → ℝ} (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (iY : Integrable (fun w => Y w ^ 2) P) (iU : Integrable (fun w => U w ^ 2) P)
    (h0 : ∫ w, Y w ∂P = 0) {B κ ε t u : ℝ} (hY1 : ∫ w, |Y w| ∂P ≤ B)
    (hY2 : ∫ w, Y w ^ 2 ∂P ≤ B) (hU2 : ∫ w, U w ^ 2 ∂P ≤ B) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε : 0 < ε) (hc : ‖∫ w, Complex.exp (Complex.I * (u*ε*U w : ℝ)) ∂P‖ ≤
      Real.exp (-(κ*(|u| * ε)^2))) :
    ‖∫ w, Complex.exp (Complex.I * (t*ε*Y w + u*ε*U w : ℝ)) ∂P‖ ≤
      Real.exp (-(κ/4*(min 1 (|u| * ε))^2) + (4*B^2/κ + 3*B)*t^2*ε^2) := by
  have hY' : MemLp Y 2 P := (memLp_two_iff_integrable_sq hY).mpr iY
  have hU' : MemLp U 2 P := (memLp_two_iff_integrable_sq hU).mpr iU
  have i1 : Integrable Y P := hY'.integrable one_le_two
  have i1c : Integrable (fun w => (Y w : ℂ)) P := i1.ofReal
  have hB0 : 0 ≤ B := (integral_nonneg fun w => abs_nonneg _).trans hY1
  let E (w : Ω) : ℂ := Complex.exp (Complex.I * (u*ε*U w : ℝ))
  have hEn (w) : ‖E w‖ = 1 := by simp only [E]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hEi : Integrable E P := int_phase (Z := fun w => u*ε*U w) (hU.const_mul (u*ε))
  set m := min 1 (|u| * ε) with hm
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have iYE : Integrable (fun w => (Y w : ℂ) * E w) P := by
    refine i1.ofReal.mul_bdd (c := 1) hEi.aestronglyMeasurable (ae_of_all _ fun w => (hEn w).le)
  have iYE' : Integrable (fun w => (Y w : ℂ) * (E w - 1)) P := by
    have := iYE.sub i1.ofReal
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [Pi.sub_apply, Complex.coe_algebraMap]; ring
  -- the mixed term
  have h1 : ‖∫ w, (Y w : ℂ) * E w ∂P‖ ≤ 2*B*m := by
    have e : ∫ w, (Y w : ℂ) * E w ∂P = ∫ w, (Y w : ℂ) * (E w - 1) ∂P := by
      have e1 : (fun w => (Y w : ℂ) * (E w - 1)) = fun w => (Y w : ℂ) * E w - (Y w : ℂ) := by
        ext w; ring
      rw [e1, integral_sub iYE i1c, integral_complex_ofReal, h0]; simp
    rw [e, hm, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*B)]
    refine le_min ?_ ?_
    · refine (norm_integral_le_of_norm_le (i1.abs.const_mul 2) (ae_of_all _ fun w => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
        rw [hEn, norm_one]; norm_num
      · rw [integral_const_mul]; linarith
    · have hi : Integrable (fun w => (|u| * ε)*(Y w ^ 2/2 + U w ^ 2/2)) P :=
        ((iY.div_const 2).add (iU.div_const 2)).const_mul _
      refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have a1 : ‖E w - 1‖ ≤ |u| * ε*|U w| := by
          refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hε]
        refine (mul_le_mul_of_nonneg_left a1 (abs_nonneg _)).trans ?_
        have a2 : |Y w| * |U w| ≤ Y w ^ 2/2 + U w ^ 2/2 := by
          rw [← sq_abs (Y w), ← sq_abs (U w)]; nlinarith [sq_nonneg (|Y w| - |U w|)]
        have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ |u| * ε by positivity)
        linarith
      · rw [integral_const_mul, integral_add (iY.div_const 2) (iU.div_const 2), integral_div,
          integral_div]
        have a1 : (∫ w, Y w ^ 2 ∂P)/2 + (∫ w, U w ^ 2 ∂P)/2 ≤ B := by linarith
        have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ |u| * ε by positivity)
        have : 0 ≤ B*(|u| * ε) := by positivity
        linarith
  -- the rest
  let R (w : Ω) : ℂ := E w * (Complex.exp (Complex.I * (t*ε*Y w : ℝ)) - 1 -
    Complex.I * (t*ε*Y w : ℝ))
  have iq : Integrable (fun w => 3*(t^2*ε^2*Y w ^ 2)) P := (iY.const_mul _).const_mul _
  have hRb (w) : ‖R w‖ ≤ 3*(t^2*ε^2*Y w ^ 2) := by
    simp only [R]
    rw [norm_mul, hEn, one_mul]
    refine (exp_I_second _).trans_eq ?_
    ring
  have hRi : Integrable R P := by
    refine iq.mono' ?_ (ae_of_all _ hRb)
    have h2 : Integrable (fun w => Complex.exp (Complex.I * (t*ε*Y w : ℝ))) P :=
      int_phase (Z := fun w => t*ε*Y w) (hY.const_mul (t*ε))
    refine hEi.aestronglyMeasurable.mul ((h2.aestronglyMeasurable.sub
      aestronglyMeasurable_const).sub ?_)
    exact ((i1.const_mul (t*ε)).ofReal (𝕜 := ℂ)).aestronglyMeasurable.const_mul _
  have h2 : ‖∫ w, R w ∂P‖ ≤ 3*B*t^2*ε^2 := by
    refine (norm_integral_le_of_norm_le iq (ae_of_all _ hRb)).trans ?_
    rw [integral_const_mul, integral_const_mul]
    have := mul_le_mul_of_nonneg_left hY2 (show 0 ≤ t^2*ε^2 by positivity)
    linarith
  have e : ∫ w, Complex.exp (Complex.I * (t*ε*Y w + u*ε*U w : ℝ)) ∂P =
      (∫ w, E w ∂P) + Complex.I*(t*ε : ℝ) * (∫ w, (Y w : ℂ) * E w ∂P) + ∫ w, R w ∂P := by
    have i2 : Integrable (fun w => Complex.I*((t*ε : ℝ):ℂ) * ((Y w : ℂ) * E w)) P :=
      iYE.const_mul _
    have i3 : Integrable (fun w => E w + Complex.I*((t*ε : ℝ):ℂ) * ((Y w : ℂ) * E w)) P :=
      hEi.add i2
    rw [← integral_const_mul, ← integral_add hEi i2, ← integral_add i3 hRi]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have : Complex.exp (Complex.I * (t*ε*Y w + u*ε*U w : ℝ)) =
        Complex.exp (Complex.I * (t*ε*Y w : ℝ)) * E w := by
      simp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [this, R]
    push_cast; ring
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have h3 : ‖Complex.I*((t*ε : ℝ):ℂ) * (∫ w, (Y w : ℂ) * E w ∂P)‖ ≤ |t| * ε*(2*B*m) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : ‖∫ w, E w ∂P‖ ≤ 1 - κ*m^2/2 := by
    refine hc.trans ?_
    have a1 : m^2 ≤ (|u| * ε)^2 := pow_le_pow_left₀ hm0 (min_le_right _ _) 2
    have a2 : κ*m^2 ≤ 1 := (mul_le_mul hκ1 (pow_le_one₀ hm0 hm1) (sq_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
    refine le_trans ?_ ((exp_neg_bounds (show 0 ≤ κ*m^2 by positivity)).2 a2)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left a1 hκ.le))
  have h5 : |t| * ε*(2*B*m) ≤ κ/4*m^2 + 4*B^2/κ*t^2*ε^2 := by
    have a1 : 0 ≤ (κ*m - 4*B*(|t| * ε))^2/(4*κ) := by positivity
    have a2 : (κ*m - 4*B*(|t| * ε))^2/(4*κ) =
        κ/4*m^2 + 4*B^2/κ*|t|^2*ε^2 - |t| * ε*(2*B*m) := by field_simp; ring
    rw [a2, sq_abs] at a1
    linarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith

/-- The product of the moduli is integrable, uniformly in the scale. -/
theorem tail_weight {δ : ℝ} (hδ : 0 < δ) {ε u : ℝ} (hε : 0 < ε) (hu : |u| * ε^3 ≤ Real.pi) :
    Real.exp (-(δ*(min 1 (|u| * ε))^2/ε^2)) ≤ 10*(1+6/δ^3)*(1+u^2)⁻¹ := by
  set z := (min 1 (|u| * ε))^2/ε^2 with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 : 1 + u^2 ≤ 10*(1+z^3) := by
    rcases le_total 1 (|u| * ε) with h | h
    · have e : z = 1/ε^2 := by rw [hz, min_eq_left h, one_pow]
      have h2 : u^2 ≤ 10*z^3 := by
        have a1 : (|u| * ε^3)^2 ≤ 10 := by
          have := pow_le_pow_left₀ (by positivity) hu 2
          nlinarith [Real.pi_lt_d2, Real.pi_pos]
        rw [mul_pow, sq_abs] at a1
        rw [e, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
    · have e : z = u^2 := by rw [hz, min_eq_right h, mul_pow, sq_abs]; field_simp
      rw [← e]
      have : z ≤ 1 + z^3 := by nlinarith [sq_nonneg (z-1), pow_nonneg hz0 3, sq_nonneg z]
      linarith [pow_nonneg hz0 3]
  have h2 : 1 + z^3 ≤ (1+6/δ^3)*Real.exp (δ*z) := by
    have a1 := Real.pow_div_factorial_le_exp (δ*z) (by positivity) 3
    have a2 : 1 ≤ Real.exp (δ*z) := Real.one_le_exp (by positivity)
    have a3 : z^3 ≤ 6/δ^3*Real.exp (δ*z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      norm_num [Nat.factorial] at a1
      rw [mul_pow] at a1; linarith
    linarith
  rw [mul_div_assoc, ← hz, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

end OracleCount.CLT
