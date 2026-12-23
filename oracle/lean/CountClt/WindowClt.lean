module

public import CountClt.WindowChar
import Mathlib.Tactic

/-! # The normal limit of a sum over windows, for a fixed sample size

The line is cut into about n^{1/3} regions of comparable probability. Y_a is a centred statistic of
the data in region a, with fourth moment of order n^{4/3} in the Poisson model. Then the sum of the
Y_a for n independent observations is close to a normal law. Its variance is the Poisson variance
minus the part that is explained by the sample size. The proof is that of Lemma 14 in
`oracle/notes/clt-lean.md`. `Windows.clt` needs the hypotheses for large n only. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### The normal integral -/

theorem quad_eq (V q t u : ℝ) : t^2*V + 2*t*u*q + u^2 = (u+t*q)^2 + t^2*(V-q^2) := by ring

/-- The normal density in two variables, integrated over one of them. -/
theorem normal_slice (V q t : ℝ) :
    ∫ u : ℝ, Complex.exp (-(t^2*V + 2*t*u*q + u^2)/2 : ℝ) =
      (√(2*Real.pi) : ℝ) * Complex.exp (-((V-q^2)*t^2/2) : ℝ) := by
  have e (u : ℝ) : Complex.exp (-(t^2*V + 2*t*u*q + u^2)/2 : ℝ) =
      ((Real.exp (-(1/2)*(u+t*q)^2) * Real.exp (-((V-q^2)*t^2/2)) : ℝ) : ℂ) := by
    rw [← Real.exp_add, Complex.ofReal_exp]; congr 2; ring
  simp only [e]
  rw [integral_complex_ofReal, integral_mul_const,
    integral_add_right_eq_self (fun u : ℝ => Real.exp (-(1/2)*u^2)), integral_gaussian,
    Complex.ofReal_mul, Complex.ofReal_exp]
  congr 3; ring_nf

theorem normal_domination {V q t D u : ℝ} (hq : q^2 ≤ V) (hV : V ≤ D) :
    ‖Complex.exp (-(t^2*V + 2*t*u*q + u^2)/2 : ℝ)‖ ≤ 4*Real.exp (t^2*D/2) * (1+u^2)⁻¹ := by
  rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : -(t^2*V + 2*t*u*q + u^2)/2 ≤ t^2*D/2 + -(u^2/4) := by
    have a1 : 0 ≤ (u + 2*(t*q))^2 := sq_nonneg _
    have a2 : t^2*(V-q^2) ≥ 0 := mul_nonneg (sq_nonneg _) (by linarith)
    have a3 : t^2*q^2 ≤ t^2*D := mul_le_mul_of_nonneg_left (hq.trans hV) (sq_nonneg _)
    nlinarith
  refine (Real.exp_le_exp.mpr h1).trans ?_
  rw [Real.exp_add, mul_comm 4, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (u^2/4)]

/-! ### Moments from characteristic functions -/

/-- The second order expansion of a characteristic function, with the fourth moment. -/
theorem char_expand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) (h4 : Integrable (fun w => Z w ^ 4) P) {B : ℝ}
    (hB : ∫ w, Z w ^ 4 ∂P ≤ B) (t : ℝ) :
    ‖(∫ w, Complex.exp (Complex.I * (t * Z w : ℝ)) ∂P) - 1 - Complex.I*(t*∫ w, Z w ∂P : ℝ) +
      (t^2*(∫ w, Z w ^ 2 ∂P)/2 : ℝ)‖ ≤ 4*(1+B)*|t|^3 := by
  obtain ⟨i1, i2, i3, -, -, m3⟩ := low_moments hZ h4 one_pos (B := B) (by simpa using hB)
  have j0 : Integrable (fun w => Complex.exp (Complex.I * (t * Z w : ℝ))) P :=
    int_phase (Z := fun w => t*Z w) (hZ.const_mul t)
  have j1 : Integrable (fun w => Complex.I * ((t*Z w : ℝ) : ℂ)) P :=
    ((i1.const_mul t).ofReal (𝕜 := ℂ)).const_mul _
  have j2 : Integrable (fun w => ((t^2*Z w ^ 2/2 : ℝ) : ℂ)) P :=
    ((i2.const_mul (t^2)).div_const 2).ofReal (𝕜 := ℂ)
  have j3 : Integrable (fun w => Complex.exp (Complex.I * (t * Z w : ℝ)) - 1) P :=
    j0.sub (integrable_const _)
  have j4 : Integrable (fun w => Complex.exp (Complex.I * (t * Z w : ℝ)) - 1 -
      Complex.I * ((t*Z w : ℝ) : ℂ)) P := j3.sub j1
  have e : (∫ w, Complex.exp (Complex.I * (t * Z w : ℝ)) ∂P) - 1 -
      Complex.I*(t*∫ w, Z w ∂P : ℝ) + (t^2*(∫ w, Z w ^ 2 ∂P)/2 : ℝ) =
      ∫ w, (Complex.exp (Complex.I * (t * Z w : ℝ)) - 1 - Complex.I * ((t*Z w : ℝ) : ℂ) +
        ((t^2*Z w ^ 2/2 : ℝ) : ℂ)) ∂P := by
    rw [integral_add j4 j2, integral_sub j3 j1, integral_sub j0 (integrable_const _),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, integral_div,
      integral_const_mul, integral_const_mul]
    simp
  rw [e]
  refine (norm_integral_le_of_norm_le (i3.const_mul (4*|t|^3)) (ae_of_all _ fun w => ?_)).trans ?_
  · have h := exp_I_third (t*Z w)
    rw [abs_mul, mul_pow] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
    congr 2; push_cast; ring
  · rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left m3 (show 0 ≤ 4*|t|^3 by positivity)
    rw [one_pow, one_mul] at this
    linarith

/-- If a characteristic function with a second order expansion is close to that of a centred normal
law, then the first two moments are close to those of this law. -/
theorem moments_of_char {ψ : ℕ → ℝ → ℂ} {m₁ m₂ s : ℕ → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n ∧ s n ≤ D)
    (h1 : ∀ᶠ n in atTop, ∀ t : ℝ,
      ‖ψ n t - 1 - Complex.I*(t*m₁ n : ℝ) + (t^2*m₂ n/2 : ℝ)‖ ≤ C*|t|^3)
    (h2 : ∀ t : ℝ, Tendsto (fun n => ψ n t - Complex.exp (-(s n*t^2/2) : ℝ)) atTop (𝓝 0)) :
    Tendsto m₁ atTop (𝓝 0) ∧ Tendsto (fun n => m₂ n - s n) atTop (𝓝 0) := by
  have key (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : ∀ᶠ n in atTop,
      |m₁ n| ≤ (1+C+D^2)*t ∧ |m₂ n - s n| ≤ 2*(1+C+D^2)*t := by
    have h3 := (tendsto_zero_iff_norm_tendsto_zero.mp (h2 t)).eventually
      (gt_mem_nhds (show 0 < t^3 by positivity))
    filter_upwards [hs, h1, h3] with n ⟨a0, a1⟩ b1 b2
    have b3 : ‖Complex.exp (-(s n*t^2/2) : ℝ) - 1 + (s n*t^2/2 : ℝ)‖ ≤ D^2*t^3 := by
      have hx : 0 ≤ s n*t^2/2 := by positivity
      have := (exp_neg_bounds hx).1
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at this
      have e : ((Real.exp (-(s n*t^2/2)) - 1 + s n*t^2/2 : ℝ) : ℂ) =
        Complex.exp (-(s n*t^2/2) : ℝ) - 1 + (s n*t^2/2 : ℝ) := by push_cast; ring
      rw [e] at this
      refine this.trans ?_
      have c1 : (s n)^2 ≤ D^2 := pow_le_pow_left₀ a0 a1 2
      have c2 : t^4 ≤ t^3 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
      have c3 : (s n)^2*t^4 ≤ D^2*t^3 := mul_le_mul c1 c2 (by positivity) (sq_nonneg _)
      have c4 : 0 ≤ (s n)^2*t^4 := by positivity
      nlinarith
    have b1 := b1 t
    rw [abs_of_pos ht] at b1
    have h4 : ‖(((t^2*(m₂ n - s n)/2 : ℝ) : ℂ) - Complex.I*(t*m₁ n : ℝ))‖ ≤ (1+C+D^2)*t^3 := by
      have e : ((t^2*(m₂ n - s n)/2 : ℝ) : ℂ) - Complex.I*(t*m₁ n : ℝ) =
          (ψ n t - 1 - Complex.I*(t*m₁ n : ℝ) + (t^2*m₂ n/2 : ℝ)) -
          (ψ n t - Complex.exp (-(s n*t^2/2) : ℝ)) -
          (Complex.exp (-(s n*t^2/2) : ℝ) - 1 + (s n*t^2/2 : ℝ)) := by push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
        (add_le_add b1 b2.le)) b3).trans (le_of_eq ?_))
      ring
    have h5 := (Complex.abs_re_le_norm _).trans h4
    have h6 := (Complex.abs_im_le_norm _).trans h4
    have e5 : (((t^2*(m₂ n - s n)/2 : ℝ) : ℂ) - Complex.I*(t*m₁ n : ℝ)).re =
        t^2/2*(m₂ n - s n) := by
      rw [Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal]; simp; ring
    have e6 : (((t^2*(m₂ n - s n)/2 : ℝ) : ℂ) - Complex.I*(t*m₁ n : ℝ)).im = -(t*m₁ n) := by
      rw [Complex.sub_im, Complex.ofReal_im, Complex.im_mul_ofReal]; simp
    rw [e5, abs_mul, abs_of_pos (by positivity)] at h5
    rw [e6, abs_neg, abs_mul, abs_of_pos ht] at h6
    have hE : 0 ≤ 1+C+D^2 := by positivity
    constructor
    · have : t*|m₁ n| ≤ t*((1+C+D^2)*t) := by
        refine h6.trans ?_
        have : t^3 ≤ t^2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
        nlinarith
      exact le_of_mul_le_mul_left this ht
    · have : t^2/2*|m₂ n - s n| ≤ t^2/2*(2*(1+C+D^2)*t) := h5.trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left this (by positivity)
  have hE : 0 < 1+C+D^2 := by positivity
  have small (η : ℝ) (hη : 0 < η) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 2*(1+C+D^2)*t < η := by
    refine ⟨min 1 (η/(4*(1+C+D^2))), by positivity, min_le_left _ _, ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (η/(4*(1+C+D^2))))
      (show 0 ≤ 2*(1+C+D^2) by positivity)
    have e : 2*(1+C+D^2)*(η/(4*(1+C+D^2))) = η/2 := by field_simp; norm_num
    linarith
  constructor <;> refine Metric.tendsto_nhds.mpr fun η hη => ?_ <;>
    obtain ⟨t, ht, ht1, htη⟩ := small η hη <;> filter_upwards [key t ht ht1] with n h <;>
    rw [Real.dist_eq, sub_zero]
  · have : 0 ≤ (1+C+D^2)*t := by positivity
    linarith [h.1]
  · linarith [h.2]

/-! ### The fourth moment for a fixed sample size -/

section one
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M c : ℝ} {n K : ℕ} {A : Fin K → Set ℝ}
  {Y : Fin K → Batch → ℝ}

theorem Windows.iid_four (h : Windows μ M c n A Y) (hc : 0 < c) (hn : 4 ≤ n)
    (hp : ∀ a, μ.real (A a) ≤ 1/2) :
    Integrable (fun x => (total Y (draw n x)/√n)^4) (iidLaw μ n) ∧
      ∫ x, (total Y (draw n x)/√n)^4 ∂iidLaw μ n ≤ 729*M/c^2 := by
  classical
  have hn0 : 0 < n := by omega
  obtain ⟨hT, h3, h4, hsn, hs, hs1⟩ := units hn0
  have hK1 : c*(n:ℝ)^(1/3:ℝ) ≤ K := h.low
  have hK2 : (K:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c := h.high
  have hfour := h.four
  rw [h4] at hfour
  have hMa (a) := (h.four_unit hc hn0 a).1
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by linarith
  have hKp : 0 < K := by
    have : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hK1
    exact_mod_cast this
  have hM : 0 ≤ M := hMa ⟨0, hKp⟩
  have hm2 : (√M*T^2)^2 = M*T^4 := by rw [mul_pow, Real.sq_sqrt hM]; ring
  obtain ⟨s, hs1, hs2⟩ := three_parts h.sum_mass hp
  let Z (k : Fin 3) (w : Batch) : ℝ := ∑ a ∈ s k, Y a w
  have hZ (k) : Integrable (fun w => Z k w ^ 4) (poissonSample μ n) ∧
      ∫ w, Z k w ^ 4 ∂poissonSample μ n ≤ 3*(M/c^2*n^2) := by
    obtain ⟨a1, -, -, a4⟩ := sum_four (h.indep_of h.own) h.Y_meas h.mean
      (show 0 ≤ √M*T^2 by positivity) (fun a => by rw [hm2]; exact hfour a) (s k)
    refine ⟨a1, a4.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
    have b1 : ((s k).card:ℝ) ≤ T/c := by
      refine le_trans ?_ hK2
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right b1 (by positivity)) 2).trans (le_of_eq ?_)
    rw [mul_pow, hm2, h3]; field_simp
  have hZf (k) : Measurable[countField (⋃ a ∈ s k, A a)] fun w => Z k w ^ 4 := by
    have b1 (a) (ha : a ∈ s k) : Measurable[countField (⋃ a ∈ s k, A a)] (Y a) :=
      (h.own a).mono (countField_mono (subset_biUnion_of_mem (u := A) ha)) le_rfl
    let _ : MeasurableSpace Batch := countField (⋃ a ∈ s k, A a)
    exact (Finset.measurable_sum _ b1).pow_const 4
  have hZn (k) : ∫ x, Z k (draw n x) ^ 4 ∂iidLaw μ n ≤ 9*(M/c^2*n^2) := by
    have hS : MeasurableSet (⋃ a ∈ s k, A a) := (s k).measurableSet_biUnion fun a _ => h.meas a
    have b1 : μ.real (⋃ a ∈ s k, A a) ≤ 1/2 := by
      rw [measureReal_biUnion_finset (fun a _ b _ hab => h.disj hab) fun a _ => h.meas a]
      exact hs1 k
    have := local_transfer hS b1 hn (hZf k) (fun w => by positivity) (hZ k).1
    linarith [(hZ k).2]
  have key (w : Batch) : (total Y w)^4 ≤ 27*∑ k, Z k w ^ 4 := by
    have e : total Y w = ∑ k, Z k w := hs2 fun a => Y a w
    rw [e, Fin.sum_univ_three, Fin.sum_univ_three]
    have q (x y : ℝ) : x*y ≤ (x^2+y^2)/2 := by linarith [sq_nonneg (x-y), sub_sq x y]
    have p1 : (Z 0 w + Z 1 w + Z 2 w)^2 ≤ 3*(Z 0 w ^ 2 + Z 1 w ^ 2 + Z 2 w ^ 2) := by
      nlinarith [q (Z 0 w) (Z 1 w), q (Z 0 w) (Z 2 w), q (Z 1 w) (Z 2 w)]
    have p2 : (Z 0 w ^ 2 + Z 1 w ^ 2 + Z 2 w ^ 2)^2 ≤ 3*(Z 0 w ^ 4 + Z 1 w ^ 4 + Z 2 w ^ 4) := by
      nlinarith [q (Z 0 w ^ 2) (Z 1 w ^ 2), q (Z 0 w ^ 2) (Z 2 w ^ 2), q (Z 1 w ^ 2) (Z 2 w ^ 2)]
    have p3 := pow_le_pow_left₀ (sq_nonneg _) p1 2
    nlinarith
  have hZi (k) : Integrable (fun x => Z k (draw n x) ^ 4) (iidLaw μ n) :=
    integrable_iid (X := fun w => Z k w ^ 4) (hZ k).1
  have hb : Integrable (fun x => 27*∑ k, Z k (draw n x) ^ 4) (iidLaw μ n) :=
    (integrable_finsetSum _ fun k _ => hZi k).const_mul _
  have hi : Integrable (fun x => (total Y (draw n x))^4) (iidLaw μ n) :=
    hb.mono' ((h.total_meas.comp (measurable_draw n)).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact key _)
  have hsq : √(n:ℝ)^4 = n^2 := by
    rw [show √(n:ℝ)^4 = (√(n:ℝ)^2)^2 by ring, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnp : (0:ℝ) < n := by exact_mod_cast hn0
  simp only [div_pow, hsq]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (by positivity)]
  refine (integral_mono hi hb fun x => key _).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hZi k]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hZn k) (by norm_num)).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem Windows.joint_meas (h : Windows μ M c n A Y) (t : ℝ) :
    StronglyMeasurable fun u => joint μ n Y t u := by
  have hN : Measurable fun w : Batch => (w.1:ℝ) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurable_size
  have h1 : Measurable fun p : ℝ × Batch =>
      Complex.exp (Complex.I * (t*(total Y p.2/√n) + p.1*((p.2.1 - n)/√n) : ℝ)) := by
    have a1 : Measurable fun p : ℝ × Batch => total Y p.2 := h.total_meas.comp measurable_snd
    have a2 : Measurable fun p : ℝ × Batch => (p.2.1:ℝ) := hN.comp measurable_snd
    fun_prop
  exact h1.stronglyMeasurable.integral_prod_right

/-- The characteristic function for a fixed sample size, as a quotient of two integrals. -/
theorem Windows.quotient (h : Windows μ M c n A Y) (hn : 0 < n) (t : ℝ) :
    (∫ x, Complex.exp (Complex.I * (t*(total Y (draw n x)/√n) : ℝ)) ∂iidLaw μ n) *
      (∫ u in -(Real.pi*√n)..Real.pi*√n, joint μ n Y 0 u) =
        ∫ u in -(Real.pi*√n)..Real.pi*√n, joint μ n Y t u := by
  have hm : Measurable fun w => t*(total Y w/√n) := (h.total_meas.div_const _).const_mul _
  have := inversion_quotient μ hn (H := fun w => Complex.exp (Complex.I * (t*(total Y w/√n) : ℝ)))
    (by fun_prop) (int_phase (Z := fun w => t*(total Y w/√n)) hm.aestronglyMeasurable)
  have e (w : Batch) (u : ℝ) : Complex.exp (Complex.I * (t*(total Y w/√n) : ℝ)) *
      Complex.exp (Complex.I * (u*((w.1 - n)/√n) : ℝ)) =
      Complex.exp (Complex.I * (t*(total Y w/√n) + u*((w.1 - n)/√n) : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e] at this
  simpa only [joint, zero_mul, zero_add] using this

end one

/-! ### The limit -/

section limit
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M c : ℝ} {K : ℕ → ℕ}
  {A : ∀ n, Fin (K n) → Set ℝ} {Y : ∀ n, Fin (K n) → Batch → ℝ}

theorem scale_tendsto : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The integral of the joint characteristic function over the period. -/
theorem joint_limit (hc : 0 < c) (h : ∀ᶠ n in atTop, Windows μ M c n (A n) (Y n)) (t : ℝ) :
    Tendsto (fun n : ℕ => (∫ u in -(Real.pi*√n)..Real.pi*√n, joint μ n (Y n) t u) -
      (√(2*Real.pi) : ℝ) * Complex.exp (-(sigP μ n (Y n)*t^2/2) : ℝ)) atTop (𝓝 0) := by
  let J (n : ℕ) : Set ℝ := Ioc (-(Real.pi*√n)) (Real.pi*√n)
  let G (n : ℕ) (u : ℝ) : ℂ := Complex.exp (-quad μ n (Y n) t u/2 : ℝ)
  let F (n : ℕ) (u : ℝ) : ℂ := (J n).indicator (joint μ n (Y n) t) u - G n u
  let D := (1+8*M)/c
  let D₁ := Real.exp ((4*(1+M+1/c^2)^2/min 1 (2/Real.pi^2*c^2) + 3*(1+M+1/c^2))*t^2/c) *
      (10*(1+6/(c*min 1 (2/Real.pi^2*c^2)/4)^3))
  let D₂ := 4*Real.exp (t^2*D/2)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hD1 : 0 ≤ D₁ := by have := Real.pi_pos; positivity
  have hGb : ∀ᶠ n in atTop, ∀ u, ‖G n u‖ ≤ D₂*(1+u^2)⁻¹ := by
    filter_upwards [h, hpos] with n hw hn u
    obtain ⟨-, a2, a3⟩ := hw.var_bounds hc hn
    exact normal_domination a2 a3
  have hGm (n) : AEStronglyMeasurable (G n) volume := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [G, quad]; fun_prop
  have hFm : ∀ᶠ n in atTop, AEStronglyMeasurable ((J n).indicator (joint μ n (Y n) t)) volume := by
    filter_upwards [h] with n hw
    exact (hw.joint_meas t).aestronglyMeasurable.indicator measurableSet_Ioc
  have hFb : ∀ᶠ n in atTop, ∀ u, ‖(J n).indicator (joint μ n (Y n) t) u‖ ≤ D₁*(1+u^2)⁻¹ := by
    filter_upwards [h, hpos] with n hw hn u
    by_cases hu : u ∈ J n
    · rw [indicator_of_mem hu]
      exact hw.domination hc hn (abs_le.mpr ⟨hu.1.le, hu.2⟩)
    · rw [indicator_of_notMem hu, norm_zero]; positivity
  have hb (D : ℝ) : Integrable (fun u : ℝ => D*(1+u^2)⁻¹) := integrable_inv_one_add_sq.const_mul D
  have hlim : Tendsto (fun n => ∫ u, F n u) atTop (𝓝 (∫ _u : ℝ, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => (D₁+D₂)*(1+u^2)⁻¹)
      ?_ ?_ (hb _) (ae_of_all _ fun u => ?_)
    · filter_upwards [hFm] with n h1 using h1.sub (hGm n)
    · filter_upwards [hFb, hGb] with n h1 h2
      refine ae_of_all _ fun u => (norm_sub_le _ _).trans ((add_le_add (h1 u) (h2 u)).trans_eq ?_)
      ring
    · refine squeeze_zero_norm' (a := fun n : ℕ =>
        5*(1+8*(t^4*M+u^4*(3/c^4+1/c^2)))^2/c*(1/√((n:ℝ)^(1/3:ℝ)))) ?_ ?_
      · have hu : ∀ᶠ n : ℕ in atTop, |u| < Real.pi*√n :=
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
            Real.pi_pos).eventually_gt_atTop _
        filter_upwards [h, hpos, hu] with n hw hn hu
        have hu' : u ∈ J n := ⟨(abs_lt.mp hu).1, (abs_lt.mp hu).2.le⟩
        simp only [F]
        rw [indicator_of_mem hu']
        exact hw.pointwise hc hn t u
      · have h1 : Tendsto (fun n : ℕ => 1/√((n:ℝ)^(1/3:ℝ))) atTop (𝓝 0) :=
          (tendsto_const_nhds).div_atTop (Real.tendsto_sqrt_atTop.comp scale_tendsto)
        simpa only [mul_zero] using h1.const_mul (5*(1+8*(t^4*M+u^4*(3/c^4+1/c^2)))^2/c)
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hFm, hFb, hGb] with n h1 h2 h3
  have i1 := (hb D₁).mono' h1 (ae_of_all _ h2)
  have i2 := (hb D₂).mono' (hGm n) (ae_of_all _ h3)
  have h0 : -(Real.pi*√n) ≤ Real.pi*√(n:ℝ) := by
    have : 0 ≤ Real.pi*√(n:ℝ) := by have := Real.pi_pos; positivity
    linarith
  simp only [F]
  rw [integral_sub i1 i2, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le h0]
  congr 1
  exact normal_slice _ _ t

/-- **The normal limit of a sum over windows, for a fixed sample size.** The hypotheses are needed
for large n only. -/
theorem Windows.clt (hc : 0 < c) (h : ∀ᶠ n in atTop, Windows μ M c n (A n) (Y n)) :
    (∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((iidLaw μ n).map fun X => total (Y n) (draw n X) / √n) t -
        Complex.exp (-(sigP μ n (Y n) * t^2/2) : ℝ)) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => (∫ X, total (Y n) (draw n X) ∂iidLaw μ n) / √n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (∫ X, total (Y n) (draw n X)^2 ∂iidLaw μ n) / n - sigP μ n (Y n))
      atTop (𝓝 0) := by
  let ψ (n : ℕ) (t : ℝ) : ℂ :=
    ∫ x, Complex.exp (Complex.I * (t*(total (Y n) (draw n x)/√n) : ℝ)) ∂iidLaw μ n
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hZm : ∀ᶠ n in atTop, Measurable fun x => total (Y n) (draw n x)/√n := by
    filter_upwards [h] with n hw using (hw.total_meas.comp (measurable_draw n)).div_const _
  have hψ (t : ℝ) : Tendsto (fun n => ψ n t - Complex.exp (-(sigP μ n (Y n)*t^2/2) : ℝ))
      atTop (𝓝 0) := by
    have h1 := joint_limit hc h t
    have h0 := joint_limit hc h 0
    have hr : ((√(2*Real.pi) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)).ne'
    have h2 : Tendsto (fun n : ℕ => ψ n t * ((∫ u in -(Real.pi*√n)..Real.pi*√n,
        joint μ n (Y n) 0 u) - (√(2*Real.pi) : ℝ) *
          Complex.exp (-(sigP μ n (Y n)*0^2/2) : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h0)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) norm_phase
    have h3 := ((h1.sub h2).div_const ((√(2*Real.pi) : ℝ) : ℂ))
    rw [sub_zero, zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [h, hpos] with n hw hn
    have hq := hw.quotient hn t
    rw [← hq]
    have e0 : Complex.exp (-(sigP μ n (Y n)*0^2/2) : ℝ) = 1 := by simp
    rw [e0]
    change (ψ n t * _ - _ - ψ n t * _)/_ = _
    field_simp
    ring
  refine ⟨fun t => (hψ t).congr' ?_, ?_⟩
  · filter_upwards [hZm] with n hm
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    congr 1; push_cast; ring
  have hsmall : ∀ᶠ n : ℕ in atTop, 2/c^2 ≤ (n:ℝ)^(1/3:ℝ) := scale_tendsto.eventually_ge_atTop _
  have h4 : ∀ᶠ n : ℕ in atTop, Integrable (fun x => (total (Y n) (draw n x)/√n)^4) (iidLaw μ n) ∧
      ∫ x, (total (Y n) (draw n x)/√n)^4 ∂iidLaw μ n ≤ 729*M/c^2 := by
    filter_upwards [h, hsmall, eventually_ge_atTop 4] with n hw hT hn
    refine hw.iid_four hc hn fun a => ((hw.rates hc (by omega) a).2.2).trans ?_
    refine one_div_le_one_div_of_le (by norm_num) ?_
    rw [div_le_iff₀ (by positivity)] at hT
    linarith
  have hB : 0 ≤ 729*M/c^2 := by
    obtain ⟨n, hn⟩ := h4.exists
    exact (integral_nonneg fun x => by positivity).trans hn.2
  have key := moments_of_char (ψ := ψ) (C := 4*(1+729*M/c^2)) (D := (1+8*M)/c)
    (m₁ := fun n => ∫ x, total (Y n) (draw n x)/√n ∂iidLaw μ n)
    (m₂ := fun n => ∫ x, (total (Y n) (draw n x)/√n)^2 ∂iidLaw μ n)
    (s := fun n => sigP μ n (Y n)) (by positivity) ?_ ?_ hψ
  · refine ⟨key.1.congr fun n => integral_div _ _, key.2.congr fun n => ?_⟩
    simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), integral_div]
  · filter_upwards [h, hpos] with n hw hn
    obtain ⟨a1, a2, a3⟩ := hw.var_bounds hc hn
    refine ⟨a1, le_trans ?_ a3⟩
    unfold sigP; linarith [sq_nonneg (covP μ n (Y n))]
  · filter_upwards [hZm, h4] with n hm h4 t
    exact char_expand hm.aestronglyMeasurable h4.1 h4.2 t

/-- **The normal limit**, in the form of the contract in `oracle/notes/clt-lean.md`. The conditions
on the regions are needed for large n only: for small n there can be no region at all. -/
theorem window_clt (μ : Measure ℝ) [IsProbabilityMeasure μ] {M c : ℝ} (hc : 0 < c)
    {K : ℕ → ℕ} (hK : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^(1/3:ℝ) ≤ K n ∧ (K n : ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c)
    {A : ∀ n, Fin (K n) → Set ℝ} (hA : ∀ᶠ n : ℕ in atTop, ∀ a, MeasurableSet (A n a))
    (hd : ∀ᶠ n : ℕ in atTop, Pairwise fun a a' => Disjoint (A n a) (A n a'))
    (hu : ∀ᶠ n : ℕ in atTop, ⋃ a, A n a = univ)
    (hm : ∀ᶠ n : ℕ in atTop, ∀ a, c / K n ≤ μ.real (A n a) ∧ μ.real (A n a) ≤ 1 / (c * K n))
    {Y : ∀ n, Fin (K n) → Batch → ℝ}
    (hY : ∀ᶠ n : ℕ in atTop, ∀ a, Measurable[countField (A n a)] (Y n a))
    (h0 : ∀ᶠ n : ℕ in atTop, ∀ a, ∫ w, Y n a w ∂poissonSample μ n = 0)
    (h4 : ∀ᶠ n : ℕ in atTop, ∀ a, Integrable (fun w => Y n a w ^ 4) (poissonSample μ n) ∧
      ∫ w, Y n a w ^ 4 ∂poissonSample μ n ≤ M * (n:ℝ)^(4/3:ℝ)) :
    let S (n : ℕ) (w : Batch) := ∑ a, Y n a w
    let σ (n : ℕ) := (Var[S n; poissonSample μ n] -
      cov[S n, fun w => (w.1 : ℝ); poissonSample μ n]^2 / n) / n
    (∀ t : ℝ, Tendsto (fun n : ℕ => charFun ((iidLaw μ n).map fun X => S n (draw n X) / √n) t -
      Complex.exp (-(σ n * t^2/2 : ℝ))) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => (∫ X, S n (draw n X) ∂iidLaw μ n) / √n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (∫ X, S n (draw n X)^2 ∂iidLaw μ n) / n - σ n) atTop (𝓝 0) := by
  intro S σ
  have h : ∀ᶠ n in atTop, Windows μ M c n (A n) (Y n) := by
    filter_upwards [hK, hA, hd, hu, hm, hY, h0, h4] with n a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1.1, a1.2, a2, a3, a4, a5, a6, a7, a8⟩
  have e (n : ℕ) : σ n = sigP μ n (Y n) := by
    change (Var[total (Y n); _] - cov[total (Y n), _; _]^2/n)/n = _
    unfold sigP varP covP; ring
  simp only [e, ← Complex.ofReal_neg]
  exact Windows.clt hc h

end limit

end OracleCount.CLT
