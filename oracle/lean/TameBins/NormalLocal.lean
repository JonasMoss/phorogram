module

public import TameBins.NormalOutside
import Mathlib.Tactic

/-!
# The sum over some of the regions is normal and nearly independent of the data outside

`outside_limit`: for a fixed size of the sample. The bound `η` depends on the covariance with the
size, and not on the other constants. This matters in the application, where the constants of
`Windows` get worse if the regions are made longer, but the covariance gets smaller.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Normal
open OracleCount OracleCount.CLT

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M c c' : ℝ} {t u q V C : ℝ}

/-! ### The normal characteristic function -/

theorem exp_sub_one (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 := Real.add_one_le_exp x
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    have h2 := Real.add_one_le_exp (-x)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    linarith
  · have h2 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

theorem tilt (hq : 0 < q) (hC : |C| ≤ 1) (t u : ℝ) : |t*u*C| ≤ q*u^2/4 + t^2/q := by
  have h1 : |t*u*C| ≤ |t| * |u| := by
    rw [abs_mul, abs_mul]; exact mul_le_of_le_one_right (by positivity) hC
  refine h1.trans ?_
  have h2 : 0 ≤ (q*|u|/2 - |t|)^2/q := by positivity
  have e : (q*|u|/2 - |t|)^2/q = q*|u|^2/4 + |t|^2/q - |t| * |u| := by field_simp; ring
  rw [e, sq_abs, sq_abs] at h2
  linarith

theorem gau_eq (V C q t u : ℝ) : gau V C q t u =
    (Real.exp (-(V*t^2/2)) * Real.exp (-(q*u^2/2)) * Real.exp (-(t*u*C)) : ℝ) := by
  rw [gau, ← Real.exp_add, ← Real.exp_add, Complex.ofReal_exp]; congr 2; ring

theorem gau_dom (hq : 0 < q) (hV : 0 ≤ V) (hC : |C| ≤ 1) :
    ‖gau V C q t u‖ ≤ Real.exp (t^2/q)*(1+4/q)*(1+u^2)⁻¹ := by
  rw [gau_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.exp_add,
    ← Real.exp_add]
  have h1 := (neg_le_abs _).trans (tilt hq hC t u)
  have h0 : 0 ≤ V*t^2/2 := by positivity
  have h2 : Real.exp (-(V*t^2/2) + -(q*u^2/2) + -(t*u*C)) ≤
      Real.exp (t^2/q)*Real.exp (-(q*u^2/4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  have h3 := Real.add_one_le_exp (q*u^2/4)
  have h4 : 1+u^2 ≤ (q*u^2/4+1)*(1+4/q) := by
    have e : (q*u^2/4+1)*(1+4/q) = q*u^2/4 + u^2 + 1 + 4/q := by field_simp; ring
    have : 0 ≤ q*u^2/4 + 4/q := by positivity
    rw [e]; linarith
  exact h4.trans (mul_le_mul_of_nonneg_right h3 (by positivity))

theorem gau_split (hq : 0 < q) (hV : 0 ≤ V) {ϑ : ℝ} (hC : |C| ≤ ϑ) (hϑ : ϑ ≤ 1) :
    ‖gau V C q t u - Complex.exp (-(V*t^2/2) : ℝ) * gau V C q 0 u‖ ≤
      ϑ*(|t| * Real.exp (t^2/q)*|u*Real.exp (-(q/4)*u^2)|) := by
  have h0 := (abs_nonneg C).trans hC
  have e : gau V C q t u - Complex.exp (-(V*t^2/2) : ℝ) * gau V C q 0 u =
      (Real.exp (-(V*t^2/2)) * Real.exp (-(q*u^2/2)) * (Real.exp (-(t*u*C)) - 1) : ℝ) := by
    rw [gau_eq, gau_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; norm_num; ring
  have h1 := exp_sub_one (-(t*u*C))
  rw [abs_neg] at h1
  have h2 := Real.exp_le_exp.mpr (tilt hq (hC.trans hϑ) t u)
  have h3 : |t*u*C| ≤ ϑ*(|t| * |u|) := by
    rw [abs_mul, abs_mul, mul_comm ϑ]; exact mul_le_mul_of_nonneg_left hC (by positivity)
  have h4 : Real.exp (-(V*t^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ V*t^2/2 := by positivity
    linarith)
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 1 * Real.exp (-(q*u^2/2)) * (ϑ*(|t| * |u|) * Real.exp (q*u^2/4 + t^2/q)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = ϑ*(|t| * |u|) * (Real.exp (-(q*u^2/2)) * Real.exp (q*u^2/4 + t^2/q)) := by ring
    _ = ϑ*(|t| * |u|) * (Real.exp (t^2/q) * Real.exp (-(q/4)*u^2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = _ := by rw [abs_mul, abs_of_pos (Real.exp_pos (-(q/4)*u^2))]; ring

theorem gau_cont (V C q t : ℝ) : Continuous (gau V C q t) := by unfold gau; fun_prop

omit [IsProbabilityMeasure μ] in
theorem var_nonneg {n K : ℕ} (Y : Fin K → Batch → ℝ) : 0 ≤ varP μ n Y :=
  div_nonneg (variance_nonneg _ _) n.cast_nonneg

/-! ### The limit -/

theorem part_meas {n K : ℕ} {A : Fin K → Set ℝ} {Y : Fin K → Batch → ℝ}
    (h : Windows μ M c n A Y) (s : Finset (Fin K)) (t : ℝ) :
    StronglyMeasurable (part μ n A Y s t) := by
  refine Finset.stronglyMeasurable_fun_prod _ fun a _ => ?_
  have h1 : Measurable fun p : ℝ × Batch =>
      Complex.exp (Complex.I * piece μ n A Y t p.1 a p.2) := by
    have a1 : Measurable fun p : ℝ × Batch => Y a p.2 := (h.Y_meas a).comp measurable_snd
    have a2 : Measurable fun p : ℝ × Batch => cen μ n (A a) p.2 :=
      (cen_meas (h.meas a)).comp measurable_snd
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ((a1.const_mul _).add
      ((measurable_fst.div_const _).mul a2))).const_mul _)
  exact h1.stronglyMeasurable.integral_prod_right

variable {K : ℕ → ℕ} {A : ∀ n, Fin (K n) → Set ℝ} {Y : ∀ n, Fin (K n) → Batch → ℝ}
  {s : ∀ n, Finset (Fin (K n))}

/-- The hypotheses for one n: `s` has a positive share of the regions, `Y a` is zero for the others,
the probability of the regions of `s` is q, and the covariance with the size is at most ϑ. -/
structure Share (μ : Measure ℝ) (M c c' q ϑ : ℝ) (n : ℕ) {K : ℕ} (A : Fin K → Set ℝ)
    (Y : Fin K → Batch → ℝ) (s : Finset (Fin K)) : Prop where
  win : Windows μ M c n A Y
  zero : ∀ a ∉ s, Y a = fun _ => 0
  many : c'*(n:ℝ)^(1/3:ℝ) ≤ s.card
  mass : Normal.mass μ A s = q
  cov : |covP μ n Y| ≤ ϑ

/-- The joint characteristic function is close to the normal one in L¹. -/
theorem part_limit (hc : 0 < c) (hc' : 0 < c') (hq : 0 < q) {ϑ : ℝ} (hϑ : ϑ ≤ 1)
    (h : ∀ᶠ n in atTop, Share μ M c c' q ϑ n (A n) (Y n) (s n)) (t : ℝ) :
    (∀ᶠ n : ℕ in atTop, IntegrableOn (part μ n (A n) (Y n) (s n) t)
      (Ioc (-(Real.pi*√n)) (Real.pi*√n))) ∧
    Tendsto (fun n : ℕ => ∫ u in Ioc (-(Real.pi*√n)) (Real.pi*√n),
      ‖part μ n (A n) (Y n) (s n) t u - gau (varP μ n (Y n)) (covP μ n (Y n)) q t u‖)
        atTop (𝓝 0) := by
  let J (n : ℕ) : Set ℝ := Ioc (-(Real.pi*√n)) (Real.pi*√n)
  let D₁ := Real.exp ((4*(1+M+1/c^2)^2/min 1 (2/Real.pi^2*c^2) + 3*(1+M+1/c^2))*t^2/c) *
      (10*(1+6/(c'*min 1 (2/Real.pi^2*c^2)/4)^3))
  let D₂ := Real.exp (t^2/q)*(1+4/q)
  have hD1 : 0 ≤ D₁ := by have := Real.pi_pos; positivity
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hb (D : ℝ) : Integrable (fun u : ℝ => D*(1+u^2)⁻¹) := integrable_inv_one_add_sq.const_mul D
  have b1 : ∀ᶠ n in atTop, ∀ u ∈ J n, ‖part μ n (A n) (Y n) (s n) t u‖ ≤ D₁*(1+u^2)⁻¹ := by
    filter_upwards [h, hpos] with n hw hn u hu
    exact part_dom hw.win hc hn hc' hw.many (abs_le.mpr ⟨hu.1.le, hu.2⟩)
  constructor
  · filter_upwards [h, b1] with n hw b1
    exact (hb D₁).integrableOn.mono' (part_meas hw.win _ t).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ b1))
  let F (n : ℕ) (u : ℝ) : ℝ := (J n).indicator
    (fun u => ‖part μ n (A n) (Y n) (s n) t u - gau (varP μ n (Y n)) (covP μ n (Y n)) q t u‖) u
  have hlim : Tendsto (fun n => ∫ u, F n u) atTop (𝓝 (∫ _u : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => (D₁+D₂)*(1+u^2)⁻¹)
      ?_ ?_ (hb _) (ae_of_all _ fun u => ?_)
    · filter_upwards [h] with n hw
      exact (((part_meas hw.win _ t).sub (gau_cont _ _ _ t).stronglyMeasurable).norm.indicator
        measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [b1, h] with n h1 hw
      refine ae_of_all _ fun u => ?_
      by_cases hu : u ∈ J n
      · simp only [F]
        rw [indicator_of_mem hu, norm_norm]
        refine (norm_sub_le _ _).trans ((add_le_add (h1 u hu)
          (gau_dom hq (var_nonneg _) (hw.cov.trans hϑ))).trans_eq ?_)
        simp only [D₂]; ring
      · simp only [F]
        rw [indicator_of_notMem hu, norm_zero]; positivity
    · refine squeeze_zero_norm' (a := fun n : ℕ =>
        5*(1+8*(t^4*M+u^4*(3/c^4+1/c^2)))^2/c*(1/√((n:ℝ)^(1/3:ℝ)))) ?_ ?_
      · filter_upwards [h, hpos] with n hw hn
        by_cases hu : u ∈ J n
        · simp only [F]
          rw [indicator_of_mem hu, norm_norm]
          have := part_point hw.win hw.zero hc hn t u
          rwa [hw.mass] at this
        · simp only [F]
          rw [indicator_of_notMem hu, norm_zero]; positivity
      · have h1 : Tendsto (fun n : ℕ => 1/√((n:ℝ)^(1/3:ℝ))) atTop (𝓝 0) :=
          (tendsto_const_nhds).div_atTop (Real.tendsto_sqrt_atTop.comp scale_tendsto)
        simpa only [mul_zero] using h1.const_mul (5*(1+8*(t^4*M+u^4*(3/c^4+1/c^2)))^2/c)
  rw [integral_zero] at hlim
  exact hlim.congr fun n => integral_indicator measurableSet_Ioc

/-- **The sum is nearly normal and nearly independent of the data outside.** -/
theorem outside_limit (t : ℝ) (hq : 0 < q) {η : ℝ} (hη : 0 < η) : ∃ ϑ : ℝ, 0 < ϑ ∧
    ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ] {M c c' : ℝ} {K : ℕ → ℕ}
      {A : ∀ n, Fin (K n) → Set ℝ} {Y : ∀ n, Fin (K n) → Batch → ℝ} {s : ∀ n, Finset (Fin (K n))},
      0 < c → 0 < c' → (∀ᶠ n in atTop, Share μ M c c' q ϑ n (A n) (Y n) (s n)) →
      ∀ᶠ n in atTop, ∀ Φ : Batch → ℂ, Measurable[countField (⋃ a ∈ s n, A n a)ᶜ] Φ →
        (∀ w, ‖Φ w‖ ≤ 1) →
        ‖∫ X, (Complex.exp (Complex.I * (t*(total (Y n) (draw n X)/√n) : ℝ)) -
          Complex.exp (-(varP μ n (Y n)*t^2/2) : ℝ)) * Φ (draw n X) ∂iidLaw μ n‖ ≤ η := by
  let I := ∫ u : ℝ, |t| * Real.exp (t^2/q) * |u*Real.exp (-(q/4)*u^2)|
  have hi : Integrable fun u : ℝ => |t| * Real.exp (t^2/q) * |u*Real.exp (-(q/4)*u^2)| :=
    (integrable_mul_exp_neg_mul_sq (by positivity)).abs.const_mul _
  have hI : 0 ≤ I := integral_nonneg fun u => by positivity
  refine ⟨min 1 (η/(4*(1+I))), by positivity, ?_⟩
  intro μ _ M c c' K A Y s hc hc' h
  set ϑ := min 1 (η/(4*(1+I)))
  have hϑ : ϑ ≤ 1 := min_le_left _ _
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ2 : ϑ*I ≤ η/4 := by
    have h1 : ϑ*(4*(1+I)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨i1, l1⟩ := part_limit hc hc' hq hϑ h t
  obtain ⟨i0, l0⟩ := part_limit hc hc' hq hϑ h 0
  have hj := joint_limit hc (h.mono fun n h => h.win) 0
  have h2 : 1 < √(2*Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.two_le_pi]
  filter_upwards [h, i1, i0, l1.eventually_le_const (show 0 < η/8 by positivity),
    l0.eventually_le_const (show 0 < η/8 by positivity),
    (tendsto_zero_iff_norm_tendsto_zero.mp hj).eventually_le_const (sub_pos.mpr h2),
    eventually_gt_atTop 0] with n hw i1 i0 l1 l0 hj hn Φ hΦ hΦ1
  set P := poissonSample μ n
  set J := Ioc (-(Real.pi*√n)) (Real.pi*√(n:ℝ))
  set z : ℂ := Complex.exp (-(varP μ n (Y n)*t^2/2) : ℝ) with hz
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ varP μ n (Y n)*t^2/2 := by have := var_nonneg (μ := μ) (n := n) (Y n); positivity
    linarith
  let G (t u : ℝ) := gau (varP μ n (Y n)) (covP μ n (Y n)) q t u
  have g1 (t) : IntegrableOn (G t) J :=
    (integrable_inv_one_add_sq.const_mul (Real.exp (t^2/q)*(1+4/q))).integrableOn.mono'
      (gau_cont _ _ _ t).aestronglyMeasurable
      (ae_of_all _ fun u => gau_dom hq (var_nonneg _) (hw.cov.trans hϑ))
  let H (w : Batch) : ℂ :=
    (Complex.exp (Complex.I * (t*(total (Y n) w/√n) : ℝ)) - z) * Φ w
  have hT : Measurable fun w => t*(total (Y n) w/√n) :=
    (hw.win.total_meas.div_const _).const_mul _
  have hH : Measurable H :=
    ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hT).const_mul _)).sub_const
      _).mul (hΦ.mono (countField_le _) le_rfl)
  have hH2 (w) : ‖H w‖ ≤ 2 := by
    simp only [H]; rw [norm_mul]
    have a1 := norm_sub_le (Complex.exp (Complex.I * (t*(total (Y n) w/√n) : ℝ))) z
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I] at a1
    rw [mul_comm Complex.I]
    refine (mul_le_mul (a1.trans (add_le_add_right hz1 1)) (hΦ1 w) (norm_nonneg _)
      (by norm_num)).trans_eq (by norm_num)
  have h3 := inversion_quotient μ hn hH
    (Integrable.of_bound hH.aestronglyMeasurable 2 (ae_of_all _ hH2))
  -- the denominator
  have h4 : 1 ≤ ‖∫ u in -(Real.pi*√n)..Real.pi*√n,
      ∫ w : Batch, Complex.exp (Complex.I * (u * ((w.1 - n)/√n) : ℝ)) ∂P‖ := by
    simp only [joint, zero_mul, zero_add] at hj
    have e0 : Complex.exp (-(sigP μ n (Y n)*0^2/2) : ℝ) = 1 := by simp
    rw [e0, mul_one] at hj
    have a1 := norm_sub_norm_le ((√(2*Real.pi) : ℝ) : ℂ) (∫ u in -(Real.pi*√n)..Real.pi*√n,
      ∫ w : Batch, Complex.exp (Complex.I * (u * ((w.1 - n)/√n) : ℝ)) ∂P)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at a1
    linarith
  -- the numerator
  have h0 : -(Real.pi*√n) ≤ Real.pi*√(n:ℝ) := by
    have : 0 ≤ Real.pi*√(n:ℝ) := by have := Real.pi_pos; positivity
    linarith
  have j1 := (i1.sub (g1 t)).norm
  have j0 := (i0.sub (g1 0)).norm
  have h5 : ‖∫ u in -(Real.pi*√n)..Real.pi*√n,
      ∫ w, H w * Complex.exp (Complex.I * (u * ((w.1 - n)/√n) : ℝ)) ∂P‖ ≤ η := by
    rw [intervalIntegral.integral_of_le h0]
    refine (norm_integral_le_of_norm_le ((j1.add j0).add (hi.const_mul ϑ).integrableOn)
      (ae_of_all _ fun u => ?_)).trans ?_
    · refine (part_mean hw.win hw.zero hΦ hΦ1 z t u).trans ?_
      have e : part μ n (A n) (Y n) (s n) t u - z * part μ n (A n) (Y n) (s n) 0 u =
          (part μ n (A n) (Y n) (s n) t u - G t u) + (-z)*(part μ n (A n) (Y n) (s n) 0 u - G 0 u) +
            (G t u - z * G 0 u) := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
        (gau_split hq (var_nonneg _) hw.cov hϑ))
      rw [norm_mul, norm_neg]
      exact mul_le_of_le_one_left (norm_nonneg _) hz1
    · have a1 : ∫ u in J, ϑ*(|t| * Real.exp (t^2/q) * |u*Real.exp (-(q/4)*u^2)|) ≤ ϑ*I := by
        rw [← integral_const_mul]
        exact setIntegral_le_integral (hi.const_mul ϑ) (ae_of_all _ fun u => by positivity)
      have a2 := integral_add (j1.add j0) (hi.const_mul ϑ).integrableOn
      have a3 := integral_add j1 j0
      simp only [Pi.add_apply, Pi.sub_apply] at a2 a3 ⊢
      rw [a2, a3]
      linarith
  rw [← h3, norm_mul] at h5
  exact (le_mul_of_one_le_right (norm_nonneg _) h4).trans h5

end TameBins.Normal
