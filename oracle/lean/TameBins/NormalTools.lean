module

public import CountClt.NormalLimit
import Mathlib.Tactic

/-!
# Convergence in law together with second moments

`Lim P Z ν`: the characteristic functions and the second moments of `Z n` converge to those of `ν`.
Then the means of all continuous functions of at most quadratic growth converge (`Lim.quad`). The
notion is stable under approximation in mean square (`Lim.of_approx`) and under adding a variable
that is normal in the limit and nearly independent (`Lim.add`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Normal
open OracleCount.CLT (int_phase norm_phase char_map phase_sub)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Y Z S : ∀ n, Ω n → ℝ} {ν ν' : Measure ℝ}

/-- Convergence of the characteristic functions and of the second moments. -/
structure Lim (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) (ν : Measure ℝ) : Prop where
  mem : ∀ n, MemLp (Z n) 2 (P n)
  char : ∀ t : ℝ, Tendsto (fun n => ∫ x, Complex.exp (Complex.I * (t * Z n x : ℝ)) ∂P n) atTop
    (𝓝 (charFun ν t))
  second : Tendsto (fun n => ∫ x, Z n x ^ 2 ∂P n) atTop (𝓝 (∫ z, z ^ 2 ∂ν))

/-- The number `z`, cut off at `±M`. -/
def clamp (M z : ℝ) : ℝ := max (-M) (min M z)

theorem clamp_cont (M : ℝ) : Continuous (clamp M) := by unfold clamp; fun_prop

theorem clamp_abs {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clamp M z| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clamp_eq {M z : ℝ} (h : |z| ≤ M) : clamp M z = z := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [clamp, min_eq_right h2, max_eq_right h1]

theorem clamp_sq_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : clamp M z ^ 2 ≤ z ^ 2 := by
  rcases le_total |z| M with h | h
  · rw [clamp_eq h]
  · rw [← sq_abs, ← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg _) ((clamp_abs hM z).trans h) 2

/-- The mean of a bounded continuous function converges. -/
theorem tendsto_bounded [IsProbabilityMeasure ν] (hm : ∀ n, AEMeasurable (Z n) (P n))
    (hc : ∀ t : ℝ, Tendsto (fun n => ∫ x, Complex.exp (Complex.I * (t * Z n x : ℝ)) ∂P n) atTop
      (𝓝 (charFun ν t))) {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C) :
    Tendsto (fun n => ∫ x, φ (Z n x) ∂P n) atTop (𝓝 (∫ z, φ z ∂ν)) := by
  have hp (n) : IsProbabilityMeasure ((P n).map (Z n)) := (Measure.isProbabilityMeasure_map_iff (hm n)).mpr inferInstance
  let μ (n : ℕ) : ProbabilityMeasure ℝ := ⟨(P n).map (Z n), hp n⟩
  have h1 : Tendsto μ atTop (𝓝 (⟨ν, ‹_›⟩ : ProbabilityMeasure ℝ)) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    refine (hc t).congr fun n => ?_
    exact (char_map (hm n).aestronglyMeasurable t).symm
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h1)
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC)
  refine h2.congr fun n => ?_
  exact integral_map (hm n) hφ.aestronglyMeasurable

/-- The second moment beyond a large number is small. -/
theorem tail_small [IsProbabilityMeasure ν] (h : Integrable (fun z => z ^ 2) ν) {ε : ℝ}
    (hε : 0 < ε) : ∃ M : ℝ, 1 ≤ M ∧ ∫ z, z ^ 2 ∂ν - ∫ z, clamp M z ^ 2 ∂ν < ε := by
  have h1 : Tendsto (fun k : ℕ => ∫ z, clamp k z ^ 2 ∂ν) atTop (𝓝 (∫ z, z ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => z ^ 2)
      (fun k => ((clamp_cont k).pow 2).aestronglyMeasurable) h (fun k => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact clamp_sq_le k.cast_nonneg z
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |z|] with k hk
      rw [clamp_eq hk]
  obtain ⟨k, hk, hk1⟩ := ((h1.eventually (lt_mem_nhds
    (show ∫ z, z ^ 2 ∂ν - ε < ∫ z, z ^ 2 ∂ν by linarith))).and (eventually_ge_atTop 1)).exists
  exact ⟨k, by exact_mod_cast hk1, by linarith⟩

theorem clamp_sq_bound {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clamp M z ^ 2| ≤ M^2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (clamp_abs hM z) 2

/-- A function of at most quadratic growth and its values at the number that is cut off. -/
theorem quad_err {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {X : Ω' → ℝ} (hX : AEMeasurable X μ) (h2 : Integrable (fun x => X x ^ 2) μ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z, |φ z| ≤ C * (1 + z ^ 2))
    {M : ℝ} (hM : 1 ≤ M) : |∫ x, φ (X x) ∂μ - ∫ x, φ (clamp (2*M) (X x)) ∂μ| ≤
      6*C*(∫ x, X x ^ 2 ∂μ - ∫ x, clamp M (X x) ^ 2 ∂μ) := by
  -- the pointwise bound
  have key (z : ℝ) :
      |φ z - φ (clamp (2*M) z)| ≤ 6*C*(z^2 - clamp M z ^ 2) := by
    rcases le_or_gt |z| (2*M) with h1 | h1
    · rw [clamp_eq h1, sub_self, abs_zero]
      have := clamp_sq_le (by linarith : 0 ≤ M) z
      exact mul_nonneg (by positivity) (by linarith)
    · have a1 := clamp_sq_le (by linarith : 0 ≤ 2*M) z
      have a2 := (le_abs_self _).trans (clamp_sq_bound (by linarith : 0 ≤ M) z)
      have a3 : (2*M)^2 ≤ z^2 := by
        rw [← sq_abs z]; exact pow_le_pow_left₀ (by linarith) h1.le 2
      have a4 := abs_sub (φ z) (φ (clamp (2*M) z))
      have a5 := hC z
      have a6 := (hC (clamp (2*M) z)).trans (mul_le_mul_of_nonneg_left
        (by linarith : 1 + clamp (2*M) z ^ 2 ≤ 1 + z^2) hC0)
      have a7 : 1 + z^2 ≤ 3*(z^2 - clamp M z ^ 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a7 hC0]
  have i1 : Integrable (fun x => φ (X x)) μ :=
    (((integrable_const 1).add h2).const_mul C).mono'
      (hφ.measurable.comp_aemeasurable hX).aestronglyMeasurable (ae_of_all _ fun x => hC _)
  have i2 : Integrable (fun x => φ (clamp (2*M) (X x))) μ :=
    (((integrable_const 1).add h2).const_mul C).mono'
      ((hφ.comp (clamp_cont _)).measurable.comp_aemeasurable hX).aestronglyMeasurable
      (ae_of_all _ fun x => (hC _).trans (mul_le_mul_of_nonneg_left
        (by have := clamp_sq_le (by linarith : 0 ≤ 2*M) (X x); simpa using this) hC0))
  have i3 : Integrable (fun x => clamp M (X x) ^ 2) μ :=
    .of_bound (((clamp_cont M).pow 2).measurable.comp_aemeasurable hX).aestronglyMeasurable (M^2)
      (ae_of_all _ fun x => clamp_sq_bound (by linarith) _)
  rw [← integral_sub i1 i2, ← integral_sub h2 i3, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs
    ((h2.sub i3).const_mul _) fun x => key _)

/-- **Functions of at most quadratic growth.** -/
theorem Lim.quad [IsProbabilityMeasure ν] (h : Lim P Z ν) (hν : Integrable (fun z => z ^ 2) ν)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C * (1 + z ^ 2)) :
    Tendsto (fun n => ∫ x, φ (Z n x) ∂P n) atTop (𝓝 (∫ z, φ z ∂ν)) := by
  have hC0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
  have hm (n) := (h.mem n).aestronglyMeasurable.aemeasurable
  have hsq (n) : Integrable (fun x => Z n x ^ 2) (P n) := (h.mem n).integrable_sq
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε/(18*C+3) := by positivity
  obtain ⟨M, hM, hMν⟩ := tail_small hν hη
  have l1 := h.second.sub (tendsto_bounded (φ := fun z => clamp M z ^ 2) hm h.char ((clamp_cont M).pow 2)
    (clamp_sq_bound (by linarith : 0 ≤ M)))
  have l2 := tendsto_bounded hm h.char (hφ.comp (clamp_cont (2*M))) (C := C*(1+(2*M)^2))
    fun z => (hC _).trans (mul_le_mul_of_nonneg_left
      (by have := (le_abs_self _).trans (clamp_sq_bound (by linarith : 0 ≤ 2*M) z)
          linarith) hC0)
  filter_upwards [l1.eventually (gt_mem_nhds hMν), (Metric.tendsto_nhds.mp l2) _ hη]
    with n b1 b2
  have e1 := quad_err (hm n) (hsq n) hφ hC0 hC hM
  have e2 := quad_err (μ := ν) (X := id) aemeasurable_id hν hφ hC0 hC hM
  simp only [id] at e2
  rw [Real.dist_eq] at b2 ⊢
  simp only [Function.comp_apply] at b2
  have c1 := mul_le_mul_of_nonneg_left b1.le (by positivity : 0 ≤ 6*C)
  have c2 := mul_le_mul_of_nonneg_left hMν.le (by positivity : 0 ≤ 6*C)
  have c3 : (12*C+1)*(ε/(18*C+3)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  rw [abs_sub_comm] at e2
  calc |∫ x, φ (Z n x) ∂P n - ∫ z, φ z ∂ν| = |(∫ x, φ (Z n x) ∂P n -
        ∫ x, φ (clamp (2*M) (Z n x)) ∂P n) + (∫ x, φ (clamp (2*M) (Z n x)) ∂P n -
        ∫ z, φ (clamp (2*M) z) ∂ν) + (∫ z, φ (clamp (2*M) z) ∂ν - ∫ z, φ z ∂ν)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-! ### Stability -/

/-- Second moments cannot drop in the limit. -/
theorem lower [IsProbabilityMeasure ν] (hν : Integrable (fun z => z ^ 2) ν)
    (hm : ∀ n, MemLp (Z n) 2 (P n))
    (hc : ∀ t : ℝ, Tendsto (fun n => ∫ x, Complex.exp (Complex.I * (t * Z n x : ℝ)) ∂P n) atTop
      (𝓝 (charFun ν t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∫ z, z ^ 2 ∂ν - ε ≤ ∫ x, Z n x ^ 2 ∂P n := by
  obtain ⟨M, hM, h1⟩ := tail_small hν hε
  have hM0 : 0 ≤ M := by linarith
  have hm' (n) := (hm n).aestronglyMeasurable.aemeasurable
  have l1 := tendsto_bounded hm' hc ((clamp_cont M).pow 2) (clamp_sq_bound hM0)
  filter_upwards [l1.eventually (lt_mem_nhds (show ∫ z, z ^ 2 ∂ν - ε < ∫ z, clamp M z ^ 2 ∂ν by
    linarith))] with n h2
  refine h2.le.trans (integral_mono ?_ (hm n).integrable_sq fun x => clamp_sq_le hM0 _)
  exact .of_bound (((clamp_cont M).pow 2).measurable.comp_aemeasurable
    (hm' n)).aestronglyMeasurable (M^2) (ae_of_all _ fun x => clamp_sq_bound hM0 _)

/-- **Adding a normal variable that is nearly independent.** -/
theorem Lim.add [IsProbabilityMeasure ν'] (hν' : Integrable (fun z => z ^ 2) ν') {r : ℝ}
    (hY : Lim P Y ν) (hS : ∀ n, MemLp (S n) 2 (P n))
    (hS2 : Tendsto (fun n => ∫ x, S n x ^ 2 ∂P n) atTop (𝓝 r))
    (hind : ∀ s t : ℝ, Tendsto (fun n => (∫ x, Complex.exp (Complex.I * (s * S n x : ℝ)) *
      Complex.exp (Complex.I * (t * Y n x : ℝ)) ∂P n) - Complex.exp (-(r * s^2/2) : ℝ) *
        ∫ x, Complex.exp (Complex.I * (t * Y n x : ℝ)) ∂P n) atTop (𝓝 0))
    (hc : ∀ t, charFun ν' t = Complex.exp (-(r * t^2/2) : ℝ) * charFun ν t)
    (h2 : ∫ z, z ^ 2 ∂ν' = r + ∫ z, z ^ 2 ∂ν) : Lim P (fun n x => S n x + Y n x) ν' := by
  have ch (e : ℝ) (he : e^2 = 1) (t : ℝ) : Tendsto (fun n =>
      ∫ x, Complex.exp (Complex.I * (t * (e * S n x + Y n x) : ℝ)) ∂P n) atTop
      (𝓝 (charFun ν' t)) := by
    have h3 := (hind (t*e) t).add ((hY.char t).const_mul (Complex.exp (-(r * (t*e)^2/2) : ℝ)))
    rw [zero_add, mul_pow, he, mul_one, ← hc] at h3
    refine h3.congr fun n => ?_
    rw [sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have m1 (n) : MemLp (fun x => 1 * S n x + Y n x) 2 (P n) := ((hS n).const_mul 1).add (hY.mem n)
  have m2 (n) : MemLp (fun x => -1 * S n x + Y n x) 2 (P n) :=
    ((hS n).const_mul (-1)).add (hY.mem n)
  have hsum : Tendsto (fun n => ∫ x, (1 * S n x + Y n x)^2 ∂P n +
      ∫ x, (-1 * S n x + Y n x)^2 ∂P n) atTop (𝓝 (2 * ∫ z, z ^ 2 ∂ν')) := by
    rw [h2]
    refine ((hS2.add hY.second).const_mul 2).congr fun n => ?_
    rw [← integral_add (m1 n).integrable_sq (m2 n).integrable_sq, ← integral_add
      (hS n).integrable_sq (hY.mem n).integrable_sq, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
  refine ⟨fun n => (hS n).add (hY.mem n), fun t => by simpa using ch 1 (by norm_num) t, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε/4 := by positivity
  filter_upwards [lower hν' m1 (ch 1 (by norm_num)) hε4, lower hν' m2 (ch (-1) (by norm_num)) hε4,
    Metric.tendsto_nhds.mp hsum _ hε4] with n a1 a2 a3
  rw [Real.dist_eq, abs_lt] at a3 ⊢
  simp only [one_mul] at a1 a3
  constructor <;> linarith [a3.1, a3.2]

/-- **Approximation in mean square.** -/
theorem Lim.of_approx (hZ : ∀ n, MemLp (Z n) 2 (P n)) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : ∀ n, Ω n → ℝ) (ν' : Measure ℝ), Lim P Y ν' ∧
      (∀ᶠ n in atTop, ∫ x, (Z n x - Y n x)^2 ∂P n ≤ ε) ∧
      (∀ t, ‖charFun ν' t - charFun ν t‖ ≤ D*ε*t^2) ∧
      |∫ z, z ^ 2 ∂ν' - ∫ z, z ^ 2 ∂ν| ≤ D*ε) : Lim P Z ν := by
  have l1 {n} {X : Ω n → ℝ} (hX : MemLp X 2 (P n)) {ε : ℝ} (h : ∫ x, X x ^ 2 ∂P n ≤ ε) :
      ∫ x, |X x| ∂P n ≤ √ε := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h)
    have h2 := variance_nonneg |X| (P n)
    rw [variance_eq_sub hX.abs] at h2
    simpa using h2
  refine ⟨hZ, fun t => ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨ε, hε, h1⟩ : ∃ ε : ℝ, 0 < ε ∧ |t| * √ε + D*ε*t^2 < δ/2 := by
      have h2 : Tendsto (fun ε : ℝ => |t| * √ε + D*ε*t^2) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun ε : ℝ => |t| * √ε + D*ε*t^2 := by fun_prop
        have := this.tendsto 0
        simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, h3, h4⟩ := ((h2.eventually (gt_mem_nhds (half_pos hδ))).and
        self_mem_nhdsWithin).exists
      exact ⟨ε, h4, h3⟩
    obtain ⟨Y, ν', hY, a1, a2, -⟩ := h ε hε
    filter_upwards [a1, Metric.tendsto_nhds.mp (hY.char t) _ (half_pos hδ)] with n b1 b2
    have m := (hZ n).sub (hY.mem n)
    have b3 : ‖(∫ x, Complex.exp (Complex.I * (t * Z n x : ℝ)) ∂P n) -
        ∫ x, Complex.exp (Complex.I * (t * Y n x : ℝ)) ∂P n‖ ≤ |t| * √ε := by
      rw [← integral_sub
        (int_phase (Z := fun x => t * Z n x) ((hZ n).aestronglyMeasurable.const_mul t))
        (int_phase (Z := fun x => t * Y n x) ((hY.mem n).aestronglyMeasurable.const_mul t))]
      refine (norm_integral_le_of_norm_le ((m.integrable one_le_two).abs.const_mul |t|)
        (ae_of_all _ fun x => ?_)).trans ?_
      · refine (phase_sub _ _).trans (le_of_eq ?_)
        rw [← mul_sub, abs_mul]; rfl
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (l1 m b1) (abs_nonneg t)
    rw [dist_eq_norm] at b2 ⊢
    calc _ = ‖((∫ x, Complex.exp (Complex.I * (t * Z n x : ℝ)) ∂P n) -
          ∫ x, Complex.exp (Complex.I * (t * Y n x : ℝ)) ∂P n) +
          ((∫ x, Complex.exp (Complex.I * (t * Y n x : ℝ)) ∂P n) - charFun ν' t) +
          (charFun ν' t - charFun ν t)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (a2 t))
      _ < δ := by linarith
  · -- the second moments
    have sq {n} {X Y : Ω n → ℝ} (hX : MemLp X 2 (P n)) (hY : MemLp Y 2 (P n)) {a : ℝ}
        (ha : 0 < a) : ∫ x, X x ^ 2 ∂P n ≤ (1+a) * ∫ x, Y x ^ 2 ∂P n +
          (1+1/a) * ∫ x, (X x - Y x)^2 ∂P n := by
      have i3 : Integrable (fun x => (X x - Y x)^2) (P n) := (hX.sub hY).integrable_sq
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        (hY.integrable_sq.const_mul _) (i3.const_mul _)]
      refine integral_mono hX.integrable_sq ((hY.integrable_sq.const_mul _).add
        (i3.const_mul _)) fun x => ?_
      have h0 : (1+a) * Y x ^ 2 + (1+1/a) * (X x - Y x)^2 - X x ^ 2 =
          (a * Y x - (X x - Y x))^2/a := by field_simp; ring
      have h1 : 0 ≤ (a * Y x - (X x - Y x))^2/a := by positivity
      linarith
    set s := ∫ z, z ^ 2 ∂ν
    have hs : 0 ≤ s := integral_nonneg fun z => sq_nonneg z
    rw [Metric.tendsto_nhds]
    intro δ hδ
    -- a function of ε that goes to 0
    obtain ⟨a, ha, ha1, h1⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
        a*(s+D+1+δ) + (D+3)*a + D*a < δ/2 := by
      refine ⟨min 1 (δ/(4*(s+3*D+4+δ))), by positivity, min_le_left _ _, ?_⟩
      have := min_le_right 1 (δ/(4*(s+3*D+4+δ)))
      rw [le_div_iff₀ (by positivity)] at this
      set a := min 1 (δ/(4*(s+3*D+4+δ)))
      nlinarith [show 0 < a by positivity]
    obtain ⟨Y, ν', hY, a1, -, a2⟩ := h (a^2) (by positivity)
    filter_upwards [a1, Metric.tendsto_nhds.mp hY.second _ (half_pos (half_pos hδ))] with n b1 b2
    have c1 := sq (hZ n) (hY.mem n) ha
    have c2 := sq (hY.mem n) (hZ n) ha
    have e : ∫ x, (Y n x - Z n x)^2 ∂P n = ∫ x, (Z n x - Y n x)^2 ∂P n :=
      integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    rw [e] at c2
    set z := ∫ x, Z n x ^ 2 ∂P n
    set y := ∫ x, Y n x ^ 2 ∂P n
    set d := ∫ x, (Z n x - Y n x)^2 ∂P n
    set s' := ∫ z, z ^ 2 ∂ν'
    have c3 : (1+1/a)*d ≤ 2*a := by
      have e : (1+1/a)*a^2 = a^2 + a := by field_simp
      have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 1+1/a)
      nlinarith
    have z0 : 0 ≤ z := integral_nonneg fun x => sq_nonneg _
    have y0 : 0 ≤ y := integral_nonneg fun x => sq_nonneg _
    rw [Real.dist_eq, abs_lt] at b2 ⊢
    obtain ⟨a3, a4⟩ := abs_le.mp a2
    have a5 : D*a^2 ≤ D*a := mul_le_mul_of_nonneg_left (by nlinarith) hD
    have a6 : D*a ≤ D := by nlinarith
    have y1 : y ≤ s + D + δ/4 := by linarith [b2.2]
    have c4 : a*y ≤ a*(s+D+δ/4) := mul_le_mul_of_nonneg_left y1 ha.le
    constructor
    · by_contra! hz
      have c5 : a*z ≤ a*s := mul_le_mul_of_nonneg_left (by linarith) ha.le
      nlinarith [b2.1]
    · nlinarith [b2.2]

end TameBins.Normal
