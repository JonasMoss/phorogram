module

public import CountClt.CltBounds
public import CountClt.Transfer
public import Count.Moments
import Mathlib.Tactic

/-! # Moments for the normal limit of a sum over windows

`cen_moments`, `cen_phase`: a centred Poisson count. `sum_four`: the fourth moment of a sum of
independent centred variables. `local_transfer`: means for a fixed sample size, for the data in a
set of probability at most 1/2. `three_parts`: such sets fill the line. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### Centred Poisson counts -/

theorem poisson_shift {r : ℝ≥0} {f : ℕ → ℝ}
    (hf : Integrable (fun n => f (n+1)) (poissonMeasure r)) :
    Integrable (fun n : ℕ => (n:ℝ) * f n) (poissonMeasure r) ∧
      ∫ n, (n:ℝ) * f n ∂poissonMeasure r = r * ∫ n, f (n+1) ∂poissonMeasure r := by
  let p := fun n : ℕ => Real.exp (-(r:ℝ)) * r ^ n / (n.factorial:ℝ)
  have he (n : ℕ) : p (n+1) * ((n+1:ℕ) : ℝ) = (r:ℝ) * p n := by
    unfold p
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hint : Integrable (fun n : ℕ => (n:ℝ)*f n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff, ← summable_nat_add_iff 1]
    convert ((integrable_poissonMeasure_iff.mp hf).mul_left (r:ℝ)) using 1
    funext n
    change p (n+1) * ‖((n+1:ℕ) : ℝ) * f (n+1)‖ = ↑r * (p n * ‖f (n+1)‖)
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, he, mul_assoc]
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint,
    (hasSum_integral_poissonMeasure hint).summable.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, smul_eq_mul]
  rw [integral_poissonMeasure' hf, ← tsum_mul_left]
  simp only [smul_eq_mul]
  refine tsum_congr fun n => ?_
  change p (n+1) * (((n+1:ℕ) : ℝ) * f (n+1)) = ↑r * (p n * f (n+1))
  rw [← mul_assoc, he, mul_assoc]

theorem poisson_centered_four (r : ℝ≥0) :
    Integrable (fun k : ℕ => ((k:ℝ)-r)^4) (poissonMeasure r) ∧
      ∫ k, ((k:ℝ)-r)^4 ∂poissonMeasure r = 3*(r:ℝ)^2 + r := by
  obtain ⟨i1, i2, m1, m2⟩ := poisson_centered r
  obtain ⟨i4, m4⟩ := poisson_four r
  have e3 : (fun k : ℕ => ((k+1:ℕ):ℝ)^2) =
      fun k : ℕ => ((k:ℝ)-r)^2 + (2*r+2)*((k:ℝ)-r) + (r+1)^2 := by
    ext k; push_cast; ring
  have j2 : Integrable (fun k : ℕ => ((k:ℝ)-r)^2 + (2*r+2)*((k:ℝ)-r)) (poissonMeasure r) :=
    i2.add (i1.const_mul _)
  have h3 : Integrable (fun k : ℕ => ((k+1:ℕ):ℝ)^2) (poissonMeasure r) := by
    rw [e3]; exact j2.add (integrable_const _)
  obtain ⟨i3, m3⟩ := poisson_shift (f := fun k => (k:ℝ)^2) h3
  have m3' : ∫ k : ℕ, ((k+1:ℕ):ℝ)^2 ∂poissonMeasure r = r + (r+1)^2 := by
    rw [e3, integral_add j2 (integrable_const _), integral_add i2 (i1.const_mul _),
      integral_const_mul, m1, m2]
    simp
  rw [m3'] at m3
  have e : (fun k : ℕ => ((k:ℝ)-r)^4) = fun k : ℕ => (k:ℝ)^4 - 4*r*((k:ℝ)*(k:ℝ)^2) +
      6*r^2*((k:ℝ)-r)^2 + 8*r^3*((k:ℝ)-r) + 3*r^4 := by ext k; ring
  have a1 : Integrable (fun k : ℕ => (k:ℝ)^4 - 4*r*((k:ℝ)*(k:ℝ)^2)) (poissonMeasure r) :=
    i4.sub (i3.const_mul _)
  have a2 : Integrable (fun k : ℕ => (k:ℝ)^4 - 4*r*((k:ℝ)*(k:ℝ)^2) + 6*r^2*((k:ℝ)-r)^2)
      (poissonMeasure r) := a1.add (i2.const_mul _)
  have a3 : Integrable (fun k : ℕ => (k:ℝ)^4 - 4*r*((k:ℝ)*(k:ℝ)^2) + 6*r^2*((k:ℝ)-r)^2 +
      8*r^3*((k:ℝ)-r)) (poissonMeasure r) := a2.add (i1.const_mul _)
  rw [e]
  refine ⟨a3.add (integrable_const _), ?_⟩
  rw [integral_add a3 (integrable_const _), integral_add a2 (i1.const_mul _),
    integral_add a1 (i2.const_mul _), integral_sub i4 (i3.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, m1, m2, m3, m4]
  simp
  ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {S : Set ℝ}

/-- The centred number of observations in S. -/
def cen (μ : Measure ℝ) (n : ℕ) (S : Set ℝ) (w : Batch) : ℝ := countIn S w - n * μ.real S

omit [IsProbabilityMeasure μ] in
theorem cen_field (hS : MeasurableSet S) : Measurable[countField S] (cen μ n S) := by
  let _ : MeasurableSpace Batch := countField S
  exact ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
    (countIn_field hS subset_rfl)).sub_const _

omit [IsProbabilityMeasure μ] in
theorem cen_meas (hS : MeasurableSet S) : Measurable (cen μ n S) :=
  (cen_field hS).mono (countField_le S) le_rfl

/-- The rate of the count in S. -/
def rate (μ : Measure ℝ) (n : ℕ) (S : Set ℝ) : ℝ≥0 := n * (μ S).toNNReal

omit [IsProbabilityMeasure μ] in
theorem rate_coe : (rate μ n S : ℝ) = n * μ.real S := by
  unfold rate; push_cast; rfl

omit [IsProbabilityMeasure μ] in
theorem cen_eq (w : Batch) : cen μ n S w = (countIn S w : ℝ) - rate μ n S := by rw [cen, rate_coe]

theorem cen_moments (hS : MeasurableSet S) :
    Integrable (fun w => cen μ n S w ^ 4) (poissonSample μ n) ∧
    ∫ w, cen μ n S w ∂poissonSample μ n = 0 ∧
    ∫ w, cen μ n S w ^ 2 ∂poissonSample μ n = n * μ.real S ∧
    ∫ w, cen μ n S w ^ 4 ∂poissonSample μ n = 3*(n * μ.real S)^2 + n * μ.real S := by
  have hm := measurable_countIn hS
  have hlaw : (poissonSample μ n).map (countIn S) = poissonMeasure (rate μ n S) :=
    countIn_law μ n hS
  have key (g : ℕ → ℝ) : ∫ w, g (countIn S w) ∂poissonSample μ n =
      ∫ k, g k ∂poissonMeasure (rate μ n S) := by
    rw [← hlaw, integral_map hm.aemeasurable .of_discrete]
  obtain ⟨-, -, m1, m2⟩ := poisson_centered (rate μ n S)
  obtain ⟨i4, m4⟩ := poisson_centered_four (rate μ n S)
  simp only [cen_eq]
  rw [← rate_coe]
  refine ⟨?_, (key fun k => (k:ℝ) - rate μ n S).trans m1,
    (key fun k => ((k:ℝ) - rate μ n S)^2).trans m2, (key fun k => ((k:ℝ) - rate μ n S)^4).trans m4⟩
  rw [← hlaw] at i4
  exact i4.comp_measurable hm

/-- The modulus of the characteristic function of a centred count. -/
theorem cen_phase (hS : MeasurableSet S) {v : ℝ} (hv : |v| ≤ Real.pi) :
    ‖∫ w, Complex.exp (Complex.I * (v * cen μ n S w : ℝ)) ∂poissonSample μ n‖ ≤
      Real.exp (-(n * μ.real S * (2/Real.pi^2*v^2))) := by
  have hm := measurable_countIn hS
  have hlaw : (poissonSample μ n).map (countIn S) = poissonMeasure (rate μ n S) :=
    countIn_law μ n hS
  have h1 := charFun_map_cast_poissonMeasure (rate μ n S) v
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop), ← hlaw, integral_map hm.aemeasurable .of_discrete] at h1
  have e (w : Batch) : Complex.exp (Complex.I * (v * cen μ n S w : ℝ)) =
      Complex.exp (Complex.I * (-(v * rate μ n S) : ℝ)) *
        Complex.exp (v * (countIn S w : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, cen_eq]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_const_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, h1,
    Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h2 : ((rate μ n S : ℂ) * (Complex.exp (v * Complex.I) - 1)).re =
      rate μ n S * (Real.cos v - 1) := by
    have : ((rate μ n S : ℝ≥0) : ℂ) = ((rate μ n S : ℝ) : ℂ) := rfl
    rw [this, Complex.re_ofReal_mul, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
  rw [h2, ← rate_coe]
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hv) (rate μ n S).coe_nonneg
  linarith

/-! ### Fourth moments of sums, and three parts of small probability -/

theorem indep_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (h : IndepFun X Y P) (hX : AEStronglyMeasurable X P)
    (hY : AEStronglyMeasurable Y P) (iX : Integrable (fun w => X w ^ 4) P)
    (iY : Integrable (fun w => Y w ^ 4) P) (mX : ∫ w, X w ∂P = 0) (mY : ∫ w, Y w ∂P = 0) :
    Integrable (fun w => (X w + Y w)^4) P ∧ Integrable (fun w => (X w + Y w)^2) P ∧
    ∫ w, (X w + Y w)^2 ∂P = ∫ w, X w ^ 2 ∂P + ∫ w, Y w ^ 2 ∂P ∧
    ∫ w, (X w + Y w)^4 ∂P = ∫ w, X w ^ 4 ∂P + 6*((∫ w, X w ^ 2 ∂P)*∫ w, Y w ^ 2 ∂P) +
      ∫ w, Y w ^ 4 ∂P := by
  have low {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z P) (iZ : Integrable (fun w => Z w ^ 4) P) :
      Integrable Z P ∧ Integrable (fun w => Z w ^ 2) P ∧ Integrable (fun w => Z w ^ 3) P := by
    obtain ⟨a1, a2, a3, -⟩ := low_moments hZ iZ one_pos (B := ∫ w, Z w ^ 4 ∂P) (by simp)
    refine ⟨a1, a2, a3.mono' (hZ.pow 3) (ae_of_all _ fun w => ?_)⟩
    simp
  obtain ⟨x1, x2, x3⟩ := low hX iX
  obtain ⟨y1, y2, y3⟩ := low hY iY
  have ind (i j : ℕ) : IndepFun (fun w => X w ^ i) (fun w => Y w ^ j) P :=
    h.comp (φ := fun x : ℝ => x^i) (ψ := fun x : ℝ => x^j) (by fun_prop) (by fun_prop)
  have hp (i j : ℕ) : ∫ w, X w ^ i * Y w ^ j ∂P = (∫ w, X w ^ i ∂P) * ∫ w, Y w ^ j ∂P :=
    (ind i j).integral_fun_mul_eq_mul_integral (hX.pow i) (hY.pow j)
  have x1' : Integrable (fun w => X w ^ 1) P := by simpa using x1
  have y1' : Integrable (fun w => Y w ^ 1) P := by simpa using y1
  have i11 : Integrable (fun w => X w ^ 1 * Y w ^ 1) P := (ind 1 1).integrable_mul x1' y1'
  have i31 : Integrable (fun w => X w ^ 3 * Y w ^ 1) P := (ind 3 1).integrable_mul x3 y1'
  have i22 : Integrable (fun w => X w ^ 2 * Y w ^ 2) P := (ind 2 2).integrable_mul x2 y2
  have i13 : Integrable (fun w => X w ^ 1 * Y w ^ 3) P := (ind 1 3).integrable_mul x1' y3
  have e2 : (fun w => (X w + Y w)^2) = fun w => X w ^ 2 + 2*(X w ^ 1 * Y w ^ 1) + Y w ^ 2 := by
    ext w; ring
  have e4 : (fun w => (X w + Y w)^4) = fun w => X w ^ 4 + 4*(X w ^ 3 * Y w ^ 1) +
      6*(X w ^ 2 * Y w ^ 2) + 4*(X w ^ 1 * Y w ^ 3) + Y w ^ 4 := by ext w; ring
  have a1 : Integrable (fun w => X w ^ 2 + 2*(X w ^ 1 * Y w ^ 1)) P := x2.add (i11.const_mul _)
  have b1 : Integrable (fun w => X w ^ 4 + 4*(X w ^ 3 * Y w ^ 1)) P := iX.add (i31.const_mul _)
  have b2 : Integrable (fun w => X w ^ 4 + 4*(X w ^ 3 * Y w ^ 1) + 6*(X w ^ 2 * Y w ^ 2)) P :=
    b1.add (i22.const_mul _)
  have b3 : Integrable (fun w => X w ^ 4 + 4*(X w ^ 3 * Y w ^ 1) + 6*(X w ^ 2 * Y w ^ 2) +
      4*(X w ^ 1 * Y w ^ 3)) P := b2.add (i13.const_mul _)
  rw [e2, e4]
  refine ⟨b3.add iY, a1.add y2, ?_, ?_⟩
  · rw [integral_add a1 y2, integral_add x2 (i11.const_mul _), integral_const_mul, hp]
    simp only [pow_one, mX]; ring
  · rw [integral_add b3 iY, integral_add b2 (i13.const_mul _), integral_add b1 (i22.const_mul _),
      integral_add iX (i31.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hp, hp, hp]
    simp only [pow_one, mX, mY]; ring

/-- The fourth moment of a sum of independent centred variables. -/
theorem sum_four {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (hi : iIndepFun Y P) (hm : ∀ a, Measurable (Y a)) (h0 : ∀ a, ∫ w, Y a w ∂P = 0)
    {m : ℝ} (hm0 : 0 ≤ m) (h4 : ∀ a, Integrable (fun w => Y a w ^ 4) P ∧ ∫ w, Y a w ^ 4 ∂P ≤ m^2)
    (s : Finset ι) : Integrable (fun w => (∑ a ∈ s, Y a w)^4) P ∧ ∫ w, ∑ a ∈ s, Y a w ∂P = 0 ∧
      ∫ w, (∑ a ∈ s, Y a w)^2 ∂P ≤ s.card*m ∧ ∫ w, (∑ a ∈ s, Y a w)^4 ∂P ≤ 3*(s.card*m)^2 := by
  classical
  have h1 (a) : Integrable (Y a) P :=
    (low_moments (hm a).aestronglyMeasurable (h4 a).1 one_pos (B := m^2)
      (by simpa using (h4 a).2)).1
  have h2 (a) : ∫ w, Y a w ^ 2 ∂P ≤ m := by
    have hme : MemLp (fun w => Y a w ^ 2) 2 P := by
      refine (memLp_two_iff_integrable_sq ((hm a).pow_const 2).aestronglyMeasurable).mpr ?_
      refine (h4 a).1.congr (ae_of_all _ fun w => ?_)
      ring
    have h := variance_nonneg (fun w => Y a w ^ 2) P
    rw [variance_eq_sub hme] at h
    simp only [Pi.pow_apply, ← pow_mul] at h
    norm_num at h
    exact le_of_sq_le_sq (h.trans (h4 a).2) hm0
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨i4, m1, m2, m4⟩ := ih
    have hind : IndepFun (fun w => ∑ b ∈ s, Y b w) (Y a) P := by
      have := hi.indepFun_finsetSum_of_notMem hm ha
      simpa [Finset.sum_fn] using this
    have hsm : Measurable fun w => ∑ b ∈ s, Y b w := Finset.measurable_sum _ fun b _ => hm b
    obtain ⟨j4, -, k2, k4⟩ := indep_four hind hsm.aestronglyMeasurable
      (hm a).aestronglyMeasurable i4 (h4 a).1 m1 (h0 a)
    simp only [Finset.sum_insert ha, add_comm (Y a _), Finset.card_insert_of_notMem ha]
    push_cast
    refine ⟨j4, ?_, ?_, ?_⟩
    · rw [integral_add (integrable_finsetSum _ fun b _ => h1 b) (h1 a), m1, h0, add_zero]
    · rw [k2]; linarith [h2 a]
    · rw [k4]
      have h3 : (∫ w, (∑ b ∈ s, Y b w)^2 ∂P)*∫ w, Y a w ^ 2 ∂P ≤ s.card*m*m :=
        mul_le_mul m2 (h2 a) (integral_nonneg fun w => sq_nonneg _) (by positivity)
      have := (h4 a).2
      have : 0 ≤ m^2 := sq_nonneg m
      nlinarith

/-- For a statistic of the data in a set of probability at most 1/2, the mean for a fixed sample
size is at most three times the Poisson mean. -/
theorem local_transfer (hS : MeasurableSet S) (hp : μ.real S ≤ 1/2) (hn : 4 ≤ n) {X : Batch → ℝ}
    (hX : Measurable[countField S] X) (h0 : ∀ w, 0 ≤ X w) (hi : Integrable X (poissonSample μ n)) :
    ∫ x, X (draw n x) ∂iidLaw μ n ≤ 3 * ∫ w, X w ∂poissonSample μ n := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 ≤ μ.real S := measureReal_nonneg
  have hpos : 0 < (poissonMeasure (n:ℝ≥0)).real {n} := by
    rw [poissonMeasure_real_singleton, NNReal.coe_natCast]
    have : (0:ℝ) < n := by linarith
    positivity
  have hr : (((n:ℝ≥0) * (μ Sᶜ).toNNReal : ℝ≥0) : ℝ) = n * (1-μ.real S) := by
    push_cast
    rw [← measureReal_def, probReal_compl_eq_one_sub hS]
  rw [local_density μ hS hX hi, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (h0 w) (by positivity))
    (hi.const_mul 3) (ae_of_all _ fun w => ?_)
  simp only
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (h0 w)
  refine (div_le_iff₀ hpos).mpr ((measureReal_mono ?_).trans
    ((atom_ratio hn hp0 hp hr (n - countIn S w)).trans ?_))
  · intro l hl
    simp only [mem_ofPred, mem_singleton_iff] at hl ⊢; omega
  · refine mul_le_mul_of_nonneg_right ?_ hpos.le
    have : 1/(n:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith

/-- Three parts of weight at most 1/2. -/
theorem three_parts {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (h1 : ∑ i, p i = 1) (h2 : ∀ i, p i ≤ 1/2) : ∃ s : Fin 3 → Finset ι,
      (∀ k, ∑ i ∈ s k, p i ≤ 1/2) ∧ ∀ f : ι → ℝ, ∑ i, f i = ∑ k, ∑ i ∈ s k, f i := by
  obtain ⟨s, hs, hmax⟩ :=
    (Finset.univ.filter fun s : Finset ι => ∑ i ∈ s, p i ≤ 1/2
      ).exists_max_image Finset.card ⟨∅, by simp⟩
  have hs := (Finset.mem_filter.mp hs).2
  have hne : ∃ a, a ∉ s := by
    by_contra! h
    rw [Finset.eq_univ_iff_forall.mpr h, h1] at hs
    norm_num at hs
  obtain ⟨a, ha⟩ := hne
  have h3 : 1/2 < ∑ i ∈ insert a s, p i := by
    by_contra! h
    have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Finset.card_insert_of_notMem ha] at this
    omega
  have h4 (f : ι → ℝ) : ∑ i, f i = ∑ i ∈ s, f i + f a + ∑ i ∈ (insert a s)ᶜ, f i := by
    rw [← Finset.sum_add_sum_compl (insert a s), Finset.sum_insert ha]; ring
  refine ⟨![s, {a}, (insert a s)ᶜ], fun k => ?_, fun f => ?_⟩
  · fin_cases k
    · exact hs
    · simpa using h2 a
    · have := h4 p
      rw [h1] at this
      rw [Finset.sum_insert ha] at h3
      change ∑ i ∈ (insert a s)ᶜ, p i ≤ 1/2
      linarith
  · rw [h4 f, Fin.sum_univ_three]; simp

end OracleCount.CLT
