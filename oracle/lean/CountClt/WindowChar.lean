module

public import CountClt.CltBounds
public import CountClt.Inversion
public import CountClt.WindowMoments
public import Count.Majorant
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-! # The joint characteristic function of a sum over windows and the sample size

The line is cut into about n^{1/3} regions of comparable probability. Y_a is a centred statistic of
the data in region a, with fourth moment of order n^{4/3} in the Poisson model. `Windows.pointwise`:
the joint characteristic function of the sum and the sample size is close to that of a normal law.
`Windows.domination`: it is bounded by an integrable function. These are the steps of Lemma 14 in
`oracle/notes/clt-lean.md` that use the independence of the windows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M c : ℝ} {n K : ℕ} {A : Fin K → Set ℝ}
  {Y : Fin K → Batch → ℝ} {t u : ℝ}

/-- K regions of comparable probability fill the line, and K is of order n^{1/3}. Y a is a centred
statistic of the data in region a, with a bound for the fourth moment. All means are those of the
Poisson model. -/
structure Windows (μ : Measure ℝ) (M c : ℝ) (n : ℕ) {K : ℕ} (A : Fin K → Set ℝ)
    (Y : Fin K → Batch → ℝ) : Prop where
  low : c*(n:ℝ)^(1/3:ℝ) ≤ K
  high : (K:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c
  meas : ∀ a, MeasurableSet (A a)
  disj : Pairwise fun a a' => Disjoint (A a) (A a')
  cover : ⋃ a, A a = univ
  mass : ∀ a, c/K ≤ μ.real (A a) ∧ μ.real (A a) ≤ 1/(c*K)
  own : ∀ a, Measurable[countField (A a)] (Y a)
  mean : ∀ a, ∫ w, Y a w ∂poissonSample μ n = 0
  four : ∀ a, Integrable (fun w => Y a w ^ 4) (poissonSample μ n) ∧
    ∫ w, Y a w ^ 4 ∂poissonSample μ n ≤ M*(n:ℝ)^(4/3:ℝ)

/-- The sum over the windows. -/
def total (Y : Fin K → Batch → ℝ) (w : Batch) : ℝ := ∑ a, Y a w

/-- The Poisson variance of the sum, divided by n. -/
def varP (μ : Measure ℝ) (n : ℕ) (Y : Fin K → Batch → ℝ) : ℝ := Var[total Y; poissonSample μ n]/n

/-- The Poisson covariance of the sum with the sample size, divided by n. -/
def covP (μ : Measure ℝ) (n : ℕ) (Y : Fin K → Batch → ℝ) : ℝ :=
  cov[total Y, fun w => (w.1 : ℝ); poissonSample μ n]/n

/-- The limit variance. -/
def sigP (μ : Measure ℝ) (n : ℕ) (Y : Fin K → Batch → ℝ) : ℝ := varP μ n Y - covP μ n Y ^ 2

/-- The variance of t S + u N, divided by n. -/
def quad (μ : Measure ℝ) (n : ℕ) (Y : Fin K → Batch → ℝ) (t u : ℝ) : ℝ :=
  t^2*varP μ n Y + 2*t*u*covP μ n Y + u^2

/-- The joint characteristic function in the Poisson model. -/
def joint (μ : Measure ℝ) (n : ℕ) (Y : Fin K → Batch → ℝ) (t u : ℝ) : ℂ :=
  ∫ w, Complex.exp (Complex.I * (t*(total Y w/√n) + u*((w.1 - n)/√n) : ℝ)) ∂poissonSample μ n

/-- The part of one window. -/
def piece (μ : Measure ℝ) (n : ℕ) (A : Fin K → Set ℝ) (Y : Fin K → Batch → ℝ) (t u : ℝ)
    (a : Fin K) (w : Batch) : ℝ := t/√n*Y a w + u/√n*cen μ n (A a) w

/-! ### Units -/

theorem units (hn : 0 < n) : let T := (n:ℝ)^(1/3:ℝ)
    1 ≤ T ∧ (n:ℝ) = T^3 ∧ (n:ℝ)^(4/3:ℝ) = T^4 ∧ √n = T*√T ∧ √T^2 = T ∧ 1 ≤ √T := by
  intro T
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hT : 1 ≤ T := Real.one_le_rpow hn1 (by norm_num)
  have h3 : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hs : √T^2 = T := Real.sq_sqrt (by linarith)
  refine ⟨hT, h3, ?_, ?_, hs, Real.one_le_sqrt.mpr hT⟩
  · simp only [T]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  · rw [h3, show T^3 = T^2*T by ring, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq (by linarith)]

/-! ### The sum over the windows -/

section one
variable (h : Windows μ M c n A Y)
include h

omit [IsProbabilityMeasure μ] in
theorem Windows.Y_meas (a : Fin K) : Measurable (Y a) := (h.own a).mono (countField_le _) le_rfl

omit [IsProbabilityMeasure μ] in
theorem Windows.total_meas : Measurable (total Y) := Finset.measurable_sum _ fun a _ => h.Y_meas a

omit [IsProbabilityMeasure μ] in
theorem Windows.piece_field (t u : ℝ) (a : Fin K) :
    Measurable[countField (A a)] (piece μ n A Y t u a) := by
  have h1 := h.own a
  have h2 := cen_field (μ := μ) (n := n) (h.meas a)
  let _ : MeasurableSpace Batch := countField (A a)
  exact (h1.const_mul _).add (h2.const_mul _)

omit [IsProbabilityMeasure μ] in
theorem Windows.piece_meas (t u : ℝ) (a : Fin K) : Measurable (piece μ n A Y t u a) :=
  (h.piece_field t u a).mono (countField_le _) le_rfl

theorem Windows.indep_of {Z : Fin K → Batch → ℝ} (hZ : ∀ a, Measurable[countField (A a)] (Z a)) :
    iIndepFun Z (poissonSample μ n) :=
  (iIndepFun_iff_iIndep _ _ _).mpr
    (iIndep_of_iIndep_of_le (field_iIndep μ n h.disj) fun a => (hZ a).comap_le)

theorem Windows.sum_mass : ∑ a, μ.real (A a) = 1 := by
  have h1 := measureReal_biUnion_finset (μ := μ) (s := Finset.univ) (f := A)
    (fun a _ b _ hab => h.disj hab) fun a _ => h.meas a
  rw [← h1]
  simp [h.cover]

theorem Windows.sum_cen (w : Batch) : ∑ a, cen μ n (A a) w = w.1 - n := by
  classical
  have h1 : ∑ a, countIn (A a) w = w.1 := by
    simp only [countIn]
    rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    intro i _
    obtain ⟨a, ha⟩ := mem_iUnion.mp (h.cover ▸ mem_univ (w.2 i))
    rw [Finset.sum_eq_single a, ite_eq_left ha]
    · intro b _ hb
      exact ite_eq_right fun h' => disjoint_left.mp (h.disj hb) h' ha
    · simp
  simp only [cen]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.sum_mass, mul_one, ← Nat.cast_sum, h1]

theorem Windows.sum_piece (t u : ℝ) (w : Batch) :
    ∑ a, piece μ n A Y t u a w = t*(total Y w/√n) + u*((w.1 - n)/√n) := by
  simp only [piece]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_cen, total]; ring

theorem Windows.joint_prod (t u : ℝ) : joint μ n Y t u =
    ∏ a, ∫ w, Complex.exp (Complex.I * piece μ n A Y t u a w) ∂poissonSample μ n := by
  have hi := (h.indep_of (h.piece_field t u)).comp
    (fun _ (x : ℝ) => Complex.exp (Complex.I * x)) (fun _ => by fun_prop)
  have h1 := hi.integral_fun_prod_eq_prod_integral fun a => by
    have := h.piece_meas t u a
    exact Measurable.aestronglyMeasurable (by fun_prop)
  simp only [Function.comp_apply] at h1
  rw [← h1, joint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, h.sum_piece]

variable (hc : 0 < c) (hn : 0 < n)
include hc hn

omit [IsProbabilityMeasure μ] in
/-- The rates of the counts. -/
theorem Windows.rates (a : Fin K) : let T := (n:ℝ)^(1/3:ℝ)
    c^2*T^2 ≤ n*μ.real (A a) ∧ n*μ.real (A a) ≤ T^2/c^2 ∧ μ.real (A a) ≤ 1/(c^2*T) := by
  intro T
  obtain ⟨hT, h3, -⟩ := units hn
  change 1 ≤ T at hT
  change (n:ℝ) = T^3 at h3
  have hT0 : 0 < T := by linarith
  have h1 : c*T ≤ K := h.low
  have h2 : (K:ℝ) ≤ T/c := h.high
  have hK : (0:ℝ) < K := lt_of_lt_of_le (by positivity) h1
  obtain ⟨m1, m2⟩ := h.mass a
  have a1 : c^2/T ≤ μ.real (A a) := by
    refine le_trans ?_ m1
    rw [div_le_div_iff₀ hT0 hK]
    rw [le_div_iff₀ hc] at h2
    nlinarith
  have a2 : μ.real (A a) ≤ 1/(c^2*T) := by
    refine m2.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  refine ⟨?_, ?_, a2⟩
  · have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ T^3 by positivity)
    rw [h3]; refine le_trans (le_of_eq ?_) this; field_simp
  · have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ T^3 by positivity)
    rw [h3]; refine this.trans (le_of_eq ?_); field_simp

/-- The moments in the unit n^{1/3}. -/
theorem Windows.four_unit (a : Fin K) : let T := (n:ℝ)^(1/3:ℝ)
    0 ≤ M ∧ Integrable (fun w => (Y a w/T)^4) (poissonSample μ n) ∧
    ∫ w, (Y a w/T)^4 ∂poissonSample μ n ≤ M ∧
    Integrable (fun w => (cen μ n (A a) w/T)^4) (poissonSample μ n) ∧
    ∫ w, (cen μ n (A a) w/T)^4 ∂poissonSample μ n ≤ 3/c^4+1/c^2 ∧
    ∫ w, (cen μ n (A a) w/T)^2 ∂poissonSample μ n ≤ 1/c^2 := by
  intro T
  obtain ⟨hT, -, h4, -⟩ := units hn
  change 1 ≤ T at hT
  change _ = T^4 at h4
  have hT0 : 0 < T := by linarith
  obtain ⟨i1, m1⟩ := h.four a
  rw [h4] at m1
  obtain ⟨r1, r2, -⟩ := h.rates hc hn a
  change c^2*T^2 ≤ _ at r1
  change _ ≤ T^2/c^2 at r2
  obtain ⟨j4, -, k2, k4⟩ := cen_moments (μ := μ) (n := n) (h.meas a)
  have hr0 : 0 ≤ n*μ.real (A a) := le_trans (by positivity) r1
  have hM : 0 ≤ M := by
    have : 0 ≤ ∫ w, Y a w ^ 4 ∂poissonSample μ n := integral_nonneg fun w => by positivity
    exact nonneg_of_mul_nonneg_left (this.trans m1) (by positivity)
  simp only [div_pow, integral_div]
  refine ⟨hM, i1.div_const _, (div_le_iff₀ (by positivity)).mpr m1, j4.div_const _, ?_, ?_⟩
  · rw [k4, div_le_iff₀ (by positivity)]
    have a1 : (n*μ.real (A a))^2 ≤ (T^2/c^2)^2 := pow_le_pow_left₀ hr0 r2 2
    have a2 : T^2/c^2 ≤ T^4/c^2 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hT (by norm_num)) (by positivity)
    have e : (3/c^4+1/c^2)*T^4 = 3*(T^2/c^2)^2 + T^4/c^2 := by field_simp
    rw [e]; linarith
  · rw [k2, div_le_iff₀ (by positivity)]
    refine r2.trans (le_of_eq ?_); ring

omit hc hn in
theorem Windows.Y_int (a : Fin K) : Integrable (Y a) (poissonSample μ n) :=
  (low_moments (h.Y_meas a).aestronglyMeasurable (h.four a).1 one_pos
    (B := ∫ w, Y a w ^ 4 ∂poissonSample μ n) (by simp)).1

omit h hc hn in
theorem four_memLp {Z : Batch → ℝ} (hZ : Measurable Z)
    (h4 : Integrable (fun w => Z w ^ 4) (poissonSample μ n)) : MemLp Z 2 (poissonSample μ n) :=
  (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mpr
    (low_moments hZ.aestronglyMeasurable h4 one_pos (B := ∫ w, Z w ^ 4 ∂poissonSample μ n)
      (by simp)).2.1

/-- The fourth moment of the part of one window. -/
theorem Windows.piece_four (t u : ℝ) (a : Fin K) : let ε := 1/√((n:ℝ)^(1/3:ℝ))
    Integrable (fun w => piece μ n A Y t u a w ^ 4) (poissonSample μ n) ∧
    ∫ w, piece μ n A Y t u a w ^ 4 ∂poissonSample μ n ≤ ε^4*(8*(t^4*M+u^4*(3/c^4+1/c^2))) ∧
    ∫ w, piece μ n A Y t u a w ∂poissonSample μ n = 0 := by
  intro ε
  obtain ⟨hT, -, -, hsn, hs, hs1⟩ := units hn
  obtain ⟨hM, i1, m1, i2, m2, -⟩ := h.four_unit hc hn a
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by linarith
  have hsT : 0 < √T := by linarith
  have e (w : Batch) : piece μ n A Y t u a w = ε*(t*(Y a w/T) + u*(cen μ n (A a) w/T)) := by
    simp only [piece, ε]; rw [hsn]; change _ = 1/√T*_; field_simp
  have key (w : Batch) : piece μ n A Y t u a w ^ 4 ≤
      ε^4*(8*(t^4*(Y a w/T)^4 + u^4*(cen μ n (A a) w/T)^4)) := by
    rw [e, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_pow t, ← mul_pow u]
    set x := t*(Y a w/T)
    set z := u*(cen μ n (A a) w/T)
    nlinarith [sq_nonneg (x-z), sq_nonneg (x+z), sq_nonneg (x^2-z^2), sq_nonneg (x*z),
      sq_nonneg (x^2+z^2), mul_nonneg (sq_nonneg (x-z)) (sq_nonneg (x+z)),
      mul_nonneg (sq_nonneg (x-z)) (add_nonneg (sq_nonneg x) (sq_nonneg z))]
  have hi := (((i1.const_mul (t^4)).add (i2.const_mul (u^4))).const_mul 8).const_mul (ε^4)
  have hint : Integrable (fun w => piece μ n A Y t u a w ^ 4) (poissonSample μ n) :=
    hi.mono' ((h.piece_meas t u a).pow_const 4).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]; exact key w)
  refine ⟨hint, (integral_mono hint hi key).trans ?_, ?_⟩
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_const_mul,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    have a1 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ t^4 by positivity)
    have a2 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ u^4 by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · obtain ⟨j4, k1, -⟩ := cen_moments (μ := μ) (n := n) (h.meas a)
    have hj : Integrable (cen μ n (A a)) (poissonSample μ n) :=
      (four_memLp (cen_meas (h.meas a)) j4).integrable one_le_two
    simp only [piece]
    rw [integral_add ((h.Y_int a).const_mul _) (hj.const_mul _), integral_const_mul,
      integral_const_mul, h.mean, k1]; ring

/-- The sum of the variances of the parts. -/
theorem Windows.sum_sq (t u : ℝ) :
    ∑ a, ∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n = quad μ n Y t u := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL (a) : MemLp (piece μ n A Y t u a) 2 (poissonSample μ n) :=
    four_memLp (h.piece_meas t u a) (h.piece_four hc hn t u a).1
  have hS : MemLp (total Y) 2 (poissonSample μ n) :=
    memLp_finsetSum _ fun a _ => four_memLp (h.Y_meas a) (h.four a).1
  have hNm : Measurable fun w : Batch => (w.1:ℝ) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurable_size
  have hlaw := poissonSample_size μ (n:ℝ≥0)
  obtain ⟨-, p2, -, p4⟩ := poisson_centered (n:ℝ≥0)
  have hNc : MemLp (fun w : Batch => (w.1:ℝ) - n) 2 (poissonSample μ n) := by
    refine (memLp_two_iff_integrable_sq (hNm.sub_const _).aestronglyMeasurable).mpr ?_
    rw [← hlaw] at p2
    exact p2.comp_measurable measurable_size
  have hN : MemLp (fun w : Batch => (w.1:ℝ)) 2 (poissonSample μ n) := by
    have := hNc.add (memLp_const (n:ℝ))
    refine this.ae_eq (ae_of_all _ fun w => ?_)
    simp
  have hvN : Var[fun w : Batch => (w.1:ℝ); poissonSample μ n] = n := by
    have h1 := variance_map (X := fun k : ℕ => (k:ℝ)) (Y := fun w : Batch => w.1)
      (μ := poissonSample μ n) (measurable_of_countable _).aemeasurable measurable_size.aemeasurable
    change _ = Var[fun w : Batch => (w.1:ℝ); poissonSample μ n] at h1
    obtain ⟨q1, q2, q3, q4⟩ := poisson_centered (n:ℝ≥0)
    have q5 : ∫ k : ℕ, (k:ℝ) ∂poissonMeasure (n:ℝ≥0) = n := by
      have hk : Integrable (fun k : ℕ => (k:ℝ)) (poissonMeasure (n:ℝ≥0)) := by
        refine (q1.add (integrable_const (((n:ℝ≥0):ℝ)))).congr (ae_of_all _ fun k => ?_)
        simp
      rw [integral_sub hk (integrable_const _)] at q3
      simp at q3; linarith
    rw [← h1, hlaw, variance_eq_integral (measurable_of_countable _).aemeasurable, q5]
    simpa using q4
  have h1 : ∑ a, ∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n =
      Var[∑ a, piece μ n A Y t u a; poissonSample μ n] := by
    rw [IndepFun.variance_sum (fun a _ => hL a)
      fun a _ b _ hab => (h.indep_of (h.piece_field t u)).indepFun hab]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [variance_of_integral_eq_zero (h.piece_meas t u a).aemeasurable
      (h.piece_four hc hn t u a).2.2]
  have e : (∑ a, piece μ n A Y t u a) =
      fun w => t/√n*total Y w + u/√n*(w.1:ℝ) - u/√n*n := by
    ext w; rw [Finset.sum_apply, h.sum_piece]; ring
  have hs2 : √(n:ℝ)^2 = n := Real.sq_sqrt hn'.le
  have hZ : Measurable fun w : Batch => t/√n*total Y w + u/√n*(w.1:ℝ) :=
    (h.total_meas.const_mul _).add (hNm.const_mul _)
  rw [h1, e, variance_sub_const hZ.aestronglyMeasurable,
    variance_fun_add (hS.const_mul _) (hN.const_mul _), variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right, hvN, quad, varP, covP, div_pow, div_pow,
    hs2]
  have hs0 : √(n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
  have e3 : t/√n*(u/√n*cov[total Y, fun w : Batch => (w.1:ℝ); poissonSample μ n]) =
      t*u*(cov[total Y, fun w : Batch => (w.1:ℝ); poissonSample μ n]/n) := by
    have e4 (C : ℝ) : t/√n*(u/√n*C) = t*u*(C/√(n:ℝ)^2) := by field_simp
    rw [e4, hs2]
  rw [e3]
  field_simp

/-- Bounds for the variances. -/
theorem Windows.var_bounds : 0 ≤ sigP μ n Y ∧ covP μ n Y ^ 2 ≤ varP μ n Y ∧
    varP μ n Y ≤ (1+8*M)/c := by
  have h1 := h.sum_sq hc hn 1 (-covP μ n Y)
  have h2 : 0 ≤ quad μ n Y 1 (-covP μ n Y) := by
    rw [← h1]; exact Finset.sum_nonneg fun a _ => integral_nonneg fun w => sq_nonneg _
  have e : quad μ n Y 1 (-covP μ n Y) = sigP μ n Y := by unfold quad sigP; ring
  have h3 := h.sum_sq hc hn 1 0
  have e3 : quad μ n Y 1 0 = varP μ n Y := by unfold quad; ring
  refine ⟨e ▸ h2, by have := e ▸ h2; unfold sigP at this; linarith, ?_⟩
  obtain ⟨hT, -, -, -, hs, hs1⟩ := units hn
  rw [← e3, ← h3]
  have hK : (K:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c := h.high
  set T := (n:ℝ)^(1/3:ℝ)
  have h4 (a) : ∫ w, piece μ n A Y 1 0 a w ^ 2 ∂poissonSample μ n ≤ 1/T*(1+8*M) := by
    obtain ⟨i4, m4, -⟩ := h.piece_four hc hn 1 0 a
    have := (low_moments (h.piece_meas 1 0 a).aestronglyMeasurable i4
      (show 0 < 1/√T by positivity) m4).2.2.2.2.1
    rw [div_pow, hs, one_pow] at this
    refine this.trans (le_of_eq ?_); ring
  refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · have : c*T ≤ K := h.low
    rw [hK0, Nat.cast_zero] at this
    have : 0 < c*T := by positivity
    linarith
  have hM : 0 ≤ M := (h.four_unit hc hn ⟨0, hK0⟩).1
  refine (mul_le_mul_of_nonneg_right hK (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- **Pointwise**, the joint characteristic function is close to that of a normal law. -/
theorem Windows.pointwise (t u : ℝ) :
    ‖joint μ n Y t u - Complex.exp (-quad μ n Y t u/2 : ℝ)‖ ≤
      5*(1+8*(t^4*M+u^4*(3/c^4+1/c^2)))^2/c*(1/√((n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨hT, -, -, -, hs, hs1⟩ := units hn
  have hK : (K:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c := h.high
  set T := (n:ℝ)^(1/3:ℝ)
  set B := 8*(t^4*M+u^4*(3/c^4+1/c^2))
  have h1 (a) := char_normal (h.piece_meas t u a).aestronglyMeasurable
    (h.piece_four hc hn t u a).1 (h.piece_four hc hn t u a).2.2 (show 0 < 1/√T by positivity)
    ((div_le_one (by positivity)).mpr hs1) (B := B)
    (by have := (h.four_unit hc hn a).1; positivity) (h.piece_four hc hn t u a).2.1
  have e : Complex.exp (-quad μ n Y t u/2 : ℝ) =
      ∏ a, Complex.exp (-(∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n)/2 : ℝ) := by
    rw [← Complex.exp_sum, ← Complex.ofReal_sum, ← h.sum_sq hc hn, ← Finset.sum_div,
      Finset.sum_neg_distrib]
  rw [h.joint_prod, e]
  refine (prod_sub_le _ (fun a _ => norm_phase) fun a _ => ?_).trans
    ((Finset.sum_le_sum fun a _ => h1 a).trans ?_)
  · rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ ∫ w, piece μ n A Y t u a w ^ 2 ∂poissonSample μ n :=
      integral_nonneg fun w => sq_nonneg _
    linarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hK (by positivity)).trans (le_of_eq ?_)
    have e2 : (1/√T)^3 = 1/T*(1/√T) := by
      have : (1/√T)^2 = 1/T := by rw [div_pow, hs, one_pow]
      rw [pow_succ, this]
    rw [e2]; field_simp

/-- **Domination.** -/
theorem Windows.domination (hu : |u| ≤ Real.pi*√n) : ‖joint μ n Y t u‖ ≤
    Real.exp ((4*(1+M+1/c^2)^2/min 1 (2/Real.pi^2*c^2) + 3*(1+M+1/c^2))*t^2/c) *
      (10*(1+6/(c*min 1 (2/Real.pi^2*c^2)/4)^3)) * (1+u^2)⁻¹ := by
  obtain ⟨hT, h3, -, hsn, hs, hs1⟩ := units hn
  have hK1 : c*(n:ℝ)^(1/3:ℝ) ≤ K := h.low
  have hK2 : (K:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c := h.high
  have hun (a) := h.four_unit hc hn a
  have hra (a) := h.rates hc hn a
  have hpf (a) := h.piece_four hc hn 1 1 a
  simp only at hun hra
  set T := (n:ℝ)^(1/3:ℝ)
  have hT0 : 0 < T := by linarith
  have hsT : 0 < √T := by linarith
  set κ := min 1 (2/Real.pi^2*c^2) with hκd
  have hκ : 0 < κ := lt_min one_pos (by have := Real.pi_pos; positivity)
  set B := 1+M+1/c^2
  set ε := 1/√T with hεd
  have hε : 0 < ε := by positivity
  have hε2 : ε^2 = 1/T := by rw [hεd, div_pow, hs, one_pow]
  set m := min 1 (|u| * ε)
  set C := (4*B^2/κ + 3*B)*t^2 with hCd
  have hB (a : Fin K) : 0 ≤ B := by have := (hun a).1; positivity
  have h1 (a) : ‖∫ w, Complex.exp (Complex.I * piece μ n A Y t u a w) ∂poissonSample μ n‖ ≤
      Real.exp (-(κ/4*m^2) + C*ε^2) := by
    obtain ⟨hM, i1, m1, i2, m2, m3⟩ := hun a
    have hYm : Measurable fun w => Y a w/T := (h.Y_meas a).div_const _
    have hUm : Measurable fun w => cen μ n (A a) w/T := (cen_meas (h.meas a)).div_const _
    obtain ⟨-, j2, -, k1, k2, -⟩ := low_moments hYm.aestronglyMeasurable i1 one_pos (B := M)
      (by simpa using m1)
    obtain ⟨-, l2, -⟩ := low_moments hUm.aestronglyMeasurable i2 one_pos (B := 3/c^4+1/c^2)
      (by simpa using m2)
    have hc2 : 0 ≤ 1/c^2 := by positivity
    have h2 := char_modulus (t := t) (u := u) hYm.aestronglyMeasurable hUm.aestronglyMeasurable
      j2 l2 (by rw [integral_div, h.mean, zero_div]) (B := B) (κ := κ) (ε := ε)
      (by rw [one_mul] at k1; linarith) (by rw [one_pow, one_mul] at k2; linarith)
      (by have : 0 ≤ M := hM
          linarith) hκ (min_le_left _ _) hε ?_
    · refine le_trans (le_of_eq ?_) h2
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [piece]
      congr 3
      rw [hsn, hεd]; field_simp
    · have hv : |u/√n| ≤ Real.pi := by
        rw [abs_div, abs_of_pos (show 0 < √(n:ℝ) by rw [hsn]; positivity),
          div_le_iff₀ (by rw [hsn]; positivity)]
        exact hu
      have h4 := cen_phase (μ := μ) (n := n) (h.meas a) hv
      have e (w : Batch) : u*ε*(cen μ n (A a) w/T) = u/√n*cen μ n (A a) w := by
        rw [hsn, hεd]; field_simp
      simp only [e]
      refine h4.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have h5 := mul_le_mul_of_nonneg_right (hra a).1
        (show 0 ≤ 2/Real.pi^2*(u/√n)^2 by positivity)
      refine le_trans ?_ h5
      have e5 : c^2*T^2*(2/Real.pi^2*(u/√n)^2) = 2/Real.pi^2*c^2*(|u| * ε)^2 := by
        rw [mul_pow |u|, sq_abs, hε2, hsn, div_pow, mul_pow T, hs]; field_simp
      rw [e5]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [h.joint_prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => h1 a).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
  have hKp : 0 < K := by
    have : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hK1
    exact_mod_cast this
  have hC0 : 0 ≤ C := by have := hB ⟨0, hKp⟩; positivity
  have h6 : (K:ℝ)*(-(κ/4*m^2) + C*ε^2) ≤ C/c + -(c*κ/4*m^2/ε^2) := by
    have a1 := mul_le_mul_of_nonneg_right hK1 (show 0 ≤ κ/4*m^2 by positivity)
    have a2 := mul_le_mul_of_nonneg_right hK2 (show 0 ≤ C*ε^2 by positivity)
    have e1 : T/c*(C*ε^2) = C/c := by rw [hε2]; field_simp
    have e2 : c*κ/4*m^2/ε^2 = c*T*(κ/4*m^2) := by rw [hε2]; field_simp
    rw [e2]; linarith
  have h7 : |u| * ε^3 ≤ Real.pi := by
    have e1 : ε^3 = 1/√n := by rw [pow_succ, hε2, hsn, hεd]; field_simp
    rw [e1, mul_one_div, div_le_iff₀ (by rw [hsn]; positivity)]; exact hu
  refine (Real.exp_le_exp.mpr h6).trans ?_
  rw [Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tail_weight (by positivity) hε h7) (Real.exp_pos _).le

end one

end OracleCount.CLT
