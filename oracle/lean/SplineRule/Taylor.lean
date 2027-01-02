import SplineRule.Basic

/-! # Taylor's formula and the order of integration

Tools for `SplineRule/Parts.lean` and `SplineRule/OneStep.lean`, and the definition of H^s[0,1].

* `exists_taylor`: Taylor's formula from the right end of an interval, with the integral remainder.
* `integral_rest`: the order of integration in ∫ (∫ ramp(t-y) R(dy)) d(t) dt. -/

open MeasureTheory Set Polynomial Filter
open scoped Nat Topology
noncomputable section
namespace SplineRule
variable {n m s : ℕ} {X : Fin n → ℝ} {g h d : Fun}

/-- `g` is in H^s[0,1], for `s ≥ 1`: it has `s - 1` continuous derivatives on [0,1], the last of them is
absolutely continuous, and the derivative of order `s` is square integrable. -/
structure Hs (s : ℕ) (g : Fun) : Prop where
  smooth : ContDiffOn ℝ (s - 1 : ℕ) g (Icc 0 1)
  ac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (s - 1) g (Icc 0 1)) 0 1
  square : Square (iteratedDeriv s g)

/-- The power t^m/m! for t > 0, and 0 otherwise. -/
def ramp (m : ℕ) (t : ℝ) : ℝ := if 0 < t then t ^ m / m ! else 0

/-- ∫ v dR for the measure `R = F_n - h dx` on [0,1], where `F_n` is the empirical distribution. -/
def rest (X : Fin n → ℝ) (h v : Fun) : ℝ := mean X v - pair h v

/-! ## Members of H^s -/

/-- A function with `s` continuous derivatives on the line is in H^s. -/
theorem _root_.ContDiff.hs (hs : 1 ≤ s) (hg : ContDiff ℝ s g) : Hs s g where
  smooth := (hg.of_le (by exact_mod_cast Nat.sub_le s 1)).contDiffOn
  ac := by
    have h1 : ContDiffOn ℝ ((s - 1 + 1 : ℕ)) g (Icc 0 1) := by
      rw [Nat.sub_add_cancel hs]; exact hg.contDiffOn
    have h2 := ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      (uniqueDiffOn_Icc zero_lt_one)).mp h1).2
    rw [← uIcc_of_le (zero_le_one' ℝ)] at h2 ⊢
    exact h2.absolutelyContinuousOnInterval
  square := (hg.continuous_iteratedDeriv s le_rfl).continuousOn.square

/-- For `s = 1`: absolutely continuous with a square integrable derivative. -/
theorem hs_one : Hs 1 g ↔ AbsolutelyContinuousOnInterval g 0 1 ∧ Square (deriv g) := by
  constructor
  · intro h
    have h1 := h.ac; have h2 := h.square
    simp only [Nat.sub_self, iteratedDerivWithin_zero, iteratedDeriv_one] at h1 h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    refine ⟨?_, by simpa using h1, by simpa using h2⟩
    have := h1.continuousOn
    rw [uIcc_of_le zero_le_one] at this
    simpa using this

theorem Hs.continuousOn (h : Hs s g) : ContinuousOn g (Icc 0 1) := h.smooth.continuousOn

/-! ## Taylor's formula -/

theorem within_subset {k : ℕ} {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ Icc 0 1)
    (hg : ContDiffOn ℝ k g (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin k g (Icc a b) t = iteratedDerivWithin k g (Icc 0 1) t := by
  rw [iteratedDerivWithin, iteratedDerivWithin,
    iteratedFDerivWithin_subset hs (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc zero_lt_one) hg ht]

theorem within_interior {k : ℕ} {a b t : ℝ} (ht : t ∈ Ioo a b) :
    iteratedDerivWithin k g (Icc a b) t = iteratedDeriv k g t := by
  rw [← iteratedDerivWithin_univ, iteratedDerivWithin, iteratedDerivWithin,
    iteratedFDerivWithin_congr_set (eventuallyEqSet_univ.mpr (Icc_mem_nhds ht.1 ht.2))]

/-- **Taylor's formula** from the right end `b`. -/
theorem exists_taylor (hg : Hs (m + 1) g) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ∃ p ∈ degreeLT ℝ (m + 1), ∀ y ∈ Icc 0 b, g y = p.eval y +
      (-1) ^ (m + 1) * ∫ t in y..b, (t - y) ^ m / m ! * iteratedDeriv (m + 1) g t := by
  have hsm : ContDiffOn ℝ m g (Icc 0 1) := hg.smooth
  have hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin m g (Icc 0 1)) 0 1 := hg.ac
  refine ⟨∑ k ∈ Finset.range (m + 1),
    C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k g (Icc 0 1) b) * (Polynomial.X - C b) ^ k,
    Submodule.sum_mem _ fun k hk => ?_, fun y hy => ?_⟩
  · rw [C_mul']
    refine Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_)
    rw [degree_pow, degree_X_sub_C, nsmul_one]
    exact_mod_cast Finset.mem_range.mp hk
  rw [eval_finsetSum]
  rcases hy.2.eq_or_lt with rfl | hyb
  · rw [intervalIntegral.integral_same, Finset.sum_range_succ']
    simp
  have hsub : Icc y b ⊆ Icc 0 1 := Icc_subset_Icc hy.1 hb.2
  have hu : uIcc b y = Icc y b := uIcc_of_ge hyb.le
  have h1 := taylor_integral_remainder_of_absolutelyContinuous (f := g) (x := y) (x₀ := b) (n := m)
    (by rw [hu]; exact hsm.mono hsub) (by
      rw [hu]
      refine AbsolutelyContinuousOnInterval.congr (hac.mono ?_) fun t ht => ?_
      · rw [hu, uIcc_of_le zero_le_one]; exact hsub
      · rw [hu] at ht
        exact (within_subset hyb hsub hsm ht).symm)
  rw [hu, taylor_within_apply, sub_eq_iff_eq_add'] at h1
  rw [h1]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [within_subset hyb hsub (hsm.of_le (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      ⟨hyb.le, le_rfl⟩]
    simp; ring
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hyb.le fun t ht => ?_
    rw [within_interior ht, show y - t = -1 * (t - y) by ring, mul_pow]
    ring

/-! ## The order of integration -/

theorem ramp_measurable (m : ℕ) : Measurable (ramp m) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem ramp_nonneg (m : ℕ) (t : ℝ) : 0 ≤ ramp m t := by
  rw [ramp]; split_ifs with h <;> positivity

theorem ramp_le (m : ℕ) {t : ℝ} (ht : t ≤ 1) : ramp m t ≤ 1 := by
  rw [ramp]; split_ifs with h
  · have h1 : (1:ℝ) ≤ m ! := by exact_mod_cast m.factorial_pos
    exact div_le_one_of_le₀ ((pow_le_one₀ h.le ht).trans h1) (by positivity)
  · exact zero_le_one

theorem ramp_square (m : ℕ) {x : ℝ} (hx : x ≤ 1) : Square fun y => ramp m (x - y) :=
  MemLp.of_bound ((ramp_measurable m).comp (by fun_prop)).aestronglyMeasurable 1
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _)]; exact ramp_le m (by linarith [hy.1])))

theorem ramp_square' (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : Square fun t => ramp m (t - y) :=
  MemLp.of_bound ((ramp_measurable m).comp (by fun_prop)).aestronglyMeasurable 1
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _)]; exact ramp_le m (by linarith [ht.2])))

/-- The order of integration. -/
theorem integral_rest (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : Square h) (hd : Square d) :
    ∫ t in (0:ℝ)..1, rest X h (fun y => ramp m (t - y)) * d t =
      rest X h fun y => ∫ t in (0:ℝ)..1, ramp m (t - y) * d t := by
  set μ := volume.restrict (Ioc (0:ℝ) 1)
  have hint : Integrable (fun z : ℝ × ℝ => h z.2 * ramp m (z.1 - z.2) * d z.1) (μ.prod μ) := by
    have h1 : Integrable (fun z : ℝ × ℝ => d z.1 * h z.2) (μ.prod μ) :=
      Integrable.mul_prod (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hd.int))
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hh.int))
    have h2 := h1.bdd_mul (c := 1) (f := fun z : ℝ × ℝ => ramp m (z.1 - z.2))
      ((ramp_measurable m).comp (by fun_prop)).aestronglyMeasurable (by
        rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
        refine .of_forall fun z hz => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _)]
        exact ramp_le m (by linarith [hz.1.2, hz.2.1]))
    exact h2.congr (.of_forall fun z => by simp only; ring)
  have h3 : IntervalIntegrable (fun t => pair h (fun y => ramp m (t - y)) * d t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine hint.integral_prod_left.congr (.of_forall fun t => ?_)
    simp only [pair, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_mul_const]
  have h4 (i : Fin n) : IntervalIntegrable (fun t => ramp m (t - X i) * d t) volume 0 1 :=
    (ramp_square' m (hX i).1).mul hd
  have h5 : IntervalIntegrable (fun t => mean X (fun y => ramp m (t - y)) * d t) volume 0 1 := by
    have := (IntervalIntegrable.sum Finset.univ fun i _ => h4 i).div_const (n:ℝ)
    refine this.congr (fun t _ => ?_)
    simp [mean, Finset.sum_mul, div_mul_eq_mul_div]
  simp only [rest, sub_mul]
  rw [intervalIntegral.integral_sub h5 h3]
  congr 1
  · simp only [mean, div_mul_eq_mul_div, Finset.sum_mul]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun i _ => h4 i]
  · simp only [pair, intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const,
      ← integral_const_mul, ← mul_assoc]
    exact integral_integral_swap hint

end SplineRule
