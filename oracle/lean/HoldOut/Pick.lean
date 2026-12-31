import CountCurve.Tail
import Mathlib.Tactic

/-! # The exponential moment of the error of a mean over independent data -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.HoldOut

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The exponential moment of a bounded variable with mean zero. -/
theorem exp_mean {u : ℝ → ℝ} (hu : Measurable u) (h1 : ∀ x, |u x| ≤ 1) (h0 : ∫ x, u x ∂P = 0) {s : ℝ}
    (hs : ∫ x, u x^2 ∂P ≤ s) : Integrable (fun x => Real.exp (u x)) P ∧ ∫ x, Real.exp (u x) ∂P ≤ Real.exp s := by
  have hb : ∀ g : ℝ → ℝ, Measurable g → (∃ B, ∀ x, |g x| ≤ B) → Integrable g P := fun g hg ⟨B, hB⟩ =>
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun x => hB x)
  have i1 := hb u hu ⟨1, h1⟩
  have i2 := hb (fun x => u x^2) (hu.pow_const 2) ⟨1, fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h1 x)⟩
  have i3 := hb (fun x => Real.exp (u x)) (Real.measurable_exp.comp hu) ⟨Real.exp 1, fun x => by
    rw [Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h1 x))⟩
  refine ⟨i3, ?_⟩
  have i4 : Integrable (fun x => 1 + u x) P := (integrable_const _).add i1
  have h2 := integral_mono i3 (i4.add i2) fun x => by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h1 x))).2
    simp only [Pi.add_apply]; linarith
  simp only [Pi.add_apply] at h2
  rw [integral_add i4 i2, integral_add (integrable_const _) i1, h0] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  linarith [Real.add_one_le_exp s]

variable {v : ℕ} {M l : ℝ}

/-- The error of the mean of h over the data Y. -/
def err (P : Measure ℝ) (h : ℝ → ℝ) (Y : Fin v → ℝ) : ℝ := (∑ i, h (Y i))/v - ∫ x, h x ∂P

omit [IsProbabilityMeasure P] in
theorem err_meas {h : ℝ → ℝ} (hm : Measurable h) : Measurable (err (v := v) P h) :=
  ((Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)).div_const _).sub_const _

theorem err_exp (hv : 0 < v) {h : ℝ → ℝ} (hm : Measurable h) (hM : ∀ x, |h x| ≤ M) {V : ℝ}
    (hV : ∫ x, h x^2 ∂P ≤ V) (hl0 : 0 ≤ l) (hl : l*(2*M) ≤ 1) :
    Integrable (fun Y : Fin v → ℝ => Real.exp (l*v*(err P h Y - l*V))) (Measure.pi fun _ => P) ∧
    ∫ Y : Fin v → ℝ, Real.exp (l*v*(err P h Y - l*V)) ∂(Measure.pi fun _ => P) ≤ 1 := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  obtain ⟨m, hmd⟩ : ∃ m, m = ∫ x, h x ∂P := ⟨_, rfl⟩
  have ih : Integrable h P := Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ hM)
  have ih2 : Integrable (fun x => h x^2) P := Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (M^2)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
  have hmM : |m| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := h) (C := M) (ae_of_all _ hM)
    rw [hmd]; simpa using this
  obtain ⟨ie, h1⟩ := exp_mean (P := P) (u := fun x => l*(h x - m)) (s := l^2*V) (by fun_prop) (fun x => by
      rw [abs_mul, abs_of_nonneg hl0]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hl0) hl
      linarith [abs_sub (h x) m, hM x]) (by
      rw [integral_const_mul, integral_sub ih (integrable_const _), ← hmd]; simp) (by
      have e : ∀ x, (l*(h x - m))^2 = l^2*(h x^2 - 2*m*h x + m^2) := fun x => by ring
      simp only [e]
      have ih3 : Integrable (fun x => h x^2 - 2*m*h x) P := ih2.sub (ih.const_mul _)
      rw [integral_const_mul, integral_add ih3 (integrable_const _),
        integral_sub ih2 (ih.const_mul _), integral_const_mul, ← hmd]
      simp only [integral_const, probReal_univ, one_smul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
      nlinarith [sq_nonneg m])
  have e2 : ∀ Y : Fin v → ℝ, Real.exp (l*v*(err P h Y - l*V)) =
      Real.exp (-(l^2*V*v))*∏ i, Real.exp (l*(h (Y i) - m)) := fun Y => by
    rw [← Real.exp_sum, ← Real.exp_add]; congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, err, ← hmd]
    field_simp; ring
  simp only [e2]
  have i3 : Integrable (fun Y : Fin v → ℝ => ∏ i, Real.exp (l*(h (Y i) - m))) (Measure.pi fun _ => P) :=
    Integrable.fintype_prod (ι := Fin v) (E := ℝ) (μ := fun _ => P)
      (f := fun _ x => Real.exp (l*(h x - m))) fun _ => ie
  refine ⟨i3.const_mul _, ?_⟩
  rw [integral_const_mul, integral_fintype_prod_eq_pow (fun x => Real.exp (l*(h x - m))), Fintype.card_fin]
  have h0 : 0 ≤ ∫ x, Real.exp (l*(h x - m)) ∂P := integral_nonneg fun _ => (Real.exp_pos _).le
  calc _ ≤ Real.exp (-(l^2*V*v))*(Real.exp (l^2*V))^v := by gcongr
    _ = 1 := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero

/-- A factor with conditional mean at most 1 can be left out of a mean over two independent parts. -/
theorem cond_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α → ℝ} {W : α → β → ℝ} (hc : Integrable c μ)
    (c0 : ∀ x, 0 ≤ c x) (hm : Measurable (Function.uncurry W)) (W0 : ∀ x y, 0 ≤ W x y)
    (hW : ∀ x, Integrable (W x) ν ∧ ∫ y, W x y ∂ν ≤ 1) :
    Integrable (fun p : α × β => c p.1*W p.1 p.2) (μ.prod ν) ∧
      ∫ p, c p.1*W p.1 p.2 ∂(μ.prod ν) ≤ ∫ x, c x ∂μ := by
  have hme : AEStronglyMeasurable (fun p : α × β => c p.1*W p.1 p.2) (μ.prod ν) :=
    (hc.aestronglyMeasurable.comp_fst).mul hm.aestronglyMeasurable
  have hle : ∀ x, ∫ y, c x*W x y ∂ν ≤ c x := fun x => by
    rw [integral_const_mul]; exact mul_le_of_le_one_right (c0 x) (hW x).2
  have h0 : ∀ x, 0 ≤ ∫ y, c x*W x y ∂ν := fun x => integral_nonneg fun y => mul_nonneg (c0 x) (W0 x y)
  have hi : Integrable (fun x => ∫ y, c x*W x y ∂ν) μ :=
    hc.mono' hme.integral_prod_right' (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  have hI : Integrable (fun p : α × β => c p.1*W p.1 p.2) (μ.prod ν) := by
    refine (integrable_prod_iff hme).mpr ⟨ae_of_all _ fun x => (hW x).1.const_mul (c x), ?_⟩
    refine hi.congr (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    exact (Real.norm_of_nonneg (mul_nonneg (c0 x) (W0 x y))).symm
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  exact integral_mono hi hc hle

end OracleCount.HoldOut
