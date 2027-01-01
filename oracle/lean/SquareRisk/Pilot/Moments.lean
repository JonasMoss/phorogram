module

public import SquareRisk.Interface

/-! # Moments of a count and of a sum over one interval

For a sample Y from P, `num s Y` is the number of observations in s, and `tot φ Y` is the sum of
φ over the sample. Here φ vanishes outside of s and |φ| ≤ 2. N is the mean of `num s`. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk
variable {P : Measure ℝ} {m : ℕ} {s : Set ℝ} {φ : ℝ → ℝ}

/-- The sum of φ over the sample. -/
def tot (φ : ℝ → ℝ) (Y : Fin m → ℝ) : ℝ := ∑ i, φ (Y i)

/-- The number of observations in s. -/
def num (s : Set ℝ) : (Fin m → ℝ) → ℝ := tot (s.indicator fun _ => 1)

theorem tot_meas (hφ : Measurable φ) : Measurable (tot (m := m) φ) :=
  Finset.measurable_fun_sum _ fun i _ => hφ.comp (measurable_pi_apply i)

theorem one_meas (hs : MeasurableSet s) : Measurable (s.indicator fun _ : ℝ => (1:ℝ)) :=
  measurable_const.indicator hs

theorem num_meas (hs : MeasurableSet s) : Measurable (num (m := m) s) := tot_meas (one_meas hs)

theorem one_range (x : ℝ) : 0 ≤ s.indicator (fun _ : ℝ => (1:ℝ)) x ∧
    s.indicator (fun _ : ℝ => (1:ℝ)) x ≤ 1 := by
  by_cases h : x ∈ s <;> simp [h]

theorem num_eq (Y : Fin m → ℝ) : num s Y = ∑ i, s.indicator (fun _ => (1:ℝ)) (Y i) := rfl

theorem num_nonneg (Y : Fin m → ℝ) : 0 ≤ num s Y := by
  rw [num_eq]; exact Finset.sum_nonneg fun _ _ => (one_range _).1

theorem num_le (Y : Fin m → ℝ) : num s Y ≤ m := by
  rw [num_eq]
  refine (Finset.sum_le_sum fun i _ => (one_range (s := s) (Y i)).2).trans_eq ?_
  simp

/-- φ lives on s and is bounded by 2. -/
def On (s : Set ℝ) (φ : ℝ → ℝ) : Prop := ∀ x, |φ x| ≤ 2 * s.indicator (fun _ => 1) x

theorem On.two (h : On s φ) (x : ℝ) : |φ x| ≤ 2 :=
  (h x).trans (by linarith [(one_range (s := s) x).2])

theorem On.tot_le (h : On s φ) (Y : Fin m → ℝ) : |tot φ Y| ≤ 2 * num s Y := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [num, tot, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

theorem On.sq_le (h : On s φ) (x : ℝ) : φ x ^ 2 ≤ 4 * s.indicator (fun _ => 1) x := by
  rw [← sq_abs]
  have h1 := h x
  have h2 := one_range (s := s) x
  nlinarith [abs_nonneg (φ x)]

theorem one_int (hs : MeasurableSet s) : ∫ x, s.indicator (fun _ : ℝ => (1:ℝ)) x ∂P = P.real s := by
  rw [integral_indicator_const _ hs]; simp

variable [IsProbabilityMeasure P]

theorem On.int (h : On s φ) (hφ : Measurable φ) : Integrable φ P := integrable_bdd hφ h.two

theorem one_integrable (hs : MeasurableSet s) : Integrable (s.indicator fun _ : ℝ => (1:ℝ)) P :=
  integrable_bdd (one_meas hs) (B := 1) fun x => by
    rw [abs_of_nonneg (one_range x).1]; exact (one_range x).2

theorem On.mean_le (h : On s φ) (hφ : Measurable φ) (hs : MeasurableSet s) :
    |∫ x, φ x ∂P| ≤ 2 * P.real s := by
  rw [← one_int hs, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (h.int hφ).abs ((one_integrable hs).const_mul 2) h)

theorem On.sq_mean_le (h : On s φ) (hφ : Measurable φ) (hs : MeasurableSet s) :
    ∫ x, φ x ^ 2 ∂P ≤ 4 * P.real s := by
  rw [← one_int hs, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((one_integrable hs).const_mul 4) (ae_of_all _ h.sq_le)

/-- **The exponential moment of the count.** -/
theorem num_exp (hs : MeasurableSet s) (θ : ℝ) :
    ∫ Y : Fin m → ℝ, Real.exp (θ * num s Y) ∂Measure.pi (fun _ => P) ≤
      Real.exp (m * P.real s * (Real.exp θ - 1)) := by
  have e1 : ∀ x, Real.exp (θ * s.indicator (fun _ : ℝ => (1:ℝ)) x) =
      1 + (Real.exp θ - 1) * s.indicator (fun _ : ℝ => (1:ℝ)) x := fun x => by
    by_cases h : x ∈ s <;> simp [h]
  simp only [num, tot, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x => Real.exp (θ * s.indicator (fun _ : ℝ => (1:ℝ)) x)),
    Fintype.card_fin, mul_assoc, Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) ?_ _
  simp only [e1]
  rw [integral_add (integrable_const _) ((one_integrable hs).const_mul _), integral_const_mul,
    one_int hs]
  have := Real.add_one_le_exp (P.real s * (Real.exp θ - 1))
  simp only [integral_const, probReal_univ, one_smul]
  linarith

theorem bdd_exp {F : (Fin m → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (h : ∀ Y, |F Y| ≤ B) :
    Integrable (fun Y => Real.exp (F Y)) (Measure.pi fun _ : Fin m => P) :=
  integrable_bdd (Real.measurable_exp.comp hF) (B := Real.exp B) fun Y => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h Y))

theorem num_exp_int (hs : MeasurableSet s) (θ : ℝ) :
    Integrable (fun Y => Real.exp (θ * num s Y)) (Measure.pi fun _ : Fin m => P) :=
  bdd_exp ((num_meas hs).const_mul θ) (B := |θ| * m) fun Y => by
    rw [abs_mul, abs_of_nonneg (num_nonneg Y)]
    exact mul_le_mul_of_nonneg_left (num_le Y) (abs_nonneg _)

/-- The centred sum. -/
def dif (P : Measure ℝ) (φ : ℝ → ℝ) (Y : Fin m → ℝ) : ℝ := tot φ Y - m * ∫ x, φ x ∂P

omit [IsProbabilityMeasure P] in
theorem dif_meas (hφ : Measurable φ) : Measurable (dif (m := m) P φ) :=
  (tot_meas hφ).sub_const _

theorem On.dif_le (h : On s φ) (Y : Fin m → ℝ) : |dif P φ Y| ≤ 4 * m := by
  have h1 := h.tot_le Y
  have h2 : |∫ x, φ x ∂P| ≤ 2 := by
    have h0 : ∀ x, ‖φ x‖ ≤ 2 := h.two
    simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ h0)
  have h3 := num_le (s := s) Y
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  have : (m:ℝ) * |∫ x, φ x ∂P| ≤ m * 2 := by gcongr
  linarith

/-- **The exponential moment of the centred sum.** -/
theorem On.dif_exp (h : On s φ) (hφ : Measurable φ) (hs : MeasurableSet s) {θ : ℝ}
    (hθ : |θ| ≤ 1/4) : ∫ Y : Fin m → ℝ, Real.exp (θ * dif P φ Y) ∂Measure.pi (fun _ => P) ≤
      Real.exp (4 * θ ^ 2 * (m * P.real s)) := by
  have h1 := exp_moment (ι := Fin m) (P := P) (φ := fun x => θ * φ x) (hφ.const_mul θ) fun x => by
    rw [abs_mul]
    nlinarith [h.two x, abs_nonneg θ, abs_nonneg (φ x)]
  have e1 : ∀ Y : Fin m → ℝ, ∑ i, (θ * φ (Y i) - ∫ x, θ * φ x ∂P) = θ * dif P φ Y := fun Y => by
    rw [integral_const_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, dif, tot]
    simp; ring
  simp only [e1, Fintype.card_fin] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have e2 : ∀ x, (θ * φ x) ^ 2 = θ ^ 2 * φ x ^ 2 := fun x => by ring
  simp only [e2, integral_const_mul]
  calc _ ≤ (m:ℝ) * (θ ^ 2 * (4 * P.real s)) := by gcongr; exact h.sq_mean_le hφ hs
    _ = _ := by ring

theorem On.dif_exp_int (h : On s φ) (hφ : Measurable φ) (θ : ℝ) :
    Integrable (fun Y => Real.exp (θ * dif P φ Y)) (Measure.pi fun _ : Fin m => P) :=
  bdd_exp ((dif_meas hφ).const_mul θ) (B := |θ| * (4 * m)) fun Y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.dif_le Y) (abs_nonneg _)

theorem On.dif_sq_int (h : On s φ) (hφ : Measurable φ) :
    Integrable (fun Y => dif P φ Y ^ 2) (Measure.pi fun _ : Fin m => P) :=
  integrable_bdd ((dif_meas hφ).pow_const 2) (B := (4 * m) ^ 2) fun Y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h.dif_le Y) 2

/-- **The variance.** -/
theorem On.dif_sq (h : On s φ) (hφ : Measurable φ) (hs : MeasurableSet s) :
    ∫ Y : Fin m → ℝ, dif P φ Y ^ 2 ∂Measure.pi (fun _ => P) ≤ 4 * (m * P.real s) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dif, tot]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := emp_var (ι := Fin m) (P := P) hφ h.two
  have e1 : ∀ Y : Fin m → ℝ, dif P φ Y ^ 2 = m ^ 2 * (emp Y φ - ∫ x, φ x ∂P) ^ 2 := fun Y => by
    rw [emp, Fintype.card_fin, ← mul_pow, dif, tot]; congr 1; field_simp
  simp only [e1, integral_const_mul]
  rw [Fintype.card_fin] at h1
  calc _ ≤ (m:ℝ) ^ 2 * (4 * P.real s / m) := by
        gcongr; exact h1.trans (by gcongr; exact h.sq_mean_le hφ hs)
    _ = _ := by field_simp

/-- The mean and the second moment of the count. -/
theorem num_mean (hs : MeasurableSet s) :
    Integrable (num (m := m) s) (Measure.pi fun _ : Fin m => P) ∧
      ∫ Y : Fin m → ℝ, num s Y ∂Measure.pi (fun _ => P) = m * P.real s := by
  have hi : ∀ i : Fin m, Integrable (fun Y : Fin m → ℝ => s.indicator (fun _ : ℝ => (1:ℝ)) (Y i))
      (Measure.pi fun _ => P) := fun i => integrable_bdd ((one_meas hs).comp (measurable_pi_apply i))
        (B := 1) fun Y => by rw [abs_of_nonneg (one_range _).1]; exact (one_range _).2
  have h0 := integrable_finsetSum Finset.univ fun i _ => hi i
  refine ⟨h0, ?_⟩
  have : ∀ i : Fin m, ∫ Y : Fin m → ℝ, s.indicator (fun _ : ℝ => (1:ℝ)) (Y i)
      ∂(Measure.pi fun _ => P) = P.real s := fun i => by
    rw [← one_int hs]
    exact integral_comp_eval (μ := fun _ : Fin m => P) (one_meas hs).aestronglyMeasurable
  simp only [num, tot]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp [this]

theorem num_sq (hs : MeasurableSet s) :
    Integrable (fun Y => num s Y ^ 2) (Measure.pi fun _ : Fin m => P) ∧
      ∫ Y : Fin m → ℝ, num s Y ^ 2 ∂Measure.pi (fun _ => P) ≤
        4 * (m * P.real s) + (m * P.real s) ^ 2 := by
  have h : On s (s.indicator fun _ : ℝ => (1:ℝ)) := fun x => by
    rw [abs_of_nonneg (one_range x).1]; linarith [(one_range (s := s) x).1]
  have h1 := h.dif_sq (P := P) (m := m) (one_meas hs) hs
  have i1 := h.dif_sq_int (P := P) (m := m) (one_meas hs)
  obtain ⟨i2, h2⟩ := num_mean (P := P) (m := m) hs
  set N : ℝ := m * P.real s
  have e : ∀ Y : Fin m → ℝ, num s Y ^ 2 =
      dif P (s.indicator fun _ : ℝ => (1:ℝ)) Y ^ 2 + (2 * N * num s Y - N ^ 2) := fun Y => by
    rw [dif, one_int hs]; change _ = (num s Y - N) ^ 2 + _; ring
  simp only [e]
  have i3 := (i2.const_mul (2 * N)).sub (integrable_const (N ^ 2))
  refine ⟨i1.add i3, ?_⟩
  have e2 := integral_add i1 i3
  simp only [Pi.sub_apply] at e2
  rw [e2, integral_sub (i2.const_mul _) (integrable_const _), integral_const_mul, h2]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end OracleCount.SquareRisk.Pilot
