import PricedTree.GridMass

/-! The exponential moment at 1/3 for the price 89/20. With X = Z² + G + G' the moment u of the
gain obeys u' = √3 exp(-t/3) u² + E(1 - exp((X-t)/3))₊, and a lower law bounds the last term. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace OracleCount.PricedTree.Grid
attribute [local irreducible] N B

theorem gain_succ_le (t : ℝ) (j : ℕ) (Z : Field) : gain t j Z ≤ gain t (j+1) Z := by
  induction j generalizing Z with
  | zero => exact gain_nonneg t 1 Z
  | succ j ih =>
    change max 0 _ ≤ max 0 _
    exact max_le_max le_rfl (add_le_add (add_le_add le_rfl (ih _)) (ih _))

theorem GainBelow.later {P : (ℝ → ℝ) → Prop} {h t : ℝ} {K j : ℕ} {e : ℕ → ℕ} (hP : Tests t P)
    (he : GainBelow P h t K e j) (m : ℕ) : GainBelow P h t K e (j+m) := by
  induction m with
  | zero => exact he
  | succ m ih =>
    refine fun f hf => (ih f hf).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact integral_mono (lip_int (hP.lip f hf) (gain_int t _)) (lip_int (hP.lip f hf) (gain_int t _))
      fun Z => hP.mono f hf (gain_succ_le t _ Z)

/-- Minus the loss from taking the positive part. -/
def lack (t x : ℝ) : ℝ := exp (min 0 ((x-t)/3)) - 1

theorem lack_mono (t : ℝ) : Mono (lack t) := by
  have hm : Monotone (lack t) := fun x y h => by unfold lack; gcongr
  refine ⟨hm, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (le_of_not_ge h)
  rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (hm h)), abs_of_nonneg (sub_nonneg.mpr h)]
  unfold lack
  set a := min 0 ((x-t)/3)
  set b := min 0 ((y-t)/3)
  have hab : a ≤ b := by simp only [a, b]; gcongr
  have hba : b - a ≤ y - x := by
    have : b ≤ a + (y-x)/3 := by
      simp only [a]
      rw [← min_add_add_right]
      refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans_eq (by ring))
    linarith
  have h1 : exp b * (a-b+1) ≤ exp a := by
    rw [show exp a = exp b * exp (a-b) by rw [← exp_add]; ring_nf]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  have h2 : exp b ≤ 1 := exp_le_one_iff.mpr (min_le_left _ _)
  nlinarith [exp_pos b]

theorem mono_add {f : ℝ → ℝ} (h : Mono f) (s : ℝ) : Mono fun x => f (s+x) :=
  ⟨fun _ _ hxy => h.1 (by linarith), shift_lip h.2 s⟩

/-- exp((x-t)₊/3) = exp((x-t)/3) + (1 - exp((x-t)/3))₊ -/
theorem exp_split (t x : ℝ) : ENNReal.ofReal (exp (1/3 * max 0 (x-t))) =
    ENNReal.ofReal (exp ((x-t)/3)) + ENNReal.ofReal (-lack t x) := by
  have h0 : 0 ≤ -lack t x := by
    have := exp_le_one_iff.mpr (min_le_left 0 ((x-t)/3))
    unfold lack; linarith
  rw [← ENNReal.ofReal_add (exp_pos _).le h0]
  congr 1
  unfold lack
  rcases le_total 0 (x-t) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]; simp; ring_nf
  · rw [max_eq_left h, min_eq_right (by linarith)]; simp

/-- The exponential moment of the gain. -/
def moment (t : ℝ) (j : ℕ) : ℝ≥0∞ := ∫⁻ Z, ENNReal.ofReal (exp (1/3 * gain t j Z)) ∂noise

/-- The mean of (1 - exp((X-t)/3))₊ for X = Z² + G + G'. -/
def loss (t : ℝ) (j : ℕ) : ℝ := ∫ p : ℝ × Field × Field,
  -lack t (p.1^2 + gain t j p.2.1 + gain t j p.2.2) ∂(gaussianReal 0 1).prod (noise.prod noise)

theorem moment_succ (t : ℝ) (j : ℕ) : moment t (j+1) =
    ENNReal.ofReal (√3 * exp (-(t/3))) * moment t j^2 + ENNReal.ofReal (loss t j) := by
  have hL := (lack_mono t).2
  have mL : Measurable (lack t) := hL.continuous.measurable
  have mg := gain_meas t j
  have hi : Integrable (fun p : ℝ × Field × Field => p.1^2 + gain t j p.2.1 + gain t j p.2.2)
      ((gaussianReal 0 1).prod (noise.prod noise)) := by simpa using pair_int (gain_int t j) 0
  have h0 (x : ℝ) : 0 ≤ -lack t x := by
    have := exp_le_one_iff.mpr (min_le_left 0 ((x-t)/3))
    unfold lack; linarith
  rw [moment, lintegral_split (by fun_prop)]
  have e (p : ℝ × Field × Field) : gain t (j+1) (join p) =
      max 0 (p.1^2 + gain t j p.2.1 + gain t j p.2.2 - t) := by
    change max 0 (p.1^2 - t + gain t j p.2.1 + gain t j p.2.2) = _
    congr 1; ring
  simp only [e, exp_split]
  rw [lintegral_add_left (by fun_prop), loss,
    ← ofReal_integral_eq_lintegral_ofReal
      (f := fun p : ℝ × Field × Field => -lack t (p.1^2 + gain t j p.2.1 + gain t j p.2.2)) (lip_int hL hi).neg (ae_of_all _ fun p => h0 _)]
  congr 1
  have h1 (p : ℝ × Field × Field) : ENNReal.ofReal (exp ((p.1^2 + gain t j p.2.1 + gain t j p.2.2 - t)/3)) =
      ENNReal.ofReal (exp (-(t/3))) * (ENNReal.ofReal (exp ((1-1/3)/2*p.1^2)) *
        (ENNReal.ofReal (exp (1/3*gain t j p.2.1)) * ENNReal.ofReal (exp (1/3*gain t j p.2.2)))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ← exp_add]
    congr 2; ring
  simp only [h1]
  have hm : Measurable fun Z => ENNReal.ofReal (exp (1/3*gain t j Z)) := by fun_prop
  have hq : Measurable fun x : ℝ => ENNReal.ofReal (exp ((1-1/3)/2*x^2)) := by fun_prop
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_prod_mul (g := fun p : Field × Field => ENNReal.ofReal (exp (1/3*gain t j p.1)) *
      ENNReal.ofReal (exp (1/3*gain t j p.2))) hq.aemeasurable (by fun_prop),
    lintegral_prod_mul hm.aemeasurable hm.aemeasurable, sq_moment (by norm_num), ← mul_assoc,
    ← ENNReal.ofReal_mul (exp_pos _).le, moment, sq]
  have h3 : exp (log 3/2) = √3 := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by norm_num)]; ring_nf
  rw [h3, mul_comm (exp _)]

/-- A bounded exponential moment bounds the mean gain. -/
theorem bounded_moment {t : ℝ} {M : ℝ} {J : ℕ} (h : ∀ k, moment t (J+k) ≤ ENNReal.ofReal M) : Bounded t := by
  refine (bounded_iff t).mpr fun j => ?_
  by_contra! hj
  have mono : Monotone (meanGain t) := monotone_nat_of_le_succ fun j =>
    integral_mono (gain_int t j) (gain_int t (j+1)) fun Z => gain_succ_le t j Z
  suffices Bounded t from absurd ((bounded_iff t).mp this j) (not_le.mpr hj)
  refine ⟨3*max M 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine (mono (Nat.le_add_left i J)).trans ?_
  have h2 := h i
  have mg := gain_meas t (J+i)
  have hi : Integrable (fun Z => exp (1/3*gain t (J+i) Z)) noise := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z => (exp_pos _).le)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  have h3 : ∫ Z, exp (1/3*gain t (J+i) Z) ∂noise ≤ max M 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun Z => (exp_pos _).le) hi.1]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have h4 := integral_mono ((gain_int t (J+i)).const_mul (1/3)) hi fun Z =>
    show 1/3*gain t (J+i) Z ≤ exp _ by linarith [add_one_le_exp (1/3*gain t (J+i) Z)]
  rw [integral_const_mul] at h4
  change 1/3*meanGain t (J+i) ≤ _ at h4
  linarith

end OracleCount.PricedTree.Grid
