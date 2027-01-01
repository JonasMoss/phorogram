import Survey.RoughClassBest
import Survey.FlatRule
import Survey.LogNeeded
import SquareRisk.Main

/-! # The simple rule on a class of rough densities, and the last entries of the table

If f ≤ M then V_p(f²) ≤ (2M)^p V_p(f). So the bounds for the roughness of f² hold on the class. The simple rule has the rate
(log n / n)^(2/3) for every p ≥ 2/3, and for p = 2/3 no estimator has a better one. For p > 2/3 the logarithm is not needed
(`class_rate`), but we do not know if the simple rule has the rate n^(-2/3) on the whole class. Equal bins have that rate
for p = 2. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.JumpRisk

variable {p M v lam K : ℝ} {f : ℝ → ℝ} {n : ℕ} {B : ∀ n, Sample n → Bins}

/-- **The roughness of f²** is at most (2M)^p v. -/
theorem RoughClass.square (h : RoughClass p M v f) (hp : 0 < p) :
    RoughOf p f ∧ (roughness p fun x => f x ^ 2) ≤ (2*M)^p * v := by
  have hB := h.bdens
  have hM := bound_pos hB
  have hi (k : ℕ) : IntegrableOn (fun x => f x ^ k) (Ioc 0 1) :=
    (integrable_const (M^k)).mono' (h.meas.pow_const k).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (h.nonneg x) k)]; exact pow_le_pow_left₀ (h.nonneg x) (h.le x) k)
  have hr : RoughLE (fun x => f x ^ 2) p ((2*M)^p * v) := by
    intro F hF
    refine le_trans (Finset.sum_le_sum fun I hI => ?_) ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (h.roughLE F hF) (by positivity)))
    have hl := (hF.sub I hI).2.1
    have hs := sub_pos.mpr hl
    have b0 := SharpRisk.bias_nonneg (f := fun x => f x ^ 2) hl.le
    have b1 := SharpRisk.bias_nonneg (f := f) hl.le
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ ((2*M)^2 * (SharpRisk.bias f I.1 I.2 / (I.2-I.1)))^(p/2) := by
          gcongr; rw [← mul_div_assoc]; gcongr; exact SquareRisk.bias_sq_le hB hl
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 2; push_cast; ring
  have h1 := (roughLE_iff (hi 2)).mp hr
  have : Nonempty {S // Disjoint01 S} := ⟨⟨∅, by simp, by simp⟩⟩
  exact ⟨⟨h.meas, h.nonneg, h.mass, hi 4, _, h1⟩, ciSup_le fun S => h1 S.1 S.2⟩

/-- **The simple rule on the class**, with the logarithm. -/
theorem FlatBound.rough_class (hlam : 0 ≤ lam) (hK : 1 ≤ K) (h4 : FlatBound lam K B) (hp : 2/3 ≤ p) (hM : 0 < M) (hv : 0 < v) :
    ∃ A : ℝ, 0 < A ∧ ∀ f, RoughClass p M v f → ∀ n : ℕ, 2 ≤ n →
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ A * (Real.log n / n)^(2/3:ℝ) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA, H⟩ := h4.rough hlam hK hp (by positivity : 0 < (2*M)^p * v)
  exact ⟨A, hA, fun f hf n hn => H f (hf.square hp0).1 (hf.square hp0).2 n hn⟩

/-- **The border p = 2/3.** The rate of the class is (log n / n)^(2/3). A rule that picks a histogram has it, and no
estimator has a better one. -/
theorem border_rate (hM : 1 < M) (hv : 0 < v) : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      (∀ f, RoughClass (2/3) M v f → ∀ n : ℕ, 2 ≤ n →
        ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ A * (Real.log n / n)^(2/3:ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ h : Sample n → ℝ → ℝ, Measurable (Function.uncurry h) → ∃ f, RoughClass (2/3) M v f ∧
        ENNReal.ofReal (c * (Real.log n / n)^(2/3:ℝ)) ≤
          ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - f x)^2)) ∂samples f n := by
  obtain ⟨B, h1, h2, -, h4, -⟩ := flat_rule.{0, 0}
  obtain ⟨A, hA, H⟩ := h4.rough_class (by norm_num) (by norm_num) le_rfl (by linarith : 0 < M) hv
  obtain ⟨c, hc, L⟩ := log_needed hM hv
  refine ⟨B, h1, h2, c, A, hc, hA, H, L.mono fun n L h hh => ?_⟩
  obtain ⟨f, a1, a2, -, a4, a5, a6⟩ := L h hh
  exact ⟨f, ⟨a1.meas, a1.nonneg, a2, a1.mass, a4, a5⟩, a6⟩

/-- **Equal bins for p = 2**, that is for densities in H¹. One number m of bins for the class has the rate n^(-2/3), and for
one density of the class no number of bins has a better one. -/
theorem equal_class_two (hM : 1 < M) (hv : 0 < v) : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ ∀ f, RoughClass 2 M v f →
      ∫ X, squareLoss f n m X ∂samples f n ≤ A * (n:ℝ)^(-(2/3:ℝ))) ∧
    ∃ f, RoughClass 2 M v f ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m →
      c * (n:ℝ)^(-(2/3:ℝ)) ≤ ∫ X, squareLoss f n m X ∂samples f n := by
  obtain ⟨A, hA, up⟩ := equal_class_upper (p := 2) (by norm_num) le_rfl (by linarith : 0 < M) hv
  obtain ⟨c, _, hc, _, lo, f, hf, H⟩ := best_class (p := 2) (by norm_num) hM hv
  refine ⟨c, A, hc, hA, by simpa only [show (2:ℝ)+1 = 3 by norm_num] using up, f, hf, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with n H hn m hm
  refine H.trans ((lo n hn f hf).1.trans ?_)
  rw [fixedRisk_eq]
  simp only [squareLoss, loss_hist, samples_eq]
  exact Information.fixedRisk_le (FrequencyRule.evenBins_short hm).1

end Survey
